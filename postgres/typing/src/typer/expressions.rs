// PostgreSQL 18.6 parse_expr.c and parse_node.c. See licenses/postgres-license.md.
use super::*;
use ast::Operator as Op;

impl Typer<'_> {
    pub(super) fn typed(&self, expr: &Expr) -> Result<TypedExpr> {
        let mut source = None;
        let value = self.expression(expr, &mut source)?;
        if let Some(observe) = self.observe {
            observe(expr, &value, source);
        }
        Ok(value)
    }

    // Debug builds reserve space for the locals of every match arm at
    // each level of recursion. Keep large arms in separate functions.
    fn expression(&self, expr: &Expr, source: &mut Option<DialectType>) -> Result<TypedExpr> {
        match expr {
            Expr::Literal(value) => self.constant(value),
            Expr::TypedConst { value, ty } => Ok(self
                .node(Kind::Constant(value.clone()), i64::from(ty.id.0), vec![])?
                .with_modifier(ty.modifier.0)),
            Expr::TypedCall {
                function,
                args,
                result,
                ..
            } => self.node(
                Kind::Function {
                    oid: function.0,
                    variadic: 0,
                    direct: 0,
                    aggregate: false,
                    distinct: false,
                    order: Box::default(),
                    aggregate_level: 0,
                    window: None,
                    set: self.catalog.returns_set(function.0),
                },
                i64::from(result.0),
                self.list(args)?,
            ),
            Expr::Column { table, column, .. } => self.column_reference(*table, *column),
            Expr::BindingError(index) => Err(self.bound.errors[*index].1.clone()),
            Expr::Id(_) | Expr::Name(_) | Expr::Qualified(..) | Expr::DoublyQualified(..) => {
                Err(Unsupported::Node("unbound name").into())
            }
            Expr::Parameter(p) => {
                let index = p.index.get();
                let initial = match &p.kind {
                    ast::ParameterKind::Declared(t) => self.named_type(t)?.id.0,
                    _ => UNKNOWNOID as u32,
                };
                let oid = *self.params.borrow_mut().entry(index).or_insert(initial);
                self.node(Kind::Parameter(index), i64::from(oid), vec![])
            }
            Expr::Parenthesized(items) if items.len() == 1 => self.typed(&items[0]),
            Expr::Parenthesized(items) => self.node(Kind::Row, RECORDOID, self.list(items)?),
            Expr::Cast {
                binding: _,
                expr,
                type_name: Some(t),
            } if matches!(**expr, Expr::Register { .. }) => {
                // The sequence scan declares each register at the projection.
                let ty = self.named_type(t)?;
                self.construct("register", i64::from(ty.id.0), vec![])
            }
            Expr::Cast {
                binding: _,
                expr,
                type_name: Some(t),
            } => {
                let (value, input) = self.cast(expr, t)?;
                *source = Some(input);
                Ok(value)
            }
            Expr::Collate(e, n) => self.collate(e, n.as_str()),
            Expr::Unary(op, e) => self.operator(
                &[crate::execution::prefix_operator_name(op).unwrap().into()],
                vec![self.typed(e)?],
                None,
            ),
            Expr::Binary(l, op, r) => self.binary(l, op, r),
            Expr::FunctionCall { schema_expr, args, .. } => self.call(schema_expr.syntax.as_deref(), args),
            Expr::Array { elements } => self.array(elements, None),
            Expr::Default => Err(reject("42601", "DEFAULT outside assignment")),
            _ => Err(Unsupported::Node(expr.into()).into()),
        }
    }

    fn column_reference(&self, table: ast::TableInternalId, column: usize) -> Result<TypedExpr> {
        let id = usize::from(table);
        if let Some((depth, relation)) = self.bound.tables.get(&id) {
            if column == usize::MAX {
                return self.whole_row(relation, *depth, id);
            }
            let col = relation
                .columns
                .get(column)
                .ok_or(Unsupported::ColumnType)?;
            return self.bound_column(col, *depth, id, column);
        }
        let t = self
            .context
            .and_then(|c| c.column_type(table, column))
            .ok_or(Unsupported::ColumnType)?;
        Ok(self
            .node(Kind::BoundColumn(table, column), i64::from(t.id.0), vec![])?
            .with_modifier(t.modifier.0))
    }

    fn collate(&self, e: &Expr, n: &str) -> Result<TypedExpr> {
        let input = self.typed(e)?;
        if input.oid() != UNKNOWNOID && self.type_row(input.oid())?.collation == 0 {
            return Err(reject(
                "42804",
                format!(
                    "collations are not supported by type {}",
                    self.catalog.format_type_name(input.oid())
                ),
            ));
        }
        let (ns, name) = if let Some((ns, name)) = n.split_once('\0') {
            (Some(self.namespace(ns)?), name)
        } else {
            (None, n)
        };
        let coll = self
            .catalog
            .collation(ns, name)
            .ok_or_else(|| reject("42704", "collation lookup"))?;
        let modifier = input.ty.modifier;
        let mut result = self.node(Kind::Collate, input.oid(), vec![input])?;
        result.ty.modifier = modifier;
        result.explicit = true;
        result.collation = coll;
        Ok(result)
    }

    fn binary(&self, l: &Expr, op: &Op, r: &Expr) -> Result<TypedExpr> {
        let symbol = match op {
            Op::Concat => "||",
            Op::ArrowRight => "->",
            Op::ArrowRightShift => "->>",
            Op::ArrayContains => "@>",
            Op::ArrayOverlap => "&&",
            _ => crate::execution::binary_operator_name(op)
                .ok_or_else(|| Unsupported::Node(op.into()))?,
        };
        self.op(symbol, self.typed(l)?, self.typed(r)?)
    }

    fn constant(&self, value: &Literal) -> Result<TypedExpr> {
        let oid = match value {
            Literal::Null | Literal::String(_) => UNKNOWNOID,
            Literal::True | Literal::False => 16,
            Literal::Numeric(n) => match n.replace('_', "").parse::<i64>() {
                Ok(v) if i32::try_from(v).is_ok() => 23,
                Ok(_) => 20,
                Err(_) => 1700,
            },
            Literal::Blob(bits) => {
                if let Some(reader) = self.read_literal {
                    reader.read_literal(1560, bits).map_err(Error::Rejected)?;
                }
                1560
            }
            Literal::CurrentDate => 1082,
            Literal::CurrentTime => 1266,
            Literal::CurrentTimestamp => 1184,
            _ => return Err(Unsupported::Node(value.into()).into()),
        };
        self.node(Kind::Constant(value.clone()), oid, vec![])
    }
    fn list(&self, items: &[Box<Expr>]) -> Result<Vec<TypedExpr>> {
        items.iter().map(|e| self.typed(e)).collect()
    }

    fn call(&self, syntax: Option<&Syntax>, args: &[Box<Expr>]) -> Result<TypedExpr> {
        match syntax {
            Some(Syntax::Operator(names)) => self.operator(names, self.list(args)?, None),
            Some(Syntax::ScalarArray(name, quantifier)) => {
                self.operator(name, self.list(args)?, Some(*quantifier))
            }
            _ => Err(Unsupported::Call.into()),
        }
    }
    pub(super) fn array_input(
        &self,
        expr: &Expr,
        target: Option<(i64, i32)>,
    ) -> Result<Option<TypedExpr>> {
        match expr {
            Expr::Array { elements } => self.array(elements, target).map(Some),
            Expr::FunctionCall { name, args, .. } => {
                if name.as_str() != "array" {
                    return Ok(None);
                };
                let a = self.array(args, target)?;
                if let Some(observe) = self.observe {
                    observe(expr, &a, None);
                }
                Ok(Some(a))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn array(
        &self,
        elements: &[Box<Expr>],
        target: Option<(i64, i32)>,
    ) -> Result<TypedExpr> {
        let mut multidim = false;
        let mut values = vec![];
        for e in elements {
            let value = if let Some(nested) = self.array_input(e, target)? {
                multidim = true;
                nested
            } else {
                self.typed(e)?
            };
            multidim |= !matches!(value.oid(), INT2VECTOROID | OIDVECTOROID)
                && get_element_type(self.catalog, value.oid()) != 0;
            values.push(value);
        }
        let (array, elem, context) = if let Some((a, m)) = target {
            let elem = if multidim {
                a
            } else {
                get_element_type(self.catalog, a)
            };
            let mut t = ty(elem);
            t.modifier = TypeMod(m);
            (a, t, Coercion::Explicit)
        } else {
            if values.is_empty() {
                return Err(reject("42P18", "empty array"));
            }
            let common = self.common(&values, "ARRAY")?;
            (
                if multidim {
                    common
                } else {
                    self.array_type(common)?
                },
                ty(common),
                Coercion::Implicit,
            )
        };
        if multidim && get_element_type(self.catalog, array) == 0 {
            return Err(reject("42704", "array element"));
        }
        let children = self.convert_list(values, elem, context)?;
        let modifier = TypedExpr::common_modifier(&children);
        Ok(self
            .node(Kind::Array, array, children)?
            .with_modifier(modifier.0))
    }

    pub(super) fn convert_list(
        &self,
        items: Vec<TypedExpr>,
        target: DialectType,
        context: Coercion,
    ) -> Result<Vec<TypedExpr>> {
        items
            .into_iter()
            .map(|e| self.convert(e, target, context))
            .collect()
    }
}
