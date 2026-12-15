//! Written SQL forms that use the ordinary call argument walker.
use super::{
    ast, exact_name, extract_key_columns, function_call, type_name_integer_typmods,
    type_size_of_modifiers, ParseError, PostgreSQLTranslator,
};
use pg_query::protobuf::{self as pg, node::Node};

use ast::{CallSyntax as Syntax, GroupingSetKind, JsonConstructor, JsonKind, JsonOutput};
impl PostgreSQLTranslator {
    pub(super) fn json_object(
        &self,
        o: &pg::JsonObjectConstructor,
    ) -> Result<ast::Expr, ParseError> {
        let mut args = vec![];
        for kv in &o.exprs {
            let Some(Node::JsonKeyValue(pair)) = &kv.node else {
                unreachable!("expected JSON key and value")
            };
            args.push(self.translate_expr(pair.key.as_ref().expect("JSON key"))?);
            args.push(self.json_value(pair.value.as_ref().unwrap())?);
        }
        self.json_constructor(JsonKind::Object, o.output.as_ref(), args)
    }
    pub(super) fn json_array(&self, a: &pg::JsonArrayConstructor) -> Result<ast::Expr, ParseError> {
        self.json_constructor(
            JsonKind::Array,
            a.output.as_ref(),
            self.arguments(&a.exprs)?,
        )
    }

    pub(super) fn arguments(&self, items: &[pg::Node]) -> Result<Vec<ast::Expr>, ParseError> {
        items.iter().map(|n| self.translate_expr(n)).collect()
    }

    pub(super) fn translate_indirection(
        &self,
        ind: &pg::AIndirection,
    ) -> Result<ast::Expr, ParseError> {
        let arg = ind
            .arg
            .as_ref()
            .ok_or_else(|| ParseError::internal_error("AIndirection missing arg"))?;
        let mut base = self.translate_expr(arg)?;
        if matches!(arg.node, Some(Node::AIndirection(_))) {
            base = ast::Expr::Parenthesized(vec![Box::new(base)]);
        }
        self.require_execution(super::check_array_subscripts(&ind.indirection));
        let mut parts = ind.indirection.iter().peekable();
        while let Some(step) = parts.peek() {
            if matches!(step.node, Some(Node::AStar(_))) {
                self.require_execution(Err(ParseError::not_supported("row expansion")));
                base = self.syntax_expr(Syntax::ExpandRow, vec![base]);
                parts.next();
                continue;
            }
            if let Some(Node::String(field)) = &step.node {
                base = super::field_access(&field.sval, base);
                parts.next();
                continue;
            }
            let mut args = vec![base];
            let mut dimensions = 0;
            let slice = parts
                .clone()
                .map_while(|step| match &step.node {
                    Some(Node::AIndices(i)) => Some(i.is_slice),
                    _ => None,
                })
                .any(|s| s);
            while let Some(Some(Node::AIndices(i))) = parts.peek().map(|p| p.node.as_ref()) {
                dimensions += 1;
                if slice {
                    if !i.is_slice {
                        args.push(ast::Expr::Literal(ast::Literal::Numeric("1".into())));
                    } else if i.lidx.is_none() {
                        self.require_execution(Err(ParseError::sqlstate(
                            super::SQLSTATE_FEATURE_NOT_SUPPORTED,
                            "Array slice missing lower index",
                        )));
                    } else if i.uidx.is_none() {
                        self.require_execution(Err(ParseError::sqlstate(
                            super::SQLSTATE_FEATURE_NOT_SUPPORTED,
                            "Array slice missing upper index",
                        )));
                    }
                }
                for idx in i.lidx.iter().chain(&i.uidx) {
                    args.push(self.translate_expr(idx)?);
                }
                parts.next();
            }
            if dimensions == 0 {
                return Err(ParseError::not_supported("indirection step"));
            }
            base = self.syntax_expr(Syntax::Subscripts { slice, dimensions }, args);
        }
        Ok(base)
    }

    fn json_constructor(
        &self,
        kind: JsonKind,
        output: Option<&pg::JsonOutput>,
        args: Vec<ast::Expr>,
    ) -> Result<ast::Expr, ParseError> {
        self.require_execution(Err(ParseError::not_supported("SQL/JSON constructor")));
        let output = if let Some(out) = output {
            let target = out.type_name.as_ref().unwrap();
            Some(JsonOutput {
                target: written_type(target)?,
                setof: target.setof,
                format: json_format(out.returning.as_ref().unwrap().format.unwrap()),
            })
        } else {
            None
        };
        Ok(self.syntax_expr(Syntax::Json(JsonConstructor { kind, output }), args))
    }

    pub(super) fn json_value(&self, value: &pg::JsonValueExpr) -> Result<ast::Expr, ParseError> {
        let raw = self.translate_expr(value.raw_expr.as_ref().unwrap())?;
        Ok(self.syntax_expr(
            Syntax::JsonValue(json_format(value.format.unwrap())),
            vec![raw],
        ))
    }

    pub(super) fn grouping_expr(&self, node: &pg::Node) -> Result<ast::Expr, ParseError> {
        let (kind, items) = match node.node.as_ref() {
            Some(Node::GroupingSet(g)) => (
                match g.kind() {
                    pg::GroupingSetKind::GroupingSetEmpty => GroupingSetKind::Empty,
                    pg::GroupingSetKind::GroupingSetSimple => GroupingSetKind::Simple,
                    pg::GroupingSetKind::GroupingSetCube => GroupingSetKind::Cube,
                    pg::GroupingSetKind::GroupingSetRollup => GroupingSetKind::Rollup,
                    pg::GroupingSetKind::GroupingSetSets => GroupingSetKind::Sets,
                    pg::GroupingSetKind::Undefined => unreachable!("invalid grouping set"),
                },
                &g.content,
            ),
            // flatten_grouping_sets treats (x,y) as two keys but ROW(x,y)
            // as one composite expression.
            Some(Node::RowExpr(r)) if r.row_format() == pg::CoercionForm::CoerceImplicitCast => {
                (GroupingSetKind::Simple, &r.args)
            }
            _ => return self.translate_expr(node),
        };
        if !matches!(node.node, Some(Node::RowExpr(_))) {
            self.require_execution(Err(ParseError::not_supported("grouping sets")));
        }
        let args = items
            .iter()
            .map(|n| self.grouping_expr(n))
            .collect::<Result<_, _>>()?;
        Ok(self.syntax_expr(Syntax::GroupingSet(kind), args))
    }

    pub(super) fn syntax_expr(&self, syntax: Syntax, args: Vec<ast::Expr>) -> ast::Expr {
        let label = match &syntax {
            Syntax::Function { name, .. }
            | Syntax::Operator(name)
            | Syntax::ScalarArray(name, _)
            | Syntax::Comparison(name, _) => name.last().expect("call name").as_str(),
            Syntax::NamedArgument(label) => label,
            Syntax::Row => "row",
            Syntax::ExpandRow => "*",
            Syntax::Grouping => "grouping",
            Syntax::GroupingSet(_) => "grouping sets",
            Syntax::Sort(_) => "using",
            Syntax::ArrayQuery => "array",
            Syntax::Json(j) => match j.kind {
                JsonKind::Object => "json_object",
                JsonKind::Array => "json_array",
            },
            Syntax::JsonValue(_) => "format",
            Syntax::SqlValue(..) => "sql value",
            Syntax::Subscripts { .. } => "[]",
            Syntax::SymmetricBetween { .. } => "between symmetric",
        };
        let mut call = function_call(label, args);
        let ast::Expr::FunctionCall { schema_expr, .. } = &mut call else {
            unreachable!()
        };
        schema_expr.syntax = Some(Box::new(syntax));
        call
    }

    pub(super) fn table_sample(
        &self,
        sample: &pg::RangeTableSample,
    ) -> Result<ast::SelectTable, ParseError> {
        self.require_execution(Err(ParseError::not_supported("TABLESAMPLE")));
        let Some(Node::RangeVar(table)) = &sample.relation.as_ref().unwrap().node else {
            return Err(ParseError::not_supported("sampling a derived table"));
        };
        let ast::SelectTable::Table(relation, alias, _) = self.translate_range_var(table)? else {
            unreachable!("range variable must translate to a table")
        };
        let syntax = ast::TableSyntax::Sample {
            method: extract_key_columns(&sample.method)?,
            repeatable: sample.repeatable.is_some(),
        };
        let args = sample
            .args
            .iter()
            .chain(sample.repeatable.as_deref())
            .map(|item| self.translate_expr(item).map(Box::new))
            .collect::<Result<_, _>>()?;
        Ok(ast::SelectTable::TableCall(
            relation,
            args,
            alias,
            Some(Box::new(syntax)),
        ))
    }

    pub(super) fn translate_range_function(
        &self,
        range: &pg::RangeFunction,
    ) -> Result<ast::SelectTable, ParseError> {
        let mut args = vec![];
        if range.functions.len() > 1 {
            self.require_execution(Err(ParseError::not_supported(
                "ROWS FROM with several functions",
            ).with_hint("Call each function WITH ORDINALITY, FULL JOIN them on the ordinality columns, and ORDER BY the ordinality to keep the row order.")));
        }
        if range.ordinality && !range.coldeflist.is_empty() {
            self.require_execution(Err(ParseError::sqlstate(
                super::SQLSTATE_SYNTAX_ERROR,
                "WITH ORDINALITY cannot be used with a column definition list",
            )));
        }
        let mut name = None;
        let mut definitions = Vec::new();
        for item in &range.functions {
            let call = match &item.node {
                Some(Node::List(l)) => l
                    .items
                    .first()
                    .ok_or_else(|| ParseError::internal_error("empty FROM function"))?,
                _ => item,
            };
            let Some(Node::FuncCall(f)) = &call.node else {
                return Err(ParseError::not_supported("FROM expression"));
            };
            super::check_xml_function(&f.funcname)?;
            self.require_execution(
                super::object_name(&f.funcname, super::is_pg_catalog, "function").map(|_| ()),
            );
            let func_name = self.call_name(f)?;
            self.require_execution(Self::check_from_call(f));
            if name.is_none() {
                name = extract_key_columns(&f.funcname)?.pop();
            }
            let mut fields = range.coldeflist.as_slice();
            if let Some(Node::List(l)) = &item.node {
                if let Some(Node::List(inner)) = l.items.get(1).and_then(|n| n.node.as_ref()) {
                    if !fields.is_empty() {
                        return Err(ParseError::not_supported(
                            "a column definition list both inside and after ROWS FROM",
                        ));
                    }
                    fields = &inner.items;
                }
            }
            let fields = fields
                .iter()
                .map(|field| {
                    let Some(Node::ColumnDef(col)) = &field.node else {
                        return Err(ParseError::internal_error("invalid record column"));
                    };
                    let ty = col
                        .type_name
                        .as_ref()
                        .ok_or_else(|| ParseError::internal_error("missing record column type"))?;
                    let mut declared = written_type(ty)?;
                    match self.read_type_name(ty) {
                        Ok(written) if crate::names::is_mangled_name(written.base()) => {
                            written.base().clone_into(&mut declared.name)
                        }
                        Err(error) => self.require_execution(Err(error)),
                        _ => {}
                    }
                    Ok((col.colname.clone(), declared))
                })
                .collect::<Result<Vec<_>, ParseError>>()?;
            args.push(Box::new(self.translate_func_call(f, func_name)?));
            definitions.push(fields);
        }
        let name = ast::QualifiedName::single(exact_name(
            name.ok_or_else(|| ParseError::internal_error("empty FROM functions"))?,
        ));
        let alias = range
            .alias
            .as_ref()
            .map(|a| {
                let name = exact_name(&a.aliasname);
                if a.colnames.is_empty() {
                    Ok(ast::As::Elided(name))
                } else {
                    Ok(ast::As::TableColumns {
                        name: Box::new(name),
                        columns: super::alias_column_names(a)?
                            .into_iter()
                            .map(exact_name)
                            .collect(),
                    })
                }
            })
            .transpose()?;
        Ok(ast::SelectTable::TableCall(
            name,
            args,
            alias,
            Some(Box::new(ast::TableSyntax::Functions {
                definitions,
                ordinality: range.ordinality,
            })),
        ))
    }
    pub(super) fn check_from_call(f: &pg::FuncCall) -> Result<(), ParseError> {
        if f.func_variadic
            || f.agg_star
            || f.agg_distinct
            || f.agg_filter.is_some()
            || !f.agg_order.is_empty()
            || f.agg_within_group
            || f.over.is_some()
        {
            return Err(ParseError::not_supported(
                "VARIADIC, *, DISTINCT, ORDER BY, FILTER or OVER on a function in FROM",
            ));
        }
        Ok(())
    }
}

pub(super) fn sql_value(op: pg::SqlValueFunctionOp) -> ast::SqlValue {
    use pg::SqlValueFunctionOp::*;
    match op {
        SvfopCurrentDate => ast::SqlValue::CurrentDate,
        SvfopCurrentTime | SvfopCurrentTimeN => ast::SqlValue::CurrentTime,
        SvfopCurrentTimestamp | SvfopCurrentTimestampN => ast::SqlValue::CurrentTimestamp,
        SvfopLocaltime | SvfopLocaltimeN => ast::SqlValue::LocalTime,
        SvfopLocaltimestamp | SvfopLocaltimestampN => ast::SqlValue::LocalTimestamp,
        SvfopCurrentRole => ast::SqlValue::CurrentRole,
        SvfopCurrentUser => ast::SqlValue::CurrentUser,
        SvfopUser => ast::SqlValue::User,
        SvfopSessionUser => ast::SqlValue::SessionUser,
        SvfopCurrentCatalog => ast::SqlValue::CurrentCatalog,
        SvfopCurrentSchema => ast::SqlValue::CurrentSchema,
        SqlvalueFunctionOpUndefined => unreachable!("invalid SQL value"),
    }
}

fn json_format(f: pg::JsonFormat) -> ast::JsonFormat {
    use pg::{JsonEncoding, JsonFormatType};
    ast::JsonFormat {
        format_type: match f.format_type() {
            JsonFormatType::JsFormatDefault => ast::JsonFormatType::Default,
            JsonFormatType::JsFormatJson => ast::JsonFormatType::Json,
            JsonFormatType::JsFormatJsonb => ast::JsonFormatType::Jsonb,
            JsonFormatType::Undefined => unreachable!("invalid JSON format"),
        },
        encoding: match f.encoding() {
            JsonEncoding::JsEncDefault => ast::JsonEncoding::Default,
            JsonEncoding::JsEncUtf8 => ast::JsonEncoding::Utf8,
            JsonEncoding::JsEncUtf16 => ast::JsonEncoding::Utf16,
            JsonEncoding::JsEncUtf32 => ast::JsonEncoding::Utf32,
            JsonEncoding::Undefined => unreachable!("invalid JSON encoding"),
        },
    }
}

pub(super) fn written_type(t: &pg::TypeName) -> Result<ast::Type, ParseError> {
    super::check_xml_type(t)?;
    let modifiers = type_name_integer_typmods(t)?;
    if modifiers.len() > 2 {
        return Err(ParseError::not_supported("more than two type modifiers"));
    }
    Ok(ast::Type {
        name: extract_key_columns(&t.names)?.join("\0"),
        size: type_size_of_modifiers(&modifiers),
        array_dimensions: t.array_bounds.len() as u32,
    })
}

#[test]
fn translation_keeps_names_and_operands_before_rewrites() {
    let sql = "SELECT app.f(1.5, false, ARRAY[]::varchar(4)[]) OPERATOR(pg_catalog.||) 'x'";
    let tree = PostgreSQLTranslator::new()
        .translate(&crate::parse(sql).unwrap())
        .unwrap();
    let ast::Stmt::Select(q) = tree else { panic!() };
    let ast::OneSelect::Select { columns, .. } = q.body.select else {
        panic!()
    };
    let ast::ResultColumn::Expr(expr, _) = &columns[0] else {
        panic!()
    };
    let ast::Expr::FunctionCall {
        schema_expr, args, ..
    } = expr.as_ref()
    else {
        panic!()
    };
    assert!(matches!(schema_expr.syntax.as_deref(),
            Some(Syntax::Operator(parts)) if parts == &["pg_catalog", "||"]));
    let ast::Expr::FunctionCall {
        schema_expr, args, ..
    } = args[0].as_ref()
    else {
        panic!()
    };
    assert!(
        matches!(schema_expr.syntax.as_deref(),Some(Syntax::Function{name,..}) if name==&["app","f"])
    );
    assert!(matches!(&*args[0],ast::Expr::Literal(ast::Literal::Numeric(n)) if n=="1.5"));
    assert!(matches!(&*args[1], ast::Expr::Literal(ast::Literal::False)));
    let ast::Expr::Cast {
        type_name: Some(t),
        expr,
        ..
    } = &*args[2]
    else {
        panic!()
    };
    assert!(t.is_array() && t.size.is_some());
    assert!(
        matches!(&**expr, ast::Expr::FunctionCall { name, args, .. } if name.as_str()=="array" && args.is_empty())
    );
}

#[test]
fn preparation_checks_cannot_change_the_next_translation() {
    let translator = PostgreSQLTranslator::new();
    for sql in [
        "SELECT 1 > ALL (SELECT 2)",
        "SELECT current_timestamp(2)",
        "SELECT ROW(1)",
        "SELECT 1 AS n FROM pg_class AS c(x)",
        "SELECT 1 BETWEEN SYMMETRIC 0 AND 2",
        "SELECT ARRAY[1,2] OPERATOR(app.||) ARRAY[3]",
        "SELECT * FROM ROWS FROM (generate_series(1,2), generate_series(3,4))",
    ] {
        let raw = crate::parse(sql).unwrap();
        let source = translator.translate(&raw).unwrap();
        assert!(
            matches!(
                translator.prepare(&raw),
                Err(ParseError::Sqlstate {
                    sqlstate: "0A000",
                    ..
                })
            ),
            "{sql}"
        );
        assert_eq!(source, translator.translate(&raw).unwrap(), "{sql}");
        translator
            .prepare(&crate::parse("SELECT 1").unwrap())
            .unwrap();
    }
}

#[test]
fn a_set_returning_target_stays_in_the_select_list_until_preparation() {
    let translator = PostgreSQLTranslator::new();
    let raw = crate::parse("SELECT pg_partition_ancestors('t') AS parent").unwrap();
    let from_and_columns = |stmt| {
        let ast::Stmt::Select(query) = stmt else {
            panic!()
        };
        let ast::OneSelect::Select { columns, from, .. } = query.body.select else {
            panic!()
        };
        (from, columns)
    };
    let (from, columns) = from_and_columns(translator.translate(&raw).unwrap());
    assert!(from.is_none());
    assert!(
        matches!(&columns[0],ast::ResultColumn::Expr(e,_) if matches!(**e,ast::Expr::FunctionCall{..}))
    );
    let (from, columns) = from_and_columns(translator.prepare(&raw).unwrap());
    assert!(from.is_some());
    assert!(
        matches!(&columns[0],ast::ResultColumn::Expr(e,Some(alias)) if matches!(**e,ast::Expr::Qualified(..)) && alias.name().as_str()=="parent")
    );
}
