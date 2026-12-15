//! Map PostgreSQL names and expressions to the forms that the engine executes.
use super::{
    ast, exact_name, is_catalog_table_name, is_information_schema_view, is_pg_catalog,
    operator_call, schema_qualifier, unqualified_name, ParseError, PostgreSQLTranslator,
    SQLSTATE_FEATURE_NOT_SUPPORTED,
};
use ast::{Expr, SelectTable, Stmt};

type Result<T> = std::result::Result<T, ParseError>;

impl PostgreSQLTranslator {
    pub(super) fn lower_command(&self, cmd: &mut ast::Cmd) -> Result<()> {
        let (ast::Cmd::Stmt(stmt)
        | ast::Cmd::Explain(stmt)
        | ast::Cmd::ExplainQueryPlan { stmt, .. }) = cmd;
        match stmt {
            Stmt::Select(select)
            | Stmt::CreateView { select, .. }
            | Stmt::CreateTable {
                body: ast::CreateTableBody::AsSelect(select),
                ..
            } => self.lower_select(select)?,
            Stmt::CreateTable {
                body:
                    ast::CreateTableBody::ColumnsAndConstraints {
                        columns,
                        constraints,
                        ..
                    },
                ..
            } => {
                for column in columns {
                    self.lower_column(column)?;
                }
                for constraint in constraints {
                    self.lower_constraint(constraint)?;
                }
            }
            Stmt::AlterTable(alter) => match &mut alter.body {
                ast::AlterTableBody::AddColumn(column) => self.lower_column(column)?,
                ast::AlterTableBody::AddConstraint(constraint) => {
                    self.lower_constraint(constraint)?
                }
                _ => {}
            },
            Stmt::CreateDomain {
                base_type,
                default,
                constraints,
                ..
            } => {
                lower_declared_type(base_type);
                self.lower_optional(default)?;
                for constraint in constraints {
                    self.lower_expr(&mut constraint.check)?;
                }
            }
            Stmt::CreatePolicy(policy) => {
                self.lower_optional(&mut policy.using_expr)?;
                self.lower_optional(&mut policy.check_expr)?;
            }
            Stmt::Update(update) => {
                self.lower_with(&mut update.with)?;
                if let Some(from) = &mut update.from {
                    self.lower_from(from)?;
                }
                self.lower_sets(&mut update.sets)?;
                self.lower_optional(&mut update.where_clause)?;
                self.lower_columns(&mut update.returning)?;
            }
            Stmt::Delete {
                with,
                where_clause,
                returning,
                ..
            } => {
                self.lower_with(with)?;
                self.lower_optional(where_clause)?;
                self.lower_columns(returning)?;
            }
            Stmt::Insert {
                columns,
                with,
                body,
                returning,
                ..
            } => {
                self.lower_with(with)?;
                omit_default_columns(columns, body)?;
                if let ast::InsertBody::Select(select, upsert) = body {
                    self.lower_select(select)?;
                    let mut next = upsert.as_deref_mut();
                    while let Some(action) = next {
                        if let Some(index) = &mut action.index {
                            self.lower_order(&mut index.targets)?;
                            self.lower_optional(&mut index.where_clause)?;
                        }
                        if let ast::UpsertDo::Set { sets, where_clause } = &mut action.do_clause {
                            self.lower_sets(sets)?;
                            self.lower_optional(where_clause)?;
                        }
                        next = action.next.as_deref_mut();
                    }
                }
                self.lower_columns(returning)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn lower_column(&self, column: &mut ast::ColumnDefinition) -> Result<()> {
        if let Some(ty) = &mut column.col_type {
            lower_declared_type(ty);
        }
        for named in &mut column.constraints {
            match &mut named.constraint {
                ast::ColumnConstraint::Check { expr, .. }
                | ast::ColumnConstraint::Default(expr)
                | ast::ColumnConstraint::Generated { expr, .. } => self.lower_expr(expr)?,
                _ => {}
            }
        }
        Ok(())
    }

    fn lower_constraint(&self, constraint: &mut ast::NamedTableConstraint) -> Result<()> {
        if let ast::TableConstraint::Check { expr, .. } = &mut constraint.constraint {
            self.lower_expr(expr)?;
        }
        Ok(())
    }

    fn lower_sets(&self, sets: &mut [ast::Set]) -> Result<()> {
        for set in sets {
            self.lower_expr(&mut set.expr)?;
        }
        Ok(())
    }

    fn lower_with(&self, with: &mut Option<ast::With>) -> Result<()> {
        if let Some(with) = with {
            for cte in &mut with.ctes {
                self.lower_select(&mut cte.select)?;
            }
        }
        Ok(())
    }

    fn lower_select(&self, select: &mut ast::Select) -> Result<()> {
        self.lower_with(&mut select.with)?;
        let body = &mut select.body;
        for arm in std::iter::once(&mut body.select)
            .chain(body.compounds.iter_mut().map(|c| &mut c.select))
        {
            match arm {
                ast::OneSelect::Select {
                    distinctness,
                    columns,
                    from,
                    where_clause,
                    group_by,
                    window_clause,
                } => {
                    if let Some(from) = from {
                        self.lower_from(from)?;
                    }
                    self.lower_set_returning_target(columns, from)?;
                    self.lower_columns(columns)?;
                    if let Some(distinct) = distinctness {
                        for key in distinct.exprs_mut() {
                            self.lower_expr(key)?;
                        }
                    }
                    self.lower_optional(where_clause)?;
                    if let Some(group) = group_by {
                        for key in &mut group.exprs {
                            self.lower_expr(key)?;
                        }
                        self.lower_optional(&mut group.having)?;
                    }
                    for def in window_clause {
                        for key in &mut def.window.partition_by {
                            self.lower_expr(key)?;
                        }
                        self.lower_order(&mut def.window.order_by)?;
                        if let Some(frame) = &mut def.window.frame_clause {
                            for bound in std::iter::once(&mut frame.start).chain(&mut frame.end) {
                                if let ast::FrameBound::Following(e)
                                | ast::FrameBound::Preceding(e) = bound
                                {
                                    self.lower_expr(e)?;
                                }
                            }
                        }
                    }
                }
                ast::OneSelect::Values(rows) => {
                    for expr in rows.iter_mut().flatten() {
                        self.lower_expr(expr)?;
                    }
                }
            }
        }
        self.lower_order(&mut select.order_by)?;
        if let Some(limit) = &mut select.limit {
            self.lower_expr(&mut limit.expr)?;
            self.lower_optional(&mut limit.offset)?;
        }
        Ok(())
    }

    // The engine runs a set-returning target as a lateral FROM item.
    // Keep the alias assigned by translate_target_list on the projection.
    fn lower_set_returning_target(
        &self,
        columns: &mut [ast::ResultColumn],
        from: &mut Option<ast::FromClause>,
    ) -> Result<()> {
        for column in columns {
            let ast::ResultColumn::Expr(expr, _) = column else {
                continue;
            };
            let Expr::FunctionCall {
                name,
                args,
                schema_expr,
                ..
            } = expr.as_mut()
            else {
                continue;
            };
            if !matches!(
                schema_expr.syntax.as_deref(),
                Some(ast::CallSyntax::Function { .. })
            ) {
                continue;
            }
            let Some(function) = self.set_returning_function(name.as_str(), args.len())? else {
                continue;
            };
            let id = exact_name(super::SELECT_LIST_FUNCTION);
            let alias = ast::As::TableColumns {
                name: Box::new(id.clone()),
                columns: vec![id.clone()],
            };
            let range = super::RangeFunction {
                alias: Some(&alias),
                ordinality: false,
            };
            for arg in &mut *args {
                self.lower_expr(arg)?;
            }
            let table = Box::new(self.translate_set_returning_function(
                function,
                &range,
                std::mem::take(args),
            )?);
            match from {
                Some(from) => from.joins.push(ast::JoinedSelectTable {
                    operator: ast::JoinOperator::Comma,
                    table,
                    constraint: None,
                }),
                None => {
                    *from = Some(ast::FromClause {
                        select: table,
                        joins: vec![],
                    })
                }
            }
            **expr = Expr::Qualified(id.clone(), id);
        }
        Ok(())
    }

    fn lower_order(&self, order: &mut [ast::SortedColumn]) -> Result<()> {
        for term in order {
            self.lower_expr(&mut term.expr)?;
        }
        Ok(())
    }

    fn lower_columns(&self, columns: &mut [ast::ResultColumn]) -> Result<()> {
        for column in columns {
            if let ast::ResultColumn::Expr(expr, _) = column {
                self.lower_expr(expr)?;
            }
        }
        Ok(())
    }

    fn lower_from(&self, from: &mut ast::FromClause) -> Result<()> {
        self.lower_table(&mut from.select)?;
        for join in &mut from.joins {
            self.lower_table(&mut join.table)?;
            if let Some(ast::JoinConstraint::On(expr)) = &mut join.constraint {
                self.lower_expr(expr)?;
            }
        }
        Ok(())
    }

    fn lower_table(&self, table: &mut SelectTable) -> Result<()> {
        match table {
            SelectTable::Table(name, alias, _) => {
                let original = name.name.clone();
                lower_relation(name)?;
                if name.name != original && alias.is_none() {
                    *alias = Some(ast::As::Elided(original));
                }
            }
            SelectTable::Select { select, .. } => self.lower_select(select)?,
            SelectTable::Sub(from, _) => self.lower_from(from)?,
            SelectTable::TableCall(_, calls, alias, Some(syntax)) => {
                let ast::TableSyntax::Functions {
                    definitions,
                    ordinality,
                } = syntax.as_ref()
                else {
                    return Err(ParseError::not_supported("TABLESAMPLE"));
                };
                let [fields] = definitions.as_slice() else {
                    unreachable!("multiple FROM functions were rejected")
                };
                let Expr::FunctionCall {
                    name,
                    args,
                    schema_expr,
                    ..
                } = *calls.pop().expect("FROM function")
                else {
                    return Err(ParseError::not_supported("function in FROM"));
                };
                let range = super::RangeFunction {
                    alias: alias.as_ref(),
                    ordinality: *ordinality,
                };
                *table = self.lower_range_function(
                    &range,
                    name.as_str(),
                    args,
                    schema_expr.catalog_qualified,
                    fields,
                )?;
            }
            SelectTable::TableCall(_, args, _, None) => {
                for arg in args {
                    self.lower_expr(arg)?;
                }
            }
        }
        Ok(())
    }

    fn lower_optional(&self, expr: &mut Option<Box<Expr>>) -> Result<()> {
        if let Some(expr) = expr {
            self.lower_expr(expr)?;
        }
        Ok(())
    }

    pub(super) fn lower_expr(&self, expr: &mut Expr) -> Result<()> {
        if let Expr::FunctionCall { filter_over, .. } | Expr::FunctionCallStar { filter_over, .. } =
            expr
        {
            if let Some(ast::Over::Window(window)) = filter_over.over_clause.as_deref_mut() {
                for term in &mut window.order_by {
                    term.nulls.get_or_insert_with(|| {
                        Self::postgres_default_nulls_order(
                            term.order.unwrap_or(ast::SortOrder::Asc),
                        )
                    });
                }
            }
        }
        ast::for_each_child_mut(expr, &mut |child| self.lower_expr(child))?;
        match expr {
            Expr::Subquery(select) | Expr::Exists(select) | Expr::InSelect { rhs: select, .. } => {
                self.lower_select(select)?
            }
            Expr::Literal(ast::Literal::True | ast::Literal::False) => {
                let one = matches!(expr, Expr::Literal(ast::Literal::True));
                *expr = literal_cast(
                    ast::Literal::Numeric(if one { "1" } else { "0" }.to_owned()),
                    "boolean",
                );
            }
            Expr::Literal(ast::Literal::Numeric(text)) if text.parse::<i64>().is_err() => {
                *expr = literal_cast(ast::Literal::String(format!("'{text}'")), "numeric");
            }
            Expr::Collate(_, name) => {
                let label = name.as_str().rsplit('\0').next().unwrap();
                *name = if label.eq_ignore_ascii_case("default") {
                    exact_name("default")
                } else {
                    ast::Name::from_string("BINARY")
                };
            }
            Expr::Cast {
                type_name: Some(ty),
                ..
            } => {
                let base = ty.name.rsplit('\0').next().unwrap();
                ty.name = super::cast_target_type(base, ty.array_dimensions)?.name;
                if ty.name == "numeric" {
                    if let Some(ast::TypeSize::MaxSize(precision)) =
                        ty.size.take_if(|s| matches!(s, ast::TypeSize::MaxSize(_)))
                    {
                        ty.size = Some(ast::TypeSize::TypeSize(
                            precision,
                            Box::new(Expr::Literal(ast::Literal::Numeric("0".into()))),
                        ));
                    }
                }
            }
            Expr::FunctionCall { .. } => self.lower_call(expr)?,
            Expr::FunctionCallStar { schema_expr, .. } => {
                schema_expr.syntax = None;
            }
            Expr::DoublyQualified(schema, _, _) => {
                *schema = exact_name(schema_qualifier(schema.as_str())?)
            }
            _ => {}
        }
        Ok(())
    }

    pub(super) fn lower_call(&self, call: &mut Expr) -> Result<()> {
        use ast::CallSyntax::*;
        let Expr::FunctionCall {
            name,
            args,
            schema_expr,
            ..
        } = call
        else {
            unreachable!()
        };
        let Some(syntax) = schema_expr.syntax.take() else {
            return Ok(());
        };
        *call = match *syntax {
            Function { .. } => {
                if self
                    .set_returning_function(name.as_str(), args.len())?
                    .is_some()
                {
                    return Err(ParseError::not_supported(format!(
                        "the set-returning function {} in this place",
                        name.as_str()
                    ))
                    .with_hint("Call the function in FROM."));
                }
                lower_arguments(name.as_str(), args);
                return Ok(());
            }
            Operator(names) => {
                let right = *args.pop().expect("operator has an operand");
                let left = args.pop();
                assert!(args.is_empty());
                self.lower_binary(&names, left, right)?
            }
            ScalarArray(names, quantifier) => {
                let right = *args.pop().expect("array operand");
                let left = *args.pop().expect("left operand");
                self.lower_array_operator(&names, quantifier == ast::Quantifier::All, left, right)?
            }
            ArrayQuery => {
                Self::translate_array_subquery(*query_operand(*args.pop().expect("query operand")))
            }
            Comparison(names, quantifier) => {
                let select = query_operand(*args.pop().expect("query operand"));
                let lhs = *args.pop().expect("left operand");
                Self::lower_comparison(&names, quantifier, lhs, select)?
            }
            Subscripts { slice, .. } => {
                let mut operands = std::mem::take(args).into_iter().map(|e| *e);
                if slice {
                    super::function_call("array_slice", operands.collect())
                } else {
                    let base = operands.next().expect("subscript base");
                    operands.fold(base, |e, i| {
                        super::function_call("array_element", vec![e, i])
                    })
                }
            }
            Row | GroupingSet(ast::GroupingSetKind::Simple) => {
                Expr::Parenthesized(std::mem::take(args))
            }
            SqlValue(op, precision) => lower_sql_value(op, precision)?,
            Json(_)
            | JsonValue(_)
            | GroupingSet(_)
            | Grouping
            | NamedArgument(_)
            | Sort(_)
            | ExpandRow
            | SymmetricBetween { .. } => {
                return Err(ParseError::not_supported(name.as_str()));
            }
        };
        Ok(())
    }

    fn lower_comparison(
        names: &[String],
        quantifier: Option<ast::Quantifier>,
        lhs: Expr,
        rhs: Box<ast::Select>,
    ) -> Result<Expr> {
        let op = names.last().expect("comparison operator");
        match quantifier {
            Some(ast::Quantifier::Any) if unqualified_name(names,is_pg_catalog).is_some_and(|n|n=="=") => Ok(Expr::InSelect{lhs:Box::new(Self::operand(lhs)),not:false,rhs}),
            Some(ast::Quantifier::Any) => Err(ParseError::not_supported(format!("{op} ANY/SOME (subquery)"))
                    .with_hint("Write EXISTS (SELECT 1 FROM ... WHERE x op column). It returns false where ANY returns NULL, so the result differs under NOT and in a select list.")),
            Some(ast::Quantifier::All) => Err(ParseError::not_supported(format!("{op} ALL (subquery)"))
                .with_hint("Write NOT EXISTS (SELECT 1 FROM ... WHERE (x op column) IS NOT TRUE). It returns false where ALL returns NULL, so the result differs under NOT and in a select list.")),
            None=>Err(ParseError::not_supported("a row comparison with a subquery")),
        }
    }

    fn lower_binary(
        &self,
        names: &[String],
        left: Option<Box<ast::Expr>>,
        right: ast::Expr,
    ) -> Result<ast::Expr> {
        if names.is_empty() {
            return Err(ParseError::internal_error(
                "Missing operator name".to_string(),
            ));
        }
        let op_name = match unqualified_name(names, is_pg_catalog) {
            Some(name) => name.clone(),
            None => {
                return Err(ParseError::not_supported(
                    "an operator qualified with a schema other than pg_catalog",
                ))
            }
        };
        let op_name = op_name.as_str();

        let right = Box::new(Self::operand(right));
        let Some(left) = left else {
            return match op_name {
                "+" => Ok(ast::Expr::Unary(ast::UnaryOperator::Positive, right)),
                "-" => Ok(ast::Expr::Unary(ast::UnaryOperator::Negative, right)),
                "~" => Ok(ast::Expr::Unary(ast::UnaryOperator::BitwiseNot, right)),
                _ => Err(ParseError::sqlstate(
                    SQLSTATE_FEATURE_NOT_SUPPORTED,
                    format!("Unsupported unary operator: {op_name}"),
                )),
            };
        };

        let left = Box::new(Self::operand(*left));
        match op_name {
            "~*" | "!~*" => {
                // Adding the case flag here would let text concatenation
                // convert a non-text pattern before operator resolution.
                return Ok(operator_call(op_name, op_name, vec![*left, *right]));
            }
            "~" | "!~" => {
                return Ok(ast::Expr::Like {
                    lhs: left,
                    not: op_name == "!~",
                    op: ast::LikeOperator::Regexp,
                    rhs: right,
                    escape: None,
                });
            }
            _ => {}
        }

        // PostgreSQL has these operators only for json and jsonb, so they run
        // the frontend's functions. SQLite's -> and ->> read a text key such
        // as '$.a' as a JSON path, take the first of two equal keys, and give
        // numbers and booleans as SQL values instead of text. SQLite has no
        // #>, #>>, ?, ?| or ?&.
        let json_function = match op_name {
            "->" => Some("jsonb_field"),
            "->>" => Some("jsonb_field_text"),
            "#>" => Some("jsonb_extract_path_op"),
            "#>>" => Some("jsonb_extract_path_text_op"),
            "?" => Some("jsonb_exists"),
            "?|" => Some("jsonb_exists_any"),
            "?&" => Some("jsonb_exists_all"),
            _ => None,
        };
        if let Some(func_name) = json_function {
            // A generation expression can use only core functions.
            if self.generation_expression_table.borrow().is_some() {
                return Err(ParseError::sqlstate(
                    SQLSTATE_FEATURE_NOT_SUPPORTED,
                    format!("a generated column does not support the {op_name} operator"),
                ));
            }
            return Ok(operator_call(op_name, func_name, vec![*left, *right]));
        }

        // Map PostgreSQL operators to Turso operators
        let binary_op = match op_name {
            "=" => ast::Operator::Equals,
            "!=" | "<>" => ast::Operator::NotEquals,
            "<" => ast::Operator::Less,
            "<=" => ast::Operator::LessEquals,
            ">" => ast::Operator::Greater,
            ">=" => ast::Operator::GreaterEquals,
            "+" => ast::Operator::Add,
            "-" => ast::Operator::Subtract,
            "*" => ast::Operator::Multiply,
            "/" => ast::Operator::Divide,
            "%" => ast::Operator::Modulus,
            "||" => ast::Operator::Concat,
            "&" => ast::Operator::BitwiseAnd,
            "|" => ast::Operator::BitwiseOr,
            "<<" => ast::Operator::LeftShift,
            ">>" => ast::Operator::RightShift,
            "AND" => ast::Operator::And,
            "OR" => ast::Operator::Or,
            // PostgreSQL has @> and <@ for arrays and for jsonb, and only the
            // type of an operand tells which one runs. Only core knows the
            // types, so core chooses. `a <@ b` is `b @> a`.
            //
            // A generation expression can use only core functions, so it
            // keeps the array function.
            "@>" | "<@" if self.generation_expression_table.borrow().is_none() => {
                if op_name == "<@" {
                    return Ok(operator_call(
                        op_name,
                        "array_contains_all",
                        vec![*left, *right],
                    ));
                }
                return Ok(ast::Expr::Binary(left, ast::Operator::ArrayContains, right));
            }
            "&&" if self.generation_expression_table.borrow().is_none() => {
                return Ok(ast::Expr::Binary(left, ast::Operator::ArrayOverlap, right));
            }
            "@>" | "<@" | "&&" => {
                let (func_name, args) = match op_name {
                    "@>" => ("array_contains_all", vec![left, right]),
                    "<@" => ("array_contains_all", vec![right, left]), // swap: b contains all of a
                    "&&" => ("array_overlap", vec![left, right]),
                    _ => unreachable!(),
                };
                return Ok(ast::Expr::FunctionCall {
                    name: exact_name(func_name),
                    distinctness: None,
                    args,
                    order_by: vec![],
                    within_group: vec![],
                    filter_over: ast::FunctionTail {
                        filter_clause: None,
                        over_clause: None,
                    },
                    schema_expr: Default::default(),
                });
            }
            _ => {
                return Err(ParseError::sqlstate(
                    SQLSTATE_FEATURE_NOT_SUPPORTED,
                    format!("Unsupported operator: {op_name}"),
                ));
            }
        };

        Ok(ast::Expr::Binary(left, binary_op, right))
    }

    fn lower_array_operator(
        &self,
        names: &[String],
        is_all: bool,
        lhs: ast::Expr,
        array: ast::Expr,
    ) -> Result<ast::Expr> {
        let kw = if is_all { "ALL" } else { "ANY" };
        if names.is_empty() {
            return Err(ParseError::internal_error(format!(
                "{kw}: missing operator name"
            )));
        }
        let Some(op_name) = unqualified_name(names, is_pg_catalog) else {
            return Err(ParseError::not_supported(
                "an operator qualified with a schema other than pg_catalog",
            ));
        };

        // The PG lexer rewrites != to <>.
        let not = match (op_name.as_str(), is_all) {
            ("=", false) => false,
            ("<>", true) => true,
            _ => {
                let hint = if is_all {
                    "Write NOT EXISTS (SELECT 1 FROM unnest(array) AS v(x) WHERE (expr op x) IS NOT TRUE). It returns false where ALL returns NULL, so the result differs under NOT and in a select list."
                } else {
                    "Write EXISTS (SELECT 1 FROM unnest(array) AS v(x) WHERE expr op x). It returns false where ANY returns NULL, so the result differs under NOT and in a select list."
                };
                return Err(ParseError::sqlstate(
                    SQLSTATE_FEATURE_NOT_SUPPORTED,
                    format!("{op_name} {kw} (array) is not supported"),
                )
                .with_hint(hint));
            }
        };

        let lhs = Self::operand(lhs);
        // A stored expression does not go through statement lowering.
        // Else keep the operator until the typer has selected its row.
        if not && self.translating_table_definition.get() {
            let call = operator_call("=", "array_contains", vec![array, lhs]);
            return Ok(ast::Expr::Unary(ast::UnaryOperator::Not, Box::new(call)));
        }
        Ok(operator_call(
            op_name.as_str(),
            "array_contains",
            vec![array, lhs],
        ))
    }
}

fn query_operand(operand: Expr) -> Box<ast::Select> {
    let Expr::Subquery(select) = operand else {
        unreachable!()
    };
    select
}

pub(super) fn lower_relation(name: &mut ast::QualifiedName) -> Result<()> {
    if let Some(schema) = &mut name.namespace {
        if schema.as_str() == "information_schema" && is_information_schema_view(name.name.as_str())
        {
            name.name = exact_name(format!("pg_information_schema_{}", name.name.as_str()));
        }
        *schema = exact_name(schema_qualifier(schema.as_str())?);
    } else if is_catalog_table_name(name.name.as_str()) {
        name.namespace = Some(exact_name("main"));
    }
    Ok(())
}

// A positional VALUES row needs all its entries for column binding. With
// an explicit column list the engine uses the schema default for omissions.
fn omit_default_columns(columns: &mut Vec<ast::Name>, body: &mut ast::InsertBody) -> Result<()> {
    if columns.is_empty() {
        return Ok(());
    }
    let ast::InsertBody::Select(select, upsert) = body else {
        return Ok(());
    };
    let ast::OneSelect::Values(rows) = &mut select.body.select else {
        return Ok(());
    };
    if !select.body.compounds.is_empty() {
        return Ok(());
    }
    let Some(first) = rows.first() else {
        return Ok(());
    };
    let omit: Vec<bool> = (0..first.len())
        .map(|i| {
            rows.iter()
                .all(|row| matches!(row.get(i).map(Box::as_ref), Some(Expr::Default)))
        })
        .collect();
    let mut mask = omit.iter();
    columns.retain(|_| mask.next() != Some(&true));
    for row in &mut *rows {
        let mut mask = omit.iter();
        row.retain(|_| mask.next() != Some(&true));
    }
    if columns.is_empty() {
        if rows.len() > 1 {
            return Err(ParseError::not_supported(
                "INSERT of several rows whose values are all DEFAULT",
            )
            .with_hint("Run one INSERT ... DEFAULT VALUES per row."));
        }
        if upsert.is_some() {
            return Err(ParseError::not_supported(
                "ON CONFLICT on an INSERT whose values are all DEFAULT",
            ));
        }
        *body = ast::InsertBody::DefaultValues;
    }
    Ok(())
}

fn lower_declared_type(ty: &mut ast::Type) {
    if let Some(mapping) = super::map_pg_type(&ty.name, &[]) {
        ty.name = mapping.type_name;
    }
}

fn literal_cast(literal: ast::Literal, name: &str) -> Expr {
    Expr::Cast {
        binding: None,
        expr: Box::new(Expr::Literal(literal)),
        type_name: Some(ast::Type {
            name: name.to_owned(),
            size: None,
            array_dimensions: 0,
        }),
    }
}

fn lower_arguments(func_name: &str, args: &mut [Box<Expr>]) {
    if crate::takes_sequence_name(func_name, args.len()) {
        if let Some(name) = args.first_mut() {
            if let ast::Expr::Cast {
                binding: _,
                expr,
                type_name: Some(type_name),
            } = name.as_ref()
            {
                if type_name.name.eq_ignore_ascii_case("regclass")
                    && matches!(**expr, ast::Expr::Literal(ast::Literal::String(_)))
                {
                    *name = expr.clone();
                }
            }
        }
    }
    // FIXME(pg-catalog): This hand-codes the first entry of proargtypes of jsonb_extract_path in pg_proc, which is jsonb: PostgreSQL reads a string literal or NULL without a type there as jsonb. Function resolution in pg_proc replaces this.
    if func_name.eq_ignore_ascii_case("jsonb_extract_path") {
        if let Some(document) = args.first_mut() {
            if matches!(
                **document,
                ast::Expr::Literal(ast::Literal::String(_) | ast::Literal::Null)
            ) {
                *document = Box::new(ast::Expr::Cast {
                    binding: None,
                    expr: document.clone(),
                    type_name: Some(ast::Type {
                        name: "jsonb".to_string(),
                        size: None,
                        array_dimensions: 0,
                    }),
                });
            }
        }
    }
}

// CURRENT_TIMESTAMP and the local time keywords use the start of the
// transaction. The frontend session time zone is UTC.
fn lower_sql_value(op: ast::SqlValue, precision: i32) -> Result<Expr> {
    use super::function_call;
    use crate::role_keyword::RoleKeyword;
    use ast::SqlValue::*;
    if precision >= 0 {
        let error=ParseError::not_supported("a fractional-second precision on CURRENT_TIME/CURRENT_TIMESTAMP/LOCALTIME/LOCALTIMESTAMP");
        return Err(if op == CurrentTimestamp && precision == 0 {
            error.with_hint(
                "Use date_trunc('second', CURRENT_TIMESTAMP + interval '500 milliseconds').",
            )
        } else {
            error
        });
    }
    let now_as = |name: &str| Expr::Cast {
        binding: None,
        expr: Box::new(function_call("now", vec![])),
        type_name: Some(ast::Type {
            name: name.into(),
            size: None,
            array_dimensions: 0,
        }),
    };
    Ok(match op {
        CurrentDate => now_as("date"),
        CurrentTime => {
            super::check_type_is_supported("timetz", 0)?;
            Expr::Literal(ast::Literal::CurrentTime)
        }
        LocalTime => now_as("time"),
        CurrentTimestamp => function_call("now", vec![]),
        LocalTimestamp => now_as("timestamp"),
        CurrentRole => RoleKeyword::CurrentRole.literal(),
        CurrentUser => RoleKeyword::CurrentUser.literal(),
        User => RoleKeyword::User.literal(),
        SessionUser => RoleKeyword::SessionUser.literal(),
        CurrentSchema => function_call("current_schema", vec![]),
        CurrentCatalog => function_call("current_database", vec![]),
    })
}
