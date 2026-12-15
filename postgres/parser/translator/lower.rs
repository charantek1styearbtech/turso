//! Map PostgreSQL names and expressions to the forms that the engine executes.
use super::{
    ast, exact_name, is_catalog_table_name, is_information_schema_view, schema_qualifier,
    ParseError, PostgreSQLTranslator,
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
            SelectTable::TableCall(_, args, _, _) => {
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
        match *syntax {
            Function { .. } => {
                lower_arguments(name.as_str(), args);
                return Ok(());
            }
            Json(_)
            | Operator(_)
            | ScalarArray(..)
            | ArrayQuery
            | Comparison(..)
            | Subscripts { .. }
            | Row
            | SqlValue(..)
            | JsonValue(_)
            | GroupingSet(_)
            | Grouping
            | NamedArgument(_)
            | Sort(_)
            | ExpandRow
            | SymmetricBetween { .. } => {
                return Err(ParseError::not_supported(name.as_str()));
            }
        }
    }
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
