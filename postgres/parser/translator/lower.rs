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
                with,
                body,
                returning,
                ..
            } => {
                self.lower_with(with)?;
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
            Expr::DoublyQualified(schema, _, _) => {
                *schema = exact_name(schema_qualifier(schema.as_str())?)
            }
            _ => {}
        }
        Ok(())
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
