// PostgreSQL 18.6 analyze.c, parse_clause.c, parse_expr.c and parse_target.c.
// See licenses/postgres-license.md.
use super::*;
use std::collections::BTreeSet;

/// Relation and column indexes present in every alternative of a grouping set.
type CommonGroupColumns = BTreeSet<(usize, usize)>;

impl Typer<'_> {
    pub(super) fn whole_row(
        &self,
        r: &Relation,
        depth: usize,
        relation: usize,
    ) -> Result<TypedExpr> {
        self.node(
            Kind::Column {
                depth,
                relation,
                column: usize::MAX,
            },
            if r.row_type == 0 {
                RECORDOID
            } else {
                i64::from(r.row_type)
            },
            vec![],
        )
    }

    pub(super) fn bound_column(
        &self,
        c: &Column,
        depth: usize,
        relation: usize,
        column: usize,
    ) -> Result<TypedExpr> {
        let mut e = self.node(
            Kind::Column {
                depth,
                relation,
                column,
            },
            i64::from(c.ty.id.0),
            vec![],
        )?;
        e.ty = c.ty;
        e.collation = c.collation;
        Ok(e)
    }


}
impl Typer<'_> {
    pub(super) fn expression_list(&self, items: &[Box<Expr>]) -> Result<Vec<TypedExpr>> {
        let mut result = vec![];
        for item in items {
            if let Some(fields) = self.expand_row(item)? {
                result.extend(fields.into_iter().map(|(_, value)| value));
            } else {
                result.push(self.typed(item)?);
            }
        }
        Ok(result)
    }

    // parse_target.c ExpandRowReference expands a whole-row variable
    // to its columns. For other expressions each field retains its input.
    fn expand_row(&self, expr: &Expr) -> Result<Option<Vec<(String, TypedExpr)>>> {
        let Expr::FunctionCall {
            schema_expr, args, ..
        } = expr
        else {
            return Ok(None);
        };
        if !matches!(schema_expr.syntax.as_deref(), Some(Syntax::ExpandRow)) {
            return Ok(None);
        }
        let row = self.typed(&args[0])?;
        let mut fields = vec![];
        if let Kind::Column {
            depth,
            relation,
            column: usize::MAX,
        } = row.kind
        {
            let table = &self.bound.tables[&relation].1;
            for (column, c) in table.columns.iter().enumerate() {
                let value = self.bound_column(c, depth, relation, column)?;
                fields.push((c.name.clone(), value));
            }
        } else {
            let columns = self
                .row_columns(&row)
                .ok_or_else(|| reject("42809", "star on scalar"))?;
            for (index, column) in columns.into_iter().enumerate() {
                fields.push((column.name.clone(), self.field(&row, index, &column)?));
            }
        }
        Ok(Some(fields))
    }
}
