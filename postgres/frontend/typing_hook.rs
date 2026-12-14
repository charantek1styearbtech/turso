//! Type the expressions of a statement as core binds their names.

use std::sync::Arc;
use turso_core::schema::Schema;
use turso_core::{ast, Connection, Result, SymbolTable};
use turso_pg_parser::ParseError;
use turso_pg_typing::catalog::{Column, Relation};
use turso_pg_typing::resolve::Catalog as ResolverCatalog;
use turso_pg_typing::resolve::{catalog::Subscript, ProcRow, TypeKind, TypeRow};
use turso_pg_typing::{Builtins, Catalog, Error, Kind, TypedExpr};

use crate::function_resolution::resolve_error;
use crate::resolve::PgCatalog;
use ast::{CallSyntax as Syntax, Quantifier};
use std::{cell::RefCell, collections::BTreeMap};
use turso_core::dialect::{
    BoundColumns, StatementTypes, StatementTyping, SubqueryBinder, SubqueryOrigin,
};
use turso_pg_typing::{Analysis, Arm, BoundStatement, Inputs, Place, TypedQuery, Typer};

/// ADD CHECK has no result signature. Its predicate already refers to
/// the exact table and column numbers that core will check on each write.
pub(crate) fn check_constraint(
    conn: &Arc<Connection>,
    expr: &ast::Expr,
    table: &turso_core::schema::Table,
) -> Result<()> {
    let catalog = SessionCatalog::new(conn)?;
    let mut bound = BoundStatement::default();
    let columns = table
        .columns()
        .iter()
        .map(|c| catalog.column(table.name(), c))
        .collect::<Result<_>>()?;
    bound.tables.insert(
        ast::TableInternalId::SELF_TABLE.into(),
        (
            0,
            Relation {
                name: table.name().into(),
                columns,
                ..Default::default()
            },
        ),
    );
    Typer::new(
        &catalog,
        Inputs {
            read_literal: Some(&catalog),
            ..Default::default()
        },
        &RefCell::default(),
        &bound,
    )
    .check_constraint(expr)
    .map_err(analysis_error)
}

/// Resolve written calls before core inlines them. The schema stores SQL,
/// so recover its annotations on load using the stored qualified names.
pub(crate) fn bind_column_default(
    expr: &mut ast::Expr,
    column: &turso_core::schema::Column,
    conn: Option<&Arc<Connection>>,
    schema: &Schema,
    syms: &SymbolTable,
) -> Result<()> {
    let catalog = match conn {
        Some(conn) => SessionCatalog::new(conn)?,
        None => SessionCatalog::from_schema(
            CatalogSource::Stored(schema),
            Builtins.search_path().to_vec(),
        )?,
    };
    // The table and its serial sequences do not have catalog rows yet.
    // Resolve the assignment here and leave input to the bound default.
    let target = catalog.column("DEFAULT", column)?;
    let bindings = Bindings::default();
    let observe = |e: &ast::Expr, node: &TypedExpr, source| bindings.record(e, node, source);
    let params = RefCell::default();
    let bound = BoundStatement::default();
    let mut typer = Typer::new(&catalog, Inputs::default(), &params, &bound);
    typer.observe = Some(&observe);
    typer
        .assigned(expr, &target, true)
        .map_err(analysis_error)?;
    bindings.lower(expr, schema, syms, &params.into_inner())
}

/// The type that a column declared as `name` has: the built-in type that
/// tursopg registers under that name.
pub(crate) fn declared_type(name: &str) -> Option<ast::DialectType> {
    let oid = RegisteredNames.type_oid(name)?;
    Some(ast::DialectType {
        id: ast::TypeId(oid),
        modifier: ast::TypeMod::NONE,
    })
}

/// The PostgreSQL catalog, where a type name is found as tursopg registers
/// it. The translator writes the names of the registered types, such as
/// bigint, not the pg_type names, such as int8.
struct RegisteredNames;

#[turso_macros::delegate(to = Builtins)]
impl Catalog for RegisteredNames {
    fn type_oid(&self, name: &str) -> Option<u32> {
        let oid = crate::catalog::registered_type_oid(&name.to_lowercase())?;
        Some(u32::try_from(oid).expect("a built-in type oid fits in 32 bits"))
    }
}

#[turso_macros::delegate(to = PgCatalog)]
impl ResolverCatalog for RegisteredNames {}

pub(crate) fn begin_statement(
    conn: &Arc<Connection>,
    stmt: &ast::Stmt,
) -> Result<Option<Box<dyn StatementTyping>>> {
    if !matches!(
        stmt,
        ast::Stmt::Select(_)
            | ast::Stmt::Insert { .. }
            | ast::Stmt::Delete { .. }
            | ast::Stmt::Update(_)
            | ast::Stmt::CreateTable {
                body: ast::CreateTableBody::AsSelect(_),
                ..
            }
    ) {
        return Ok(None);
    }
    Ok(Some(Box::new(Statement {
        source: Source::Session(SessionCatalog::new(conn)?),
        state: RefCell::new(State::new(stmt)),
        params: Default::default(),
    })))
}

enum Source<'a> {
    Session(SessionCatalog<'a>),
    Snapshot {
        catalog: &'a dyn Catalog,
        inputs: Inputs<'a>,
    },
}

struct Statement<'a> {
    source: Source<'a>,
    state: RefCell<State>,
    params: RefCell<BTreeMap<u32, u32>>,
}

#[derive(Default)]
struct State {
    bound: BoundStatement,
    queries: Vec<Query>,
    completed: TypedQuery,
    signature: Option<StatementTypes>,
    returning: Arm,
    insert: Vec<Column>,
    set_values: std::collections::VecDeque<usize>,
    dml: bool,
    execution_error: Option<turso_core::LimboError>,
    missing_input: Option<i64>,
}

impl State {
    fn current_arm(&mut self) -> (&mut BoundStatement, &mut Arm) {
        let arm = self
            .queries
            .last_mut()
            .map_or(&mut self.returning, |q| &mut q.arm);
        (&mut self.bound, arm)
    }

    fn new(stmt: &ast::Stmt) -> Self {
        Self {
            dml: matches!(
                stmt,
                ast::Stmt::Insert { .. } | ast::Stmt::Delete { .. } | ast::Stmt::Update(_)
            ),
            ..Default::default()
        }
    }
}

#[derive(Default)]
struct Query {
    compound: bool,
    insert: bool,
    arm: Arm,
    left: TypedQuery,
}

fn analysis_error(error: Error) -> turso_core::LimboError {
    match error {
        Error::Rejected(e) => resolve_error(&e),
        Error::Unsupported(reason) => {
            crate::error::not_supported(format!("query analysis ({reason:?})"))
        }
    }
}

/// Bind with the same core binder as a prepared statement. The caller
/// supplies all catalog rows, including the descriptors of base tables.
pub fn analyze(
    connection: &Arc<Connection>,
    parsed: &ast::Stmt,
    catalog: &dyn Catalog,
    inputs: Inputs<'_>,
) -> std::result::Result<Analysis, Error> {
    let stmt = Statement {
        source: Source::Snapshot { catalog, inputs },
        state: RefCell::new(State::new(parsed)),
        params: inputs.parameter_types(),
    };
    let result = match parsed {
        ast::Stmt::CreateTable {
            body: ast::CreateTableBody::ColumnsAndConstraints { .. },
            ..
        }
        | ast::Stmt::CreateDomain { .. }
        | ast::Stmt::CreatePolicy(_)
        | ast::Stmt::AlterTable(_) => stmt.definition(connection, parsed),
        _ => connection.analyze_statement(parsed.clone(), &stmt),
    };
    if let Err(e) = result {
        let report = crate::error::ErrorReport::from(&e);
        return Err(Error::Rejected(
            turso_pg_typing::resolve::ResolveError::Analysis {
                code: report.sqlstate,
                step: report.message,
            },
        ));
    }
    stmt.analysis()
}

impl Statement<'_> {
    fn definition(&self, conn: &Arc<Connection>, stmt: &ast::Stmt) -> Result<()> {
        use ast::{AlterTableBody as Alter, Stmt};
        let empty = BoundStatement::default();
        let typer = self.typer(&empty);
        let mut clauses = vec![];
        let mut bind =
            |rel: &Relation, expr: &ast::Expr, assignment: Option<(&Column, bool)>| -> Result<()> {
                turso_core::walk_expr(expr, &mut |e| {
                    if matches!(
                        e,
                        ast::Expr::Subquery(_) | ast::Expr::Exists(_) | ast::Expr::InSelect { .. }
                    ) {
                        return Err(crate::error::not_supported("subquery in schema expression"));
                    }
                    Ok(turso_core::WalkControl::Continue)
                })?;
                let mut expr = expr.clone();
                conn.bind_definition(
                    &rel.name,
                    rel.columns.iter().map(|c| c.name.clone()).collect(),
                    &mut expr,
                    self,
                )?;
                let mut state = self.state.borrow_mut();
                state
                    .bound
                    .tables
                    .insert(ast::TableInternalId::SELF_TABLE.into(), (0, rel.clone()));
                let typer = self.typer(&state.bound);
                let value = match assignment {
                    Some((col, default)) => typer.assigned(&expr, col, default),
                    None => typer.predicate(&expr),
                }
                .map_err(analysis_error)?;
                clauses.push(value);
                Ok(())
            };
        let table = match stmt {
            Stmt::CreateTable {
                tbl_name,
                body:
                    ast::CreateTableBody::ColumnsAndConstraints {
                        columns,
                        constraints,
                        ..
                    },
                ..
            } => Some((
                Relation {
                    name: tbl_name.name.as_str().into(),
                    ..Default::default()
                },
                columns.as_slice(),
                constraints.as_slice(),
            )),
            Stmt::AlterTable(alter) => {
                let mut r = self.lookup(&alter.name)?;
                Some(match &alter.body {
                    Alter::AddColumn(c) => (r, std::slice::from_ref(c), &[][..]),
                    Alter::AlterColumn { old, new } => {
                        r.columns.retain(|c| c.name != old.as_str());
                        (r, std::slice::from_ref(new), &[][..])
                    }
                    Alter::AddConstraint(c) => (r, &[][..], std::slice::from_ref(c)),
                    _ => return Err(crate::error::not_supported("ALTER TABLE expression")),
                })
            }
            Stmt::CreateDomain {
                base_type,
                default,
                constraints,
                ..
            } => {
                let col = typer
                    .definition_column("value", base_type)
                    .map_err(analysis_error)?;
                if let Some(e) = default {
                    bind(&Relation::default(), e, Some((&col, true)))?;
                }
                let r = Relation {
                    columns: vec![col],
                    ..Default::default()
                };
                for c in constraints {
                    bind(&r, &c.check, None)?;
                }
                None
            }
            Stmt::CreatePolicy(policy) => {
                let r = self.lookup(&policy.tbl_name)?;
                for e in policy.using_expr.iter().chain(&policy.check_expr) {
                    bind(&r, e, None)?;
                }
                None
            }
            _ => unreachable!(),
        };
        if let Some((mut r, columns, constraints)) = table {
            let start = r.columns.len();
            for c in columns {
                let declared = c
                    .col_type
                    .as_ref()
                    .ok_or_else(|| crate::error::not_supported("missing column type"))?;
                r.columns.push(
                    typer
                        .definition_column(c.col_name.as_str(), declared)
                        .map_err(analysis_error)?,
                );
            }
            for (c, col) in columns.iter().zip(&r.columns[start..]) {
                for constraint in &c.constraints {
                    use ast::ColumnConstraint::*;
                    match &constraint.constraint {
                        Default(e) => bind(&r, e, Some((col, true)))?,
                        Generated { expr, .. } => bind(&r, expr, Some((col, false)))?,
                        Check { expr, .. } => bind(&r, expr, None)?,
                        _ => {}
                    }
                }
            }
            for c in constraints {
                if let ast::TableConstraint::Check { expr, .. } = &c.constraint {
                    bind(&r, expr, None)?;
                }
            }
        }
        self.state.borrow_mut().completed.clauses = clauses;
        Ok(())
    }

    fn analysis(&self) -> std::result::Result<Analysis, Error> {
        let mut state = self.state.borrow_mut();
        let State {
            bound,
            returning,
            completed,
            dml,
            ..
        } = &mut *state;
        let typer = self.typer(bound);
        let query = if *dml {
            let names = vec![String::new(); returning.query.targets.len()];
            returning.output = true;
            typer.finish_arm(std::mem::take(returning), names)?
        } else {
            std::mem::take(completed)
        };
        typer.finish(query)
    }

    fn typer<'a>(&'a self, bound: &'a BoundStatement) -> Typer<'a> {
        match &self.source {
            Source::Session(c) => Typer::new(
                c,
                Inputs {
                    read_literal: Some(c),
                    ..Default::default()
                },
                &self.params,
                bound,
            ),
            Source::Snapshot { catalog, inputs } => {
                Typer::new(*catalog, *inputs, &self.params, bound)
            }
        }
    }

    fn lookup(&self, name: &ast::QualifiedName) -> Result<Relation> {
        let Source::Snapshot {
            catalog, inputs, ..
        } = &self.source
        else {
            unreachable!()
        };
        let namespaces = match &name.namespace {
            Some(ns) => vec![catalog
                .namespace(ns.as_str())
                .ok_or_else(|| crate::sqlstate_error("42P01", "unknown relation", None))?],
            None => catalog
                .namespace("pg_temp")
                .into_iter()
                .chain(catalog.search_path().iter().copied())
                .collect(),
        };
        let relation = namespaces
            .into_iter()
            .find_map(|ns| {
                inputs
                    .relations
                    .iter()
                    .find(|r| r.name == name.name.as_str() && r.namespace == ns)
            })
            .ok_or_else(|| {
                crate::sqlstate_error(
                    "42P01",
                    format!("relation {} does not exist", name.name.as_str()),
                    None,
                )
            })?;
        Ok(relation.clone())
    }

    fn resolve_operands(
        &self,
        expr: &mut ast::Expr,
        bind: Option<&SubqueryBinder<'_>>,
        resolve: impl FnOnce(&mut Typer<'_>, &mut Arm, &ast::Expr) -> Result<()>,
    ) -> Result<()> {
        let bindings = Bindings::default();
        let observe = |e: &ast::Expr, node: &TypedExpr, source| bindings.record(e, node, source);
        self.with_arm(bind, Some(&observe), |typer, arm| resolve(typer, arm, expr))?;
        if let Some(bind) = bind {
            bind.restore(expr)?;
        }
        self.lower_expression(expr, bindings)
    }

    fn with_arm<T>(
        &self,
        bind: Option<&SubqueryBinder<'_>>,
        observe: Option<&dyn Fn(&ast::Expr, &TypedExpr, Option<ast::DialectType>)>,
        resolve: impl FnOnce(&mut Typer<'_>, &mut Arm) -> Result<T>,
    ) -> Result<T> {
        let mut state = self.state.borrow_mut();
        let bind_query = |id: ast::TableInternalId| {
            let key = usize::from(id);
            if !self.state.borrow().bound.subqueries.contains_key(&key) {
                bind.unwrap().bind(id).map_err(|e| {
                    let report = crate::error::ErrorReport::from(&e);
                    Error::Rejected(turso_pg_typing::resolve::ResolveError::Analysis {
                        code: report.sqlstate,
                        step: report.message,
                    })
                })?;
            }
            Ok(self.state.borrow().bound.subqueries[&key].clone())
        };
        let analyze = |bound: &BoundStatement, arm: &mut Arm| {
            let mut typer = self.typer(bound);
            if matches!(self.source, Source::Session(_)) {
                typer.observe = observe;
            }
            if bind.is_some() {
                typer.bind_subquery = Some(&bind_query);
            }
            resolve(&mut typer, arm)
        };
        if bind.is_some() {
            // Binding a subquery calls back into this statement. Keep the
            // parent's column depths and release its borrow for the child.
            let (bound, arm) = state.current_arm();
            let bound = bound.clone();
            let mut arm = std::mem::take(arm);
            drop(state);
            let output = analyze(&bound, &mut arm)?;
            state = self.state.borrow_mut();
            *state.current_arm().1 = arm;
            Ok(output)
        } else {
            let (bound, arm) = state.current_arm();
            analyze(bound, arm)
        }
    }

    fn lower_expression(&self, expr: &mut ast::Expr, bindings: Bindings) -> Result<()> {
        if let Source::Session(c) = &self.source {
            if !self.skip_execution() {
                let result = bindings.lower(
                    expr,
                    c.source.schema(),
                    &c.source.connection().syms.read(),
                    &self.params.borrow(),
                );
                if let Err(error) = result {
                    return self.execution_error(error);
                }
            }
        }
        Ok(())
    }

    fn read_columns(
        &self,
        expr: &ast::Expr,
        bound: &mut BoundStatement,
        context: &dyn BoundColumns,
    ) -> Result<()> {
        turso_core::walk_expr(expr, &mut |node| {
            if let ast::Expr::Column { table, .. } = node {
                let (source, depth) = context
                    .source(*table)
                    .ok_or_else(|| crate::error::not_supported("unbound table"))?;
                let id = usize::from(*table);
                if let Some(kind) = context.join_type(*table) {
                    bound.joins.insert(id, kind);
                }
                if let Some((d, _)) = bound.tables.get_mut(&id) {
                    *d = depth;
                } else {
                    bound
                        .tables
                        .insert(id, (depth, self.descriptor(source, *table, context)?));
                }
            }
            Ok(turso_core::WalkControl::Continue)
        })?;
        Ok(())
    }

    fn target_column(
        &self,
        table: &turso_core::schema::Table,
        column: &turso_core::schema::Column,
    ) -> Result<Column> {
        match &self.source {
            Source::Session(c) => c.column(table.name(), column),
            Source::Snapshot { inputs, .. } => {
                let index = table
                    .columns()
                    .iter()
                    .position(|c| std::ptr::eq(c, column))
                    .unwrap();
                inputs
                    .relations
                    .iter()
                    .find(|r| r.name == table.name())
                    .and_then(|r| r.columns.get(index))
                    .cloned()
                    .ok_or_else(|| crate::error::not_supported("missing assignment target"))
            }
        }
    }

    fn descriptor(
        &self,
        table: &turso_core::schema::Table,
        id: ast::TableInternalId,
        context: &dyn BoundColumns,
    ) -> Result<Relation> {
        let name = table.name();
        if !matches!(table, turso_core::schema::Table::FromClauseSubquery(_)) {
            if let Source::Snapshot { inputs, .. } = &self.source {
                return inputs
                    .relations
                    .iter()
                    .find(|r| r.name == name)
                    .cloned()
                    .ok_or_else(|| {
                        crate::error::not_supported(format!("missing descriptor for {name}"))
                    });
            }
        }
        let mut relation = Relation {
            name: name.into(),
            ..Default::default()
        };
        // FIXME(pg-catalog): Some virtual catalogs omit or reorder columns.
        // Match pg_attribute by name until all catalogs use overlays that
        // declare the PostgreSQL types. Then use the bound columns directly.
        let class = turso_pg_catalog::PG_CLASS
            .iter()
            .find(|r| matches!(table, turso_core::schema::Table::Virtual(_)) && r.relname == name);
        for (idx, c) in table.columns().iter().enumerate() {
            let column_name = c.name.as_str();
            let column = if matches!(table, turso_core::schema::Table::FromClauseSubquery(_)) {
                let ty = context.column_type(id, idx).ok_or_else(|| {
                    crate::error::not_supported(format!(
                        "untyped query output {name}.{column_name}"
                    ))
                })?;
                Column {
                    name: column_name.into(),
                    ty,
                    collation: 0,
                }
            } else if let Some(a) = class.and_then(|class| {
                turso_pg_catalog::PG_ATTRIBUTE.iter().find(|a| {
                    a.attrelid == class.oid && a.attname == column_name && !a.attisdropped
                })
            }) {
                Column {
                    name: column_name.into(),
                    ty: ast::DialectType {
                        id: ast::TypeId(a.atttypid),
                        modifier: ast::TypeMod(a.atttypmod),
                    },
                    collation: a.attcollation,
                }
            } else if let Source::Session(catalog) = &self.source {
                catalog.column(name, c)?
            } else {
                return Err(crate::error::not_supported("column metadata"));
            };
            relation.columns.push(column);
        }
        if let Some(t) = table.btree() {
            relation.primary_key = t
                .primary_key_columns
                .iter()
                .filter_map(|(name, _)| relation.columns.iter().position(|c| c.name == *name))
                .collect();
        }
        Ok(relation)
    }
}

impl StatementTyping for Statement<'_> {
    fn analysis_only(&self) -> bool {
        matches!(self.source, Source::Snapshot { .. })
    }
    fn execution_error(&self, error: turso_core::LimboError) -> Result<()> {
        let mut state = self.state.borrow_mut();
        use turso_core::LimboError;
        if state.dml
            || state.queries.is_empty()
            || !matches!(
                error,
                LimboError::ParseError(_)
                    | LimboError::NotSupported(_)
                    | LimboError::InvalidFunctionType { .. }
                    | LimboError::Dialect(_)
            )
        {
            return Err(error);
        }
        state.execution_error.get_or_insert(error);
        Ok(())
    }
    fn skip_execution(&self) -> bool {
        self.analysis_only() || self.state.borrow().execution_error.is_some()
    }
    fn relation(&self, name: &ast::QualifiedName) -> Result<Vec<String>> {
        let relation = self.lookup(name)?;
        Ok(relation.columns.iter().map(|c| c.name.clone()).collect())
    }

    fn table_function(
        &self,
        id: ast::TableInternalId,
        table: &turso_core::schema::Table,
        args: &mut [Box<ast::Expr>],
        bind: Option<&SubqueryBinder<'_>>,
    ) -> Result<()> {
        let name = turso_pg_parser::translator::written_table_function(table.name());
        for arg in args.iter_mut() {
            self.expression(arg, SubqueryOrigin::ExprWithoutFromClause, false, bind)?;
        }
        let mut state = self.state.borrow_mut();
        let (bound, arm) = state.current_arm();
        if table.name() == "json_each" {
            // The recordset translator reads the JSON document from
            // value and the name of its kind from type. This scan is
            // internal. User calls of json_each scan pg_json_each.
            let mut columns = vec![];
            for (column, oid) in [("key", 23), ("value", 114), ("type", 25)] {
                columns.push(Column {
                    name: column.into(),
                    ty: ast::DialectType {
                        id: ast::TypeId(oid),
                        modifier: ast::TypeMod::NONE,
                    },
                    collation: Builtins.pg_type(i64::from(oid)).unwrap().collation,
                });
            }
            let relation = Relation {
                name: table.name().into(),
                columns,
                ..Default::default()
            };
            bound.tables.insert(id.into(), (0, relation));
            return Ok(());
        }
        let Some(name) = name else { return Ok(()) };
        let typer = self.typer(bound);
        let clauses = &mut arm.query.clauses;
        let values = clauses.split_off(clauses.len() - args.len());
        let mut relation = Relation {
            name: name.into(),
            ..Default::default()
        };
        // transformRangeFunction expands a multi-argument unnest into one
        // independently resolved call per array.
        if name == "unnest" {
            for value in values {
                clauses.push(
                    typer
                        .project_call(&mut relation, vec![value])
                        .map_err(analysis_error)?,
                );
            }
        } else {
            clauses.push(
                typer
                    .project_call(&mut relation, values)
                    .map_err(analysis_error)?,
            );
        }
        for (col, physical) in relation.columns.iter_mut().zip(table.columns()) {
            col.name = physical.name.clone();
        }
        bound.tables.insert(id.into(), (0, relation));
        Ok(())
    }

    fn table_source(
        &self,
        id: ast::TableInternalId,
        alias: Option<&ast::As>,
        name: &ast::QualifiedName,
        syntax: Option<&ast::TableSyntax>,
        args: &mut [Box<ast::Expr>],
        bind: Option<&SubqueryBinder<'_>>,
    ) -> Result<(String, Vec<String>)> {
        let mut relation = self.with_arm(bind, None, |typer, arm| {
            let clauses = &mut arm.query.clauses;
            Ok(match syntax {
                Some(ast::TableSyntax::Functions {
                    definitions,
                    ordinality,
                }) => typer
                    .table_function(
                        alias.map_or(&name.name, ast::As::name).as_str(),
                        args,
                        definitions,
                        *ordinality,
                        clauses,
                    )
                    .map_err(analysis_error)?,
                Some(ast::TableSyntax::Sample { method, repeatable }) => {
                    let table = self.lookup(name)?;
                    clauses.push(
                        typer
                            .sample(&table, method, args, *repeatable)
                            .map_err(analysis_error)?,
                    );
                    table
                }
                _ => self.lookup(name)?,
            })
        })?;
        if let Some(bind) = bind {
            for arg in args {
                bind.restore(arg)?;
            }
        }
        if let Some(ast::As::TableColumns { columns, .. }) = alias {
            if columns.len() > relation.columns.len() {
                return Err(crate::sqlstate_error(
                    "42P10",
                    "too many table aliases",
                    None,
                ));
            }
            for (column, label) in relation.columns.iter_mut().zip(columns) {
                column.name = label.as_str().into();
            }
        }
        let names = relation.columns.iter().map(|c| c.name.clone()).collect();
        let name = relation.name.clone();
        self.state
            .borrow_mut()
            .bound
            .tables
            .insert(id.into(), (0, relation));
        Ok((name, names))
    }
    fn check_order(&self, expr: &ast::Expr) -> Result<()> {
        if matches!(expr, ast::Expr::Literal(ast::Literal::Keyword(word)) if turso_pg_parser::role_keyword::RoleKeyword::from_word(word).is_some())
        {
            return Ok(());
        }
        if let ast::Expr::Literal(value) = expr {
            if !matches!(value,ast::Literal::Numeric(n) if n.parse::<i32>().is_ok() && n!="-2147483648")
            {
                return Err(crate::sqlstate_error(
                    "42601",
                    "non-integer constant in sort key",
                    None,
                ));
            }
        }
        Ok(())
    }
    fn invalid_compound_order(&self, expr: &ast::Expr) -> Result<()> {
        let state = match expr {
            ast::Expr::Id(_) => "42703",
            ast::Expr::Qualified(..) | ast::Expr::DoublyQualified(..) => "42P01",
            _ => "0A000",
        };
        Err(crate::sqlstate_error(
            state,
            "invalid ORDER BY of a set operation",
            None,
        ))
    }
    fn same_target(&self, left: usize, right: usize) -> bool {
        let state = self.state.borrow();
        let targets = &state.queries.last().unwrap().arm.query.targets;
        targets[left] == targets[right]
    }
    fn order_target(&self, index: usize, expr: &ast::Expr) -> Result<()> {
        let mut state = self.state.borrow_mut();
        let (bound, arm) = state.current_arm();
        self.typer(bound)
            .order_target(arm, index, expr)
            .map_err(analysis_error)
    }
    fn sort_key_indexes(&self) -> Vec<usize> {
        let state = self.state.borrow();
        let arm = &state.queries.last().unwrap().arm;
        let clauses = &arm.query.clauses;
        arm.sort_keys
            .iter()
            .enumerate()
            .map(|(i, &key)| {
                arm.sort_keys[..i]
                    .iter()
                    .position(|&prev| clauses[prev] == clauses[key])
                    .unwrap_or(i)
            })
            .collect()
    }
    fn query_depth(&self) -> usize {
        self.state.borrow().queries.len()
    }
    fn binding_error(
        &self,
        depth: usize,
        subquery: bool,
        error: turso_core::LimboError,
    ) -> ast::Expr {
        let report = crate::error::ErrorReport::from(&error);
        let mut state = self.state.borrow_mut();
        state.queries.truncate(depth);
        let errors = &mut state.bound.errors;
        let index = errors.len();
        errors.push((
            subquery,
            Error::Rejected(turso_pg_typing::resolve::ResolveError::Analysis {
                code: report.sqlstate,
                step: report.message,
            }),
        ));
        ast::Expr::BindingError(index)
    }
    fn output_name(&self, expr: &ast::Expr) -> Option<String> {
        let state = self.state.borrow();
        let typer = self.typer(&state.bound);
        let name = typer.output_name(expr);
        (name != "?column?").then(|| name.into())
    }
    fn insert_columns(
        &self,
        table: &turso_core::schema::Table,
        columns: &[&turso_core::schema::Column],
    ) -> Result<()> {
        let mut seen = std::collections::HashSet::new();
        let mut state = self.state.borrow_mut();
        for c in columns {
            if !seen.insert(&c.name) {
                return Err(crate::sqlstate_error(
                    "42701",
                    "duplicate INSERT column",
                    None,
                ));
            }
            state.insert.push(self.target_column(table, c)?);
        }
        Ok(())
    }
    fn insert_default(&self, position: usize) -> Result<()> {
        let mut state = self.state.borrow_mut();
        let State {
            bound,
            insert,
            returning,
            queries,
            ..
        } = &mut *state;
        let col = insert
            .get(position)
            .ok_or_else(|| crate::sqlstate_error("42601", "too many INSERT values", None))?;
        let value = self
            .typer(bound)
            .assigned(&ast::Expr::Default, col, false)
            .map_err(analysis_error)?;
        match queries.last_mut() {
            Some(q) => q.arm.query.targets.push(value),
            None => returning.query.clauses.push(value),
        }
        Ok(())
    }

    fn update_column(
        &self,
        table: &turso_core::schema::Table,
        index: usize,
        duplicate: bool,
        default: bool,
    ) -> Result<()> {
        if duplicate {
            return Err(crate::sqlstate_error(
                "42601",
                "duplicate UPDATE column",
                None,
            ));
        }
        let mut state = self.state.borrow_mut();
        let col = self.target_column(table, &table.columns()[index])?;
        let State {
            bound,
            returning,
            set_values,
            ..
        } = &mut *state;
        let typer = self.typer(bound);
        let clauses = &mut returning.query.clauses;
        // DEFAULT has no operands to bind. Its type comes from the target.
        if default {
            clauses.push(
                typer
                    .assigned(&ast::Expr::Default, &col, false)
                    .map_err(analysis_error)?,
            );
        } else {
            let idx = set_values
                .pop_front()
                .ok_or_else(|| crate::error::not_supported("multi-column assignment"))?;
            clauses[idx] = typer
                .assign(clauses[idx].clone(), &col)
                .map_err(analysis_error)?;
        }
        Ok(())
    }

    fn start_query(&self, compound: bool, insert: bool) {
        self.state.borrow_mut().queries.push(Query {
            compound,
            insert,
            ..Default::default()
        });
    }
    fn start_arm(&self, select: &ast::OneSelect, order_by: &[ast::SortedColumn]) {
        let mut state = self.state.borrow_mut();
        let q = state.queries.last_mut().unwrap();
        q.left = std::mem::take(&mut q.arm.query);
        q.arm = Arm::new(select, order_by);
        q.arm.insert = q.insert && !q.compound;
        q.arm.output = !q.compound && !q.insert;
    }

    fn expression_columns(&self, expr: &ast::Expr, context: &dyn BoundColumns) -> Result<()> {
        self.read_columns(expr, &mut self.state.borrow_mut().bound, context)
    }

    fn expression(
        &self,
        expr: &mut ast::Expr,
        place: SubqueryOrigin,
        insert_value: bool,
        bind: Option<&SubqueryBinder<'_>>,
    ) -> Result<()> {
        use SubqueryOrigin::*;
        let mut state = self.state.borrow_mut();
        let is_select = !state.queries.is_empty();
        // UPDATE FROM binds SET as a SELECT list. In INSERT that scope
        // belongs to the conflict target, which supplies no SET value.
        let assignment = !is_select
            && !insert_value
            && (matches!(place, DmlSet) || state.insert.is_empty() && matches!(place, SelectList));
        let place = match place {
            SelectList if is_select => Place::Target,
            SelectWhere | DmlWhere => Place::Predicate,
            SelectHaving => Place::Having,
            SelectOrderBy => Place::Order,
            SelectGroupBy => Place::Group,
            SelectLimitOffset => Place::Limit,
            DmlReturning => Place::Returning,
            DmlSet if insert_value => Place::Insert,
            _ => Place::Assignment,
        };
        let start = state.current_arm().1.query.clauses.len();
        drop(state);
        self.resolve_operands(expr, bind, |typer, arm, expr| {
            typer
                .analyze_bound(arm, place, expr)
                .map_err(analysis_error)
        })?;
        if assignment {
            let mut state = self.state.borrow_mut();
            let end = state.current_arm().1.query.clauses.len();
            state.set_values.extend(start..end);
        }
        Ok(())
    }

    fn window_definitions(
        &self,
        expr: &mut ast::Expr,
        bind: Option<&SubqueryBinder<'_>>,
    ) -> Result<()> {
        self.resolve_operands(expr, bind, |typer, arm, expr| {
            turso_core::walk_expr(expr, &mut |e| {
                if let ast::Expr::FunctionCall { filter_over, .. }
                | ast::Expr::FunctionCallStar { filter_over, .. } = e
                {
                    if let Some(ast::Over::Window(w)) = filter_over.over_clause.as_deref() {
                        arm.query
                            .clauses
                            .extend(typer.window(w).map_err(analysis_error)?);
                        return Ok(turso_core::WalkControl::SkipChildren);
                    }
                }
                Ok(turso_core::WalkControl::Continue)
            })?;
            Ok(())
        })
    }

    fn finish_arm(
        &self,
        names: Vec<String>,
        sources: &[(ast::TableInternalId, &str, &str)],
    ) -> Result<Vec<ast::DialectType>> {
        let mut state = self.state.borrow_mut();
        let State {
            bound,
            queries,
            insert,
            ..
        } = &mut *state;
        let q = queries.last_mut().unwrap();
        let width = q.arm.values;
        q.arm.query.set_sources(sources);
        let typer = self.typer(bound);
        let mut result = typer
            .finish_arm(std::mem::take(&mut q.arm), names)
            .map_err(analysis_error)?;
        let types = result.targets.iter().map(|e| e.ty).collect();
        if q.insert && !q.compound && width.is_none() {
            assign_insert_row(&typer, &mut result.targets, insert)?;
        }
        q.arm.query = result;
        Ok(types)
    }
    fn combine(&self, op: ast::CompoundOperator) -> Result<()> {
        let mut state = self.state.borrow_mut();
        let State { bound, queries, .. } = &mut *state;
        let q = queries.last_mut().unwrap();
        self.typer(bound)
            .combine(&mut q.left, std::mem::take(&mut q.arm.query), op)
            .map_err(analysis_error)?;
        q.arm.query = std::mem::take(&mut q.left);
        Ok(())
    }
    fn finish_query(&self) -> Result<Vec<ast::DialectType>> {
        let mut state = self.state.borrow_mut();
        let q = state.queries.pop().unwrap();
        let mut result = q.arm.query;
        let types = if q.compound {
            result.targets.iter().map(|e| e.ty).collect()
        } else {
            vec![]
        };
        if q.insert {
            let State {
                bound,
                returning,
                insert,
                ..
            } = &mut *state;
            let typer = self.typer(bound);
            // The set operation supplies one row type. Its arms, including
            // VALUES, must resolve their own types before assignment.
            if q.compound {
                assign_insert_row(&typer, &mut result.targets, insert)?;
            }
            returning
                .query
                .add_source(&typer, result)
                .map_err(analysis_error)?;
        } else {
            state.completed = result;
        }
        // Subqueries can still constrain the parent's type. Only the outer
        // query can check the parameter vector and reject execution.
        if state.queries.is_empty() && !state.dml && !self.analysis_only() {
            let error = state.execution_error.take();
            drop(state);
            let signature = self.finish()?;
            if let Some(error) = error {
                return Err(error);
            }
            self.state.borrow_mut().signature = Some(signature);
        }
        Ok(types)
    }

    fn lower_limit(&self, expr: &mut ast::Expr, offset: bool) {
        if !self.analysis_only() {
            turso_pg_parser::translator::PostgreSQLTranslator::lower_limit(expr, offset);
        }
    }
    fn derived_sample(&self) -> Result<()> {
        Err(crate::error::not_supported(
            "TABLESAMPLE on a derived table",
        ))
    }
    fn table_namespace(&self, id: ast::TableInternalId, name: &str) -> bool {
        let Source::Snapshot { catalog, .. } = &self.source else {
            unreachable!()
        };
        self.state
            .borrow()
            .bound
            .tables
            .get(&usize::from(id))
            .is_some_and(|(_, t)| Some(t.namespace) == catalog.namespace(name))
    }
    fn group_names(&self, expr: &ast::Expr) -> bool {
        matches!(expr,ast::Expr::FunctionCall{schema_expr,..} if matches!(schema_expr.syntax.as_deref(),Some(Syntax::GroupingSet(_))))
    }
    fn expanded_fields(&self) -> Vec<(String, ast::DialectType)> {
        let mut state = self.state.borrow_mut();
        std::mem::take(&mut state.queries.last_mut().unwrap().arm.fields)
    }
    fn values_row(&self) -> Result<()> {
        let mut state = self.state.borrow_mut();
        let State {
            bound,
            insert,
            returning,
            queries,
            ..
        } = &mut *state;
        // PostgreSQL transforms every expression in a row before assigning
        // target types. The next row can use parameters resolved by this one.
        let Some(query) = queries.last_mut() else {
            return assign_insert_row(&self.typer(bound), &mut returning.query.clauses, insert);
        };
        let arm = &mut query.arm;
        let end = arm.query.targets.len();
        let width = end - arm.row_start;
        if arm.row_start != 0 && arm.values != Some(width) {
            return Err(crate::sqlstate_error("42601", "VALUES width", None));
        }
        if arm.insert {
            assign_insert_row(
                &self.typer(bound),
                &mut arm.query.targets[arm.row_start..],
                insert,
            )?;
        }
        arm.values = Some(width);
        arm.row_start = end;
        Ok(())
    }
    fn sort_operand<'a>(&self, expr: &'a ast::Expr) -> &'a ast::Expr {
        self.typer(&self.state.borrow().bound).sort_operand(expr)
    }
    fn group_target(&self, index: usize) -> Result<()> {
        let mut state = self.state.borrow_mut();
        let State { bound, queries, .. } = &mut *state;
        self.typer(bound)
            .group_target(&mut queries.last_mut().unwrap().arm, index)
            .map_err(analysis_error)
    }
    fn recursive(&self, id: ast::TableInternalId, operator: ast::CompoundOperator) -> Result<()> {
        let mut state = self.state.borrow_mut();
        let State {
            bound, completed, ..
        } = &mut *state;
        let mut union = bound.subqueries.remove(&usize::from(id)).unwrap();
        self.typer(bound)
            .combine(&mut union, std::mem::take(completed), operator)
            .map_err(analysis_error)?;
        *completed = union;
        let initial = &bound.tables[&usize::from(id)].1;
        assert_eq!(initial.columns.len(), completed.targets.len());
        for (column, result) in initial.columns.iter().zip(&completed.targets) {
            if column.ty != result.ty {
                return Err(crate::sqlstate_error(
                    "42804",
                    "recursive column type",
                    None,
                ));
            }
            if column.collation != result.collation {
                return Err(crate::sqlstate_error(
                    "42P21",
                    "recursive column collation",
                    None,
                ));
            }
        }
        Ok(())
    }
    fn subquery(&self, id: ast::TableInternalId, exists: bool) {
        let mut state = self.state.borrow_mut();
        let q = std::mem::take(&mut state.completed);
        // Core can discard the targets of EXISTS. In that case, execution
        // cannot catch a literal that needs an unavailable input function.
        if exists && state.missing_input.is_none() {
            if let Source::Session(catalog) = &self.source {
                state.missing_input = q.targets.iter().find_map(|t| catalog.missing_input(t));
            }
        }
        state.bound.subqueries.insert(id.into(), q);
    }

    fn copy_subquery(&self, source: ast::TableInternalId, target: ast::TableInternalId) {
        let mut state = self.state.borrow_mut();
        let queries = &mut state.bound.subqueries;
        let query = queries[&usize::from(source)].clone();
        queries.insert(target.into(), query);
    }

    fn record_source(
        &self,
        id: ast::TableInternalId,
        table: &turso_core::schema::Table,
        recursive: bool,
    ) -> Result<()> {
        let mut state = self.state.borrow_mut();
        let mut source = std::mem::take(&mut state.completed);
        let (bound, parent) = state.current_arm();
        // Core applies the column aliases of a CTE or view to the table.
        let mut columns: Vec<_> = table
            .columns()
            .iter()
            .zip(&source.targets)
            .map(|(c, e)| Column {
                name: c.name.clone(),
                ty: e.ty,
                collation: e.collation,
            })
            .collect();
        if recursive {
            let typer = self.typer(bound);
            for column in &mut columns {
                typer.recursive_column(column).map_err(analysis_error)?;
            }
        }
        let relation = Relation {
            name: table.name().into(),
            columns,
            record_fields: std::mem::take(&mut source.record_fields),
            ..Default::default()
        };
        bound.tables.insert(id.into(), (0, relation));
        if recursive {
            bound.subqueries.insert(id.into(), source);
            return Ok(());
        }
        parent
            .query
            .add_source(&self.typer(bound), source)
            .map_err(analysis_error)
    }

    fn column_types(&self) -> Result<Vec<ast::Type>> {
        let Source::Session(c) = &self.source else {
            unreachable!()
        };
        let state = self.state.borrow();
        let signature = state
            .signature
            .as_ref()
            .expect("CREATE TABLE AS query is complete");
        signature
            .results
            .iter()
            .map(|&ty| {
                let (registered, array_dimensions) =
                    crate::typing::registered_type(ty.id, c.source.schema())
                        .ok_or_else(|| crate::error::not_supported(format!("type {}", ty.id.0)))?;
                Ok(ast::Type {
                    name: registered.stored_name().to_owned(),
                    size: crate::pg_type::column_size(ty)?,
                    array_dimensions,
                })
            })
            .collect()
    }
    fn finish(&self) -> Result<StatementTypes> {
        if let Some(signature) = self.state.borrow_mut().signature.take() {
            return Ok(signature);
        }
        let result = self.analysis().map_err(analysis_error)?;
        if let Some(oid) = self.state.borrow().missing_input {
            return Err(crate::error::not_supported(format!(
                "input of type {}",
                Builtins.format_type_name(oid)
            )));
        }
        Ok(StatementTypes {
            parameters: result.parameters,
            results: result.query.targets.iter().map(|e| e.ty).collect(),
        })
    }
}

fn assign_insert_row(typer: &Typer<'_>, row: &mut [TypedExpr], columns: &[Column]) -> Result<()> {
    for (index, value) in row.iter_mut().enumerate() {
        let col = columns
            .get(index)
            .ok_or_else(|| crate::sqlstate_error("42601", "too many INSERT values", None))?;
        *value = typer.assign(value.clone(), col).map_err(analysis_error)?;
    }
    Ok(())
}

#[derive(Default)]
struct Bindings(RefCell<std::collections::HashMap<*const ast::Expr, Binding>>);

impl Bindings {
    fn lower(
        self,
        expr: &mut ast::Expr,
        schema: &Schema,
        syms: &SymbolTable,
        params: &BTreeMap<u32, u32>,
    ) -> Result<()> {
        let mut bindings = self.0.into_inner();
        turso_core::walk_expr_mut_post(expr, &mut |e| {
            if let ast::Expr::Parameter(p) = e {
                if let Some(&ty) = params.get(&p.index.get()).filter(|&&t| t != 705) {
                    *p = ast::Parameter::declared(p.index, schema_type_name(schema, ty)?);
                }
            }
            if let Some(b) = bindings.remove(&std::ptr::from_ref(e)) {
                lower(schema, syms, e, &b).map_err(crate::error::sql_parse_error)?;
            }
            turso_pg_parser::translator::lower_row_null_test(e);
            Ok(())
        })?;
        assert!(bindings.is_empty(), "analyzed operand was not lowered");
        Ok(())
    }

    fn record(&self, e: &ast::Expr, node: &TypedExpr, source: Option<ast::DialectType>) {
        // Only the current expression is borrowed. Lower it in postorder so
        // no parent moves a child before it consumes its type. Generated
        // operands and copies of a window each have their own identity.
        let bindings = &self.0;
        use ast::Expr;
        if matches!(
            e,
            Expr::FunctionCall { .. }
                | Expr::FunctionCallStar { .. }
                | Expr::Unary(..)
                | Expr::Binary(..)
                | Expr::Cast { .. }
                | Expr::Collate(..)
                | Expr::Literal(_)
        ) {
            bindings.borrow_mut().insert(
                std::ptr::from_ref(e),
                Binding {
                    kind: node.kind.clone(),
                    result: node.ty,
                    inputs: node
                        .children
                        .iter()
                        .map(|c| (c.ty, coercion_source(c)))
                        .collect(),
                    source,
                },
            );
        }
    }
}

struct Binding {
    kind: Kind,
    result: ast::DialectType,
    inputs: Vec<(ast::DialectType, Option<ast::DialectType>)>,
    source: Option<ast::DialectType>,
}

fn coercion_source(node: &TypedExpr) -> Option<ast::DialectType> {
    match node.kind {
        Kind::Coerce(_) => Some(node.children[0].ty),
        _ => None,
    }
}

const UNKNOWN: ast::DialectType = ast::DialectType {
    id: ast::TypeId(705),
    modifier: ast::TypeMod::NONE,
};

/// Lower a selected operation. Keep its children on error because
/// window definitions in them can still constrain the statement.
fn lower(
    schema: &Schema,
    syms: &SymbolTable,
    expr: &mut ast::Expr,
    binding: &Binding,
) -> std::result::Result<(), ParseError> {
    use ast::Expr;
    use turso_pg_parser::translator::PG_TYPEOF_OID;
    if let Expr::FunctionCall { name, args, .. } = &mut *expr {
        if args.len() == 1 && is_cast_call(name.as_str(), binding) {
            let ty = schema_type_name(schema, binding.result.id.0)
                .map_err(|_| ParseError::not_supported(format!("cast to {name}")))?;
            *expr = Expr::Cast {
                binding: Some(ast::CastBinding {
                    source: binding.inputs.first().map_or(UNKNOWN, |input| input.0),
                    result: binding.result,
                }),
                expr: args.pop().unwrap(),
                type_name: Some(ty),
            };
        }
    }
    if let Expr::Cast {
        binding: slot @ None,
        ..
    } = &mut *expr
    {
        // A scan projects a register as its declared type.
        let source = binding.source.unwrap_or_else(|| {
            assert!(matches!(binding.kind, Kind::Construct("register")));
            binding.result
        });
        *slot = Some(ast::CastBinding {
            source,
            result: binding.result,
        });
    }
    match (&binding.kind, &mut *expr) {
        (Kind::Field(_), Expr::FunctionCall { .. }) => {
            return Err(ParseError::not_supported("composite field selection"));
        }
        (Kind::Collate, Expr::Collate(arg, name)) if name.as_str() == "default" => {
            *expr = *std::mem::take(arg);
            return Ok(());
        }
        (
            Kind::BooleanTest { value, negated },
            Expr::Unary(ast::UnaryOperator::TruthTest { .. }, operand),
        ) => {
            let operand = std::mem::take(operand);
            *expr = match value {
                Some(v) => Expr::Binary(
                    operand,
                    if *negated {
                        ast::Operator::IsNot
                    } else {
                        ast::Operator::Is
                    },
                    Box::new(Expr::Literal(if *v {
                        ast::Literal::True
                    } else {
                        ast::Literal::False
                    })),
                ),
                None if *negated => Expr::NotNull(operand),
                None => Expr::IsNull(operand),
            };
            return Ok(());
        }
        (Kind::Constant(_), Expr::Literal(ast::Literal::String(_)))
            if binding.result.id.0 == 25 =>
        {
            *expr = Expr::Cast {
                binding: Some(ast::CastBinding {
                    source: UNKNOWN,
                    result: binding.result,
                }),
                expr: Box::new(std::mem::take(expr)),
                type_name: crate::function_resolution::cast_type(25),
            };
            return Ok(());
        }
        (Kind::Constant(_), Expr::Literal(value @ ast::Literal::Numeric(_))) => {
            *expr = Expr::TypedConst {
                value: value.clone(),
                ty: binding.result,
            };
            return Ok(());
        }
        (
            kind,
            Expr::Cast {
                binding: _,
                expr: operand,
                type_name: Some(name),
            },
        ) if name.size.is_none()
            && !name.is_array()
            && matches!(binding.result.id.0, 20 | 21 | 23) =>
        {
            if let Kind::Coerce(turso_pg_typing::resolve::ArgCoercion::Function(oid)) = kind {
                let function = ast::FunctionId(*oid as u32);
                if syms.resolve_function_id(function, 1).is_some() {
                    *expr = Expr::typed_call(
                        function,
                        vec![std::mem::take(operand)],
                        binding.result.id,
                        None,
                    );
                    return Ok(());
                }
            } else if matches!(
                kind,
                Kind::Column { .. }
                    | Kind::Parameter(_)
                    | Kind::Operator { .. }
                    | Kind::Constant(ast::Literal::Numeric(_))
            ) {
                *expr = *std::mem::take(operand);
                return Ok(());
            }
        }
        (
            Kind::Array,
            Expr::FunctionCall {
                args, schema_expr, ..
            },
        ) => {
            if matches!(binding.result.id.0, 22 | 30) {
                return Err(ParseError::not_supported(
                    "a cast of an ARRAY constructor to a vector",
                ));
            }
            if binding.inputs.iter().any(|(t, _)| t.id.0 == 1700) {
                return Err(ParseError::not_supported("function array(numeric)"));
            }
            coerce_arguments(schema, args, binding)?;
            schema_expr.result = Some(binding.result);
            schema_expr.lowered = true;
        }
        (
            Kind::Function {
                oid: PG_TYPEOF_OID, ..
            },
            Expr::FunctionCall { args, .. },
        ) => {
            // Evaluate the operand even when it is NULL. A value alone does not identify its type.
            let (ty, _) = binding.inputs[0];
            args.push(Box::new(Expr::TypedConst {
                value: ast::Literal::Numeric(ty.id.0.to_string()),
                ty: ast::DialectType {
                    id: ast::TypeId(26),
                    modifier: ast::TypeMod::NONE,
                },
            }));
            *expr = Expr::typed_call(
                ast::FunctionId(PG_TYPEOF_OID),
                std::mem::take(args),
                binding.result.id,
                None,
            );
            return Ok(());
        }
        (
            Kind::Function { oid, direct, .. },
            Expr::FunctionCall {
                name,
                args,
                schema_expr,
                ..
            },
        ) => {
            if *direct != 0 && matches!(Builtins.aggregate(*oid), Some(('h', _))) {
                return Err(ParseError::not_supported("hypothetical-set aggregate"));
            }
            if let Some(lookup) = turso_pg_parser::translator::description_lookup(*oid, args) {
                *expr = lookup;
                return Ok(());
            }
            let implementation = crate::procs::PROCS
                .iter()
                .find(|r| r.oid == i64::from(*oid) && r.name == name.as_str())
                .filter(|row| crate::procs::is_resolved(row.name));
            if let Some(row) = implementation {
                if crate::procs::UNIMPLEMENTED_SOURCES.contains(&row.source) {
                    return Err(ParseError::not_supported(format!(
                        "{}() with arguments of these types",
                        row.name
                    )));
                }
                *name = ast::Name::exact(row.source.to_owned());
                schema_expr.lowered = true;
            }
            if *direct != 0 || implementation.is_some() {
                coerce_arguments(schema, args, binding)?;
            }
            schema_expr.function = Some(ast::FunctionId(*oid));
            schema_expr.result = Some(binding.result);
        }
        (Kind::Function { .. }, Expr::FunctionCallStar { schema_expr, .. }) => {
            schema_expr.result = Some(binding.result);
        }
        (
            Kind::Operator { quantifier, .. },
            Expr::FunctionCall {
                schema_expr, args, ..
            },
        ) => {
            if let Some(quantifier) = quantifier {
                let negated = *quantifier == Quantifier::All;
                if let Some(list) = scalar_array_list(args, negated) {
                    *expr = list;
                } else {
                    schema_expr.result = Some(binding.result);
                    if negated {
                        schema_expr.operator = Some("=".into());
                        *expr =
                            Expr::Unary(ast::UnaryOperator::Not, Box::new(std::mem::take(expr)));
                    }
                }
                return Ok(());
            }
            // NOT ILIKE is a single operator. A boolean NOT would reject
            // a set-valued operand and change which ORDER BY keys match.
            if schema_expr.operator.as_deref() == Some("!~~*") {
                schema_expr.result = Some(binding.result);
                schema_expr.operator = Some("~~*".into());
                *expr = Expr::Unary(ast::UnaryOperator::Not, Box::new(std::mem::take(expr)));
                return Ok(());
            }
            if let Some(op @ ("~*" | "!~*")) = schema_expr.operator.as_deref() {
                let [lhs, pattern]: [_; 2] = std::mem::take(args).try_into().unwrap();
                *expr = Expr::Like {
                    lhs,
                    not: op == "!~*",
                    op: ast::LikeOperator::Regexp,
                    rhs: Box::new(Expr::Binary(
                        Box::new(Expr::Literal(ast::Literal::String("'(?i)'".into()))),
                        ast::Operator::Concat,
                        pattern,
                    )),
                    escape: None,
                };
                return Ok(());
            }
            if schema_expr.operator.as_deref() == Some("<@") {
                // Core executes containment in the opposite direction.
                let [left, right]: [Box<Expr>; 2] = std::mem::take(args).try_into().unwrap();
                *expr = Expr::Binary(right, ast::Operator::ArrayContains, left);
                return Ok(());
            }
            if schema_expr.operator.as_deref() == Some("?") {
                coerce_arguments(schema, args, binding)?;
            }
            assert!(schema_expr.operator.is_some());
            schema_expr.result = Some(binding.result);
        }
        (Kind::Operator { oid, function, .. }, Expr::Binary(..) | Expr::Unary(..)) => {
            let id = ast::FunctionId(*function);
            if syms.resolve_function_id(id, binding.inputs.len()).is_some()
                && binding.inputs.len()
                    == if matches!(expr, Expr::Unary(..)) {
                        1
                    } else {
                        2
                    }
            {
                let args = match std::mem::take(expr) {
                    Expr::Binary(l, _, r) => vec![l, r],
                    Expr::Unary(_, e) => vec![e],
                    _ => unreachable!(),
                };
                let args = args
                    .into_iter()
                    .zip(&binding.inputs)
                    .map(|(arg, (ty, _))| match *arg {
                        Expr::Literal(value @ ast::Literal::String(_)) => Box::new(Expr::Cast {
                            binding: Some(ast::CastBinding {
                                source: UNKNOWN,
                                result: *ty,
                            }),
                            expr: Box::new(Expr::Literal(value)),
                            type_name: crate::function_resolution::cast_type(i64::from(ty.id.0)),
                        }),
                        Expr::Literal(value @ ast::Literal::Numeric(_)) => {
                            Box::new(Expr::TypedConst { value, ty: *ty })
                        }
                        _ => arg,
                    })
                    .collect();
                *expr = Expr::typed_call(id, args, binding.result.id, Builtins.comparison(*oid));
                return Ok(());
            }
            // A storage concatenation would join the serialized documents
            // as text. It cannot execute the selected jsonb operator.
            if matches!(expr, Expr::Binary(_, ast::Operator::Concat, _))
                && turso_pg_catalog::PgProc::by_oid(*function)
                    .is_some_and(|row| row.proname == "jsonb_concat")
            {
                return Err(ParseError::not_supported("jsonb concatenation"));
            }
        }
        _ => {}
    }
    Ok(())
}

// Keep the executor's scalar comparison rules for a one-dimensional
// constructor. The array has already coerced each element to its common type.
fn scalar_array_list(args: &mut [Box<ast::Expr>], not: bool) -> Option<ast::Expr> {
    use crate::cast_planning::is_array_constructor;
    let [array, value] = args else { return None };
    let ast::Expr::FunctionCall {
        name,
        args: elements,
        ..
    } = &mut **array
    else {
        return None;
    };
    if name.as_str() != "array" || elements.iter().any(|e| is_array_constructor(e)) {
        return None;
    }
    Some(ast::Expr::InList {
        lhs: std::mem::take(value),
        not,
        rhs: std::mem::take(elements),
    })
}

// A function can have the name of a type and still do something other
// than cast. Only a pg_cast entry identifies a selected cast function.
fn is_cast_call(name: &str, binding: &Binding) -> bool {
    use turso_pg_typing::resolve::CastMethod;
    let target = i64::from(binding.result.id.0);
    if Builtins.pg_type_oid(name) != Some(target) {
        return false;
    }
    match binding.kind {
        turso_pg_typing::Kind::Function { oid, .. } => {
            let [(input, _)] = binding.inputs.as_slice() else {
                return false;
            };
            Builtins
                .pg_cast(i64::from(input.id.0), target)
                .is_some_and(|row| row.method == CastMethod::Function(i64::from(oid)))
        }
        _ => true,
    }
}

fn coerce_arguments(
    schema: &Schema,
    args: &mut [Box<ast::Expr>],
    binding: &Binding,
) -> std::result::Result<(), ParseError> {
    for (arg, (ty, cast)) in args.iter_mut().zip(&binding.inputs) {
        if cast.is_some() || matches!(&**arg, ast::Expr::Literal(ast::Literal::String(_))) {
            let target = schema_type_name(schema, ty.id.0)
                .map_err(|_| ParseError::not_supported(format!("argument of type {}", ty.id.0)))?;
            let value = std::mem::replace(arg.as_mut(), ast::Expr::Literal(ast::Literal::Null));
            **arg = ast::Expr::Cast {
                binding: Some(ast::CastBinding {
                    source: cast.unwrap_or(UNKNOWN),
                    result: *ty,
                }),
                expr: Box::new(value),
                type_name: Some(target),
            };
        }
    }
    Ok(())
}

pub(crate) fn type_name(conn: &Connection, oid: u32) -> Result<ast::Type> {
    schema_type_name(&conn.current_schema(), oid)
}

fn schema_type_name(schema: &Schema, oid: u32) -> Result<ast::Type> {
    let oid = i64::from(oid);
    let element = crate::pg_type::built_in_array_element(oid);
    let (name, array) = if let Some(ty) = element.or_else(|| crate::pg_type::built_in_type(oid)) {
        (ty.name.to_owned(), element.is_some())
    } else {
        let ty = crate::catalog::custom_type(schema, oid)
            .ok_or_else(|| crate::error::not_supported(format!("type {oid}")))?;
        (ty.def.stored_name().to_owned(), ty.array_oid == oid)
    };
    Ok(ast::Type {
        name,
        size: None,
        array_dimensions: u32::from(array),
    })
}

enum CatalogSource<'a> {
    Session(Arc<Connection>, Arc<Schema>),
    Stored(&'a Schema),
}

impl CatalogSource<'_> {
    fn schema(&self) -> &Schema {
        match self {
            Self::Session(_, schema) => schema,
            Self::Stored(schema) => schema,
        }
    }

    fn connection(&self) -> &Arc<Connection> {
        let Self::Session(conn, _) = self else {
            unreachable!("stored schema binding has no session")
        };
        conn
    }
}

struct SessionCatalog<'a> {
    source: CatalogSource<'a>,
    path: Vec<i64>,
    functions: Vec<(String, crate::sql_functions::FunctionRow)>,
}

impl<'a> SessionCatalog<'a> {
    fn new(conn: &Arc<Connection>) -> Result<Self> {
        let mut path = Builtins.search_path().to_vec();
        path.extend(
            conn.search_order()
                .iter()
                .map(|q| crate::namespace::namespace_oid(q.target.id)),
        );
        Self::from_schema(
            CatalogSource::Session(conn.clone(), conn.current_schema()),
            path,
        )
    }

    fn from_schema(source: CatalogSource<'a>, path: Vec<i64>) -> Result<Self> {
        let schema = source.schema();
        let mut functions = vec![];
        if let Some(state) = crate::schema_state::schema_state(schema) {
            for function in state.functions.iter() {
                if let Some(row) = function.resolver_row()? {
                    functions.push((function.name.clone(), row));
                }
            }
        }
        Ok(Self {
            source,
            path,
            functions,
        })
    }

    fn missing_input(&self, expr: &TypedExpr) -> Option<i64> {
        if matches!(expr.kind, Kind::Constant(ast::Literal::String(_))) {
            let oid = i64::from(expr.ty.id.0);
            if crate::pg_type::built_in_type(oid).is_none()
                && crate::pg_type::built_in_array_element(oid).is_none()
                && crate::catalog::custom_type(self.source.schema(), oid).is_none()
            {
                return Some(oid);
            }
        }
        expr.children
            .iter()
            .find_map(|child| self.missing_input(child))
    }
}

impl turso_pg_typing::LiteralReader for SessionCatalog<'_> {
    fn read_literal(
        &self,
        oid: i64,
        text: &str,
    ) -> std::result::Result<(), turso_pg_typing::resolve::ResolveError> {
        let error = |e: turso_core::LimboError| {
            let report = crate::error::ErrorReport::from(&e);
            turso_pg_typing::resolve::ResolveError::Analysis {
                code: report.sqlstate,
                step: report.message,
            }
        };
        if let Some(read) = crate::pg_type::type_input(oid) {
            return read(Some(self.source.connection()), text)
                .map(|_| ())
                .map_err(error);
        }
        let element = if let Some(ty) = crate::pg_type::built_in_array_element(oid) {
            ty.oid
        } else {
            let schema = self.source.schema();
            let Some(entry) = crate::catalog::custom_type(schema, oid) else {
                return Ok(());
            };
            if entry.oid == oid {
                let ty = entry.def;
                if let Some(labels) = ty.enum_values() {
                    turso_core::types::EnumValue::position_of(labels, text).ok_or_else(|| {
                        error(turso_core::LimboError::invalid_enum_label(
                            ty.display_name().to_owned(),
                            text.to_owned(),
                        ))
                    })?;
                }
                return Ok(());
            }
            entry.oid
        };
        let array =
            turso_core::read_text_array_of_texts(text).map_err(|e| error(e.into_error(text)))?;
        for item in array.leaves().map_err(error)? {
            if let turso_core::Value::Text(value) = item {
                self.read_literal(element, value.as_str())?;
            }
        }
        Ok(())
    }
}

impl SessionCatalog<'_> {
    fn column(&self, name: &str, col: &turso_core::schema::Column) -> Result<Column> {
        let missing =
            || crate::error::not_supported(format!("column type {} in {name}", col.ty_str));
        let element = crate::catalog::stored_type_oid(self.source.schema(), &col.ty_str)
            .ok_or_else(missing)?;
        let oid = if col.array_dimensions() > 0 {
            self.pg_type(element).ok_or_else(missing)?.array_type
        } else {
            element
        };
        let row = self.pg_type(oid).ok_or_else(missing)?;
        Ok(Column {
            name: col.name.clone(),
            ty: ast::DialectType {
                id: ast::TypeId(oid.try_into().expect("a type OID fits in u32")),
                modifier: ast::TypeMod(
                    crate::catalog::attribute_typmod(col)
                        .try_into()
                        .expect("type modifier fits in i32"),
                ),
            },
            collation: row.collation,
        })
    }
}

#[turso_macros::delegate(to = Builtins)]
impl Catalog for SessionCatalog<'_> {
    fn collation(&self, ns: Option<i64>, name: &str) -> Option<u32> {
        // The storage AST spells COLLATE "C" as COLLATE BINARY.
        Builtins.collation(ns, if name == "BINARY" { "C" } else { name })
    }
    fn search_path(&self) -> &[i64] {
        &self.path
    }

    fn namespace(&self, name: &str) -> Option<i64> {
        if matches!(name, "main" | "temp") {
            return None;
        }
        Builtins.namespace(name).or_else(|| {
            match &self.source {
                CatalogSource::Session(conn, _) => conn.qualifier(name).map(|q| q.target.id),
                CatalogSource::Stored(schema) => schema.namespace_named(name),
            }
            .map(crate::namespace::namespace_oid)
        })
    }

    fn type_oid(&self, name: &str) -> Option<u32> {
        crate::catalog::stored_type_oid(self.source.schema(), name)
            .and_then(|oid| oid.try_into().ok())
            .or_else(|| {
                self.path
                    .iter()
                    .find_map(|&ns| self.qualified_type(ns, name))
            })
    }

    fn qualified_type(&self, namespace: i64, name: &str) -> Option<u32> {
        Builtins.qualified_type(namespace, name).or_else(|| {
            crate::catalog::user_types(self.source.schema()).find_map(|ty| {
                if crate::catalog::type_namespace_oid(ty.def) != namespace {
                    return None;
                }
                if ty.def.display_name() == name {
                    ty.oid.try_into().ok()
                } else if ty.array_oid != 0 && name.strip_prefix('_') == Some(ty.def.display_name())
                {
                    ty.array_oid.try_into().ok()
                } else {
                    None
                }
            })
        })
    }

    fn function(&self, oid: u32) -> Option<turso_pg_typing::FunctionRow> {
        Builtins.function(oid).or_else(|| {
            let (_, row) = self
                .functions
                .iter()
                .find(|(_, r)| r.oid == i64::from(oid))?;
            Some(turso_pg_typing::FunctionRow {
                arg_count: row.arg_types.len(),
                result: row.result.try_into().ok()?,
            })
        })
    }
}

#[turso_macros::delegate(to = Builtins)]
impl ResolverCatalog for SessionCatalog<'_> {
    fn pg_type_oid(&self, name: &str) -> Option<i64> {
        self.type_oid(name).map(i64::from)
    }

    fn pg_type(&self, oid: i64) -> Option<TypeRow> {
        if let Some(row) = Builtins.pg_type(oid) {
            return Some(row);
        }
        let schema = self.source.schema();
        let ty = crate::catalog::custom_type(schema, oid)?;
        let td = ty.def;
        let is_array = ty.array_oid == oid;
        if td.is_domain && !is_array {
            let base = crate::catalog::stored_type_oid(schema, td.base())?;
            let row = self.pg_type(base)?;
            // FIXME(pg-catalog): domain_in accepts NULL. Read proisstrict
            // from the domain's input function when pg_type links it.
            return Some(TypeRow {
                base,
                kind: TypeKind::Domain,
                category: row.category,
                collation: row.collation,
                is_preferred: false,
                input_strict: false,
                subscript: Subscript::None,
                array_element: 0,
                array_type: ty.array_oid,
            });
        }
        if !td.is_domain {
            td.enum_values()?;
        }
        // FIXME(pg-catalog): enum_in and array_in are strict. Read
        // their pg_proc rows when the local catalog exposes them.
        Some(TypeRow {
            base: 0,
            collation: if is_array {
                self.pg_type(ty.oid)?.collation
            } else {
                0
            },
            is_preferred: false,
            input_strict: true,
            kind: if is_array {
                TypeKind::Base
            } else {
                TypeKind::Enum
            },
            category: if is_array { 'A' } else { 'E' },
            subscript: if is_array {
                Subscript::Array
            } else {
                Subscript::None
            },
            array_element: if is_array { ty.oid } else { 0 },
            array_type: if is_array { 0 } else { ty.array_oid },
        })
    }

    fn format_type_name(&self, oid: i64) -> String {
        if let CatalogSource::Session(conn, _) = &self.source {
            if let Some(name) = crate::catalog::custom_type_name(conn, oid) {
                return name;
            }
        }
        if let Some(row) = Builtins.pg_type(oid).filter(|row| row.array_element != 0) {
            return format!("{}[]", PgCatalog.format_type_name(row.array_element));
        }
        PgCatalog.format_type_name(oid)
    }

    fn pg_proc(&self, name: &str) -> Vec<ProcRow<'_>> {
        let mut rows = Builtins.pg_proc(name);
        rows.extend(
            self.functions
                .iter()
                .filter(|(n, _)| n == name)
                .map(|(_, row)| row.proc_row()),
        );
        rows
    }
}
