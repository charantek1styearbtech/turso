//! Type the expressions of a statement as core binds their names.

use std::sync::Arc;
use turso_core::schema::Schema;
use turso_core::{ast, walk_expr_mut, Connection, Result, SymbolTable, WalkControl};
use turso_pg_parser::ParseError;
use turso_pg_typing::catalog::Column;
use turso_pg_typing::resolve::Catalog as ResolverCatalog;
use turso_pg_typing::resolve::{catalog::Subscript, ProcRow, TypeKind, TypeRow};
use turso_pg_typing::{Builtins, Catalog, Error, Kind, TypedExpr};

use crate::catalog::TypingMode;
use crate::function_resolution::resolve_error;
use crate::resolve::PgCatalog;

/// Types `expr` with the PostgreSQL 18 typer. If the typer can't type all of
/// `expr`, strict `typing` refuses `expr`, and fallback `typing` types each
/// operator and cast in `expr` that the typer can type.
///
/// PostgreSQL types an operator or a cast from its operands only
/// (transformExpr works from the leaves up). A string literal or a parameter
/// is the exception: it gets its type from where it is used. The typer types
/// neither, so a subexpression that it types has the type that PostgreSQL
/// gives it in any place.
///
/// An expression that PostgreSQL rejects fails with the error of PostgreSQL in
/// both modes.
pub(crate) fn type_expr(
    expr: &mut ast::Expr,
    context: &dyn ast::TypingContext,
    typing: TypingMode,
) -> Result<()> {
    match turso_pg_typing::type_expr(expr, &RegisteredNames, context) {
        Ok((typed, _)) => {
            *expr = typed;
            return Ok(());
        }
        Err(Error::Rejected(error)) => return Err(resolve_error(&error)),
        Err(Error::Unsupported(reason)) if typing == TypingMode::Strict => {
            return Err(crate::error::not_supported(format_args!(
                "an expression that the PostgreSQL typer can't type ({reason:?})"
            )));
        }
        Err(Error::Unsupported(_)) => {}
    }
    // FIXME(pg-catalog): the parts that the typer can't type fall back to the
    // hand-written rules (read_literal_operands, check_custom_types,
    // typing::type_of). Remove TypingMode::Fallback once the typer covers every
    // node, so that strict typing is the only mode.
    walk_expr_mut(expr, &mut |node| {
        // A constant or a column alone keeps its node, because the
        // hand-written rules of the expression that holds it read that node.
        match turso_pg_typing::type_expr(node, &RegisteredNames, context) {
            Ok((typed @ ast::Expr::TypedCall { .. }, _)) => {
                *node = typed;
                Ok(WalkControl::SkipChildren)
            }
            Err(Error::Rejected(error)) => Err(resolve_error(&error)),
            _ => Ok(WalkControl::Continue),
        }
    })?;
    Ok(())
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
            Kind::Operator { .. },
            Expr::FunctionCall {
                schema_expr, args, ..
            },
        ) => {
            // NOT ILIKE is a single operator. A boolean NOT would reject
            // a set-valued operand and change which ORDER BY keys match.
            if schema_expr.operator.as_deref() == Some("!~~*") {
                schema_expr.result = Some(binding.result);
                schema_expr.operator = Some("~~*".into());
                *expr = Expr::Unary(ast::UnaryOperator::Not, Box::new(std::mem::take(expr)));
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
