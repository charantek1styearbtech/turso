//! Written SQL forms that use the ordinary call argument walker.
use super::{
    ast, extract_key_columns, function_call, type_name_integer_typmods,
    type_size_of_modifiers, ParseError, PostgreSQLTranslator,
};
use pg_query::protobuf::{self as pg, node::Node};

use ast::{CallSyntax as Syntax, JsonKind};
impl PostgreSQLTranslator {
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
        "SELECT 1 AS n FROM pg_class AS c(x)",
        "SELECT 1 BETWEEN SYMMETRIC 0 AND 2",
        "SELECT ARRAY[1,2] OPERATOR(app.||) ARRAY[3]",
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
