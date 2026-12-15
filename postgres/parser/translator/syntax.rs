//! Written SQL forms that use the ordinary call argument walker.
use super::{
    ast, extract_key_columns, function_call, type_name_integer_typmods,
    type_size_of_modifiers, ParseError, PostgreSQLTranslator,
};
use pg_query::protobuf as pg;

use ast::{CallSyntax as Syntax, JsonKind};
impl PostgreSQLTranslator {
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
