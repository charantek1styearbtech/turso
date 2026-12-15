//! Written SQL forms that use the ordinary call argument walker.
use super::{
    ast, extract_key_columns, type_name_integer_typmods,
    type_size_of_modifiers, ParseError,
};
use pg_query::protobuf as pg;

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
