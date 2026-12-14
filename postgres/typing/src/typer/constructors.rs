// PostgreSQL 18.6 parse_expr.c. See licenses/postgres-license.md.
use super::*;
use ast::{JsonConstructor, JsonEncoding, JsonFormat, JsonFormatType};

const JSONOID: i64 = 114;
const JSONBOID: i64 = 3802;

impl Typer<'_> {
    // transformJsonConstructorOutput and coerceJsonFuncExpr.
    pub(super) fn json(&self, ctor: &JsonConstructor, args: Vec<TypedExpr>) -> Result<TypedExpr> {
        let label = match ctor.kind {
            ast::JsonKind::Object => "json_object",
            ast::JsonKind::Array => "json_array",
        };
        let Some(output) = &ctor.output else {
            let oid = if args.iter().any(|e| e.oid() == JSONBOID) {
                JSONBOID
            } else {
                JSONOID
            };
            return self.construct(label, oid, args);
        };
        let target = self.named_type(&output.target)?;
        let oid = i64::from(target.id.0);
        if output.setof || self.type_row(oid)?.kind == TypeKind::Pseudo {
            return Err(reject("0A000", "JSON returning type"));
        }
        let format = output.format.format_type;
        let encoding = output.format.encoding;
        if format == JsonFormatType::Json
            && encoding != JsonEncoding::Default
            && (oid != 17 || encoding != JsonEncoding::Utf8)
        {
            return Err(reject("0A000", "JSON output encoding"));
        }
        let base = if format == JsonFormatType::Jsonb
            || (format == JsonFormatType::Default && oid == JSONBOID)
        {
            JSONBOID
        } else {
            JSONOID
        };
        let result = self.construct(label, base, args)?;
        if base == JSONOID && oid == 17 {
            let text = self.specific_type(result, 25)?;
            return self.json_encoding("convert_to", text, encoding);
        }
        self.convert(result, target, Coercion::Assignment)
            .map_err(|err| match err {
                Error::Rejected(e) if e.sqlstate() == "42804" => {
                    reject("42846", "JSON output cast")
                }
                other => other,
            })
    }

    // transformJsonValueExpr converts unknown values to text. Keys are
    // ordinary expressions and do not go through this conversion.
    pub(super) fn json_value(&self, format: JsonFormat, mut value: TypedExpr) -> Result<TypedExpr> {
        if value.oid() == UNKNOWNOID {
            value = self.specific_type(value, 25)?;
        }
        if format.format_type == JsonFormatType::Default {
            return Ok(value);
        }
        if format.encoding != JsonEncoding::Default && value.oid() != 17 {
            return Err(reject("42804", "JSON input encoding"));
        }
        if matches!(value.oid(), JSONOID | JSONBOID) {
            return Ok(value);
        }
        if value.oid() == 17 {
            value = self.json_encoding("convert_from", value, format.encoding)?;
        } else if self.type_row(value.oid())?.category != TYPCATEGORY_STRING {
            return Err(reject("42804", "JSON input type"));
        }
        let target = if format.format_type == JsonFormatType::Jsonb {
            JSONBOID
        } else {
            JSONOID
        };
        self.convert(value, ty(target), Coercion::Explicit)
    }

    fn json_encoding(
        &self,
        name: &str,
        input: TypedExpr,
        encoding: JsonEncoding,
    ) -> Result<TypedExpr> {
        let label = match encoding {
            JsonEncoding::Default | JsonEncoding::Utf8 => "UTF8",
            JsonEncoding::Utf16 => "UTF16",
            JsonEncoding::Utf32 => "UTF32",
        };
        let enc = self.node(Kind::Constant(Literal::String(label.into())), 19, vec![])?;
        self.function_call(
            &["pg_catalog".into(), name.into()],
            vec![input, enc],
            Default::default(),
        )
    }
}
