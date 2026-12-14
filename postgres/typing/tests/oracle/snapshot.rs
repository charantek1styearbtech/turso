//! Catalog of the reference session, including its temporary row types.
use crate::live_pg::LivePg;
use std::collections::{HashMap, HashSet};
use turso_ast::{DialectType, TypeId, TypeMod};
use turso_pg_typing::catalog::{Column, Relation};
use turso_pg_typing::resolve::{self, catalog::Subscript, CastMethod, ProcRow, TypeKind, TypeRow};
use turso_pg_typing::{Catalog, Coercion, FunctionRow, OperatorCandidate, OperatorRow};

#[derive(Default)]
pub struct Snapshot {
    pub binder: std::cell::OnceCell<turso_pg::Connection>,
    db: String,
    namespaces: HashMap<String, i64>,
    path: Vec<i64>,
    readers: HashMap<i64, (String, i32, i64)>,
    types: HashMap<i64, TypeRow>,
    names: HashMap<(i64, String), u32>,
    visible: HashMap<String, i64>,
    display: HashMap<i64, String>,
    casts: HashMap<(i64, i64), resolve::CastRow>,
    operators: HashMap<String, Vec<OperatorCandidate>>,
    opclasses: HashMap<String, Vec<i64>>,
    offsets: HashMap<i64, Vec<i64>>,
    negators: HashMap<u32, u32>,
    strategies: HashMap<u32, u8>,
    default_orderings: HashSet<u32>,
    outputs: HashMap<u32, Vec<(String, u32)>>,
    argnames: HashMap<i64, Vec<String>>,
    procs: HashMap<String, Vec<Proc>>,
    functions: HashMap<u32, FunctionRow>,
    sets: HashSet<u32>,
    aggregates: HashMap<u32, (char, usize)>,
    ranges: HashMap<i64, (i64, i64, i64)>,
    collations: HashMap<(Option<i64>, String), u32>,
    parents: HashSet<(i64, i64)>,
    pub relations: Vec<Relation>,
}

struct Proc {
    oid: i64,
    ns: i64,
    kind: char,
    args: Vec<i64>,
    result: i64,
    variadic: i64,
    defaults: usize,
}

impl Snapshot {
    pub fn connection(&self) -> &turso_pg::Connection {
        self.binder.get_or_init(|| {
            let (_, db) = turso_pg::open_database(
                ":memory:",
                None,
                turso_pg::OpenFlags::default(),
                turso_pg::DatabaseOpts::new(),
            )
            .unwrap();
            turso_pg::Connection::connect(&db).unwrap()
        })
    }
    /// Supply the selected type's input routine. The only inputs to this
    /// probe are the base OID chosen by Rust and the unquoted constant.
    /// PostgreSQL never sees the enclosing expression here.
    pub fn read_literal(
        &self,
        pg: &LivePg,
        oid: i64,
        text: &str,
    ) -> Result<(), resolve::ResolveError> {
        let escaped = text.replace('\\', "\\\\").replace('\'', "''");
        let (name, nargs, param) = &self.readers[&oid];
        let args = match nargs {
            1 => String::new(),
            2 => format!(", {param}::oid"),
            3 => format!(", {param}::oid, -1"),
            _ => panic!("unexpected input signature for {name}"),
        };
        let Err(err) = pg.query(&format!(
            "SELECT {name}(E'{escaped}'::cstring{args}) IS NULL"
        )) else {
            return Ok(());
        };
        let (state, message) = (err.sqlstate, err.message);
        // ResolveError uses static codes. Fail the harness on unexpected
        // server errors, including timeouts and connection failures.
        let code = [
            "0A000", "22000", "22001", "22003", "22007", "22008", "22009", "22015", "22021",
            "22023", "2202E", "22P02", "22P05", "3F000", "42601", "42602", "42704", "42804",
            "42P01", "54000",
        ]
        .into_iter()
        .find(|&c| c == state)
        .unwrap_or_else(|| panic!("unexpected input error for OID {oid}, {state} {message}"));
        Err(resolve::ResolveError::Analysis {
            code,
            step: message,
        })
    }

    pub fn read(pg: &LivePg) -> Self {
        let rows = |sql: &str| {
            pg.query(sql)
                .unwrap()
                .into_iter()
                .map(|row| row.into_iter().map(Option::unwrap).collect::<Vec<_>>())
        };
        pg.query("BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY")
            .unwrap();
        let mut s = Self::default();
        for r in rows(
            "SELECT current_database(), current_setting('server_version_num'), pg_my_temp_schema()",
        ) {
            assert_eq!(r[1].parse::<u32>().unwrap() / 10000, 18);
            s.db.clone_from(&r[0]);
            s.namespaces.insert("pg_temp".into(), num(&r[2]));
        }
        for r in rows("SELECT oid,nspname FROM pg_namespace") {
            s.namespaces.insert(r[1].clone(), num(&r[0]));
        }
        for r in rows(
            "SELECT x::regnamespace::oid FROM unnest(current_schemas(true)) x WHERE
             x::regnamespace::oid <> pg_my_temp_schema()",
        ) {
            s.path.push(num(&r[0]));
        }
        for r in rows(
            "SELECT t.oid, typname, typnamespace, typtype, typcategory, typispreferred,
             typelem, typarray, typbasetype, typcollation, typsubscript::regproc,
             pg_type_is_visible(t.oid) IS TRUE, format_type(t.oid, NULL),
             p.proisstrict, format('%I.%I', n.nspname, p.proname), p.pronargs,
             CASE WHEN typelem = 0 THEN t.oid ELSE typelem END
             FROM pg_type t JOIN pg_proc p ON p.oid = t.typinput
             JOIN pg_namespace n ON n.oid = p.pronamespace WHERE typisdefined",
        ) {
            let oid = num(&r[0]);
            s.readers
                .insert(oid, (r[14].clone(), num(&r[15]), num(&r[16])));
            let subscript = match r[10].as_str() {
                "array_subscript_handler" => Subscript::Array,
                "raw_array_subscript_handler" => Subscript::Raw(num(&r[6])),
                "jsonb_subscript_handler" => Subscript::Jsonb,
                "-" => Subscript::None,
                other => panic!("unknown subscript handler {other}"),
            };
            let kind = match r[3].as_str() {
                "b" => TypeKind::Base,
                "d" => TypeKind::Domain,
                "c" => TypeKind::Composite,
                "e" => TypeKind::Enum,
                "p" => TypeKind::Pseudo,
                "r" => TypeKind::Range,
                "m" => TypeKind::Multirange,
                other => panic!("unknown type kind {other}"),
            };
            s.types.insert(
                oid,
                TypeRow {
                    base: num(&r[8]),
                    collation: num(&r[9]),
                    subscript,
                    category: num(&r[4]),
                    is_preferred: r[5] == "t",
                    input_strict: r[13] == "t",
                    kind,
                    array_element: if subscript == Subscript::Array {
                        num(&r[6])
                    } else {
                        0
                    },
                    array_type: num(&r[7]),
                },
            );
            s.names.insert((num(&r[2]), r[1].clone()), oid as u32);
            if r[11] == "t" {
                s.visible.insert(r[1].clone(), oid);
            }
            s.display.insert(oid, r[12].clone());
        }
        for r in rows(
            "SELECT castsource, casttarget, castfunc::oid, castcontext, castmethod FROM
             pg_cast",
        ) {
            s.casts.insert(
                (num(&r[0]), num(&r[1])),
                resolve::CastRow {
                    context: match r[3].as_str() {
                        "i" => Coercion::Implicit,
                        "a" => Coercion::Assignment,
                        "e" => Coercion::Explicit,
                        _ => unreachable!(),
                    },
                    method: match r[4].as_str() {
                        "b" => CastMethod::Binary,
                        "f" => CastMethod::Function(num(&r[2])),
                        "i" => CastMethod::InputOutput,
                        _ => unreachable!(),
                    },
                },
            );
        }
        for r in rows(
            "SELECT oid, oprnamespace, oprname, oprleft, oprright, oprresult, oprcode::oid,
             oprnegate FROM pg_operator ORDER BY oid",
        ) {
            s.negators.insert(num(&r[0]), num(&r[7]));
            s.operators
                .entry(r[2].clone())
                .or_default()
                .push(OperatorCandidate {
                    namespace: num(&r[1]),
                    left: (r[3] != "0").then(|| num(&r[3])),
                    right: num(&r[4]),
                    row: OperatorRow {
                        oid: num(&r[0]),
                        result: num(&r[5]),
                        function: num(&r[6]),
                    },
                });
        }
        for r in rows(
            "SELECT amname,opcintype FROM pg_opclass JOIN pg_am ON opcmethod = pg_am.oid
             WHERE opcdefault",
        ) {
            s.opclasses
                .entry(r[0].clone())
                .or_default()
                .push(num(&r[1]));
        }
        for r in rows(
            "SELECT opcintype, amprocrighttype FROM pg_amproc
            JOIN pg_opclass ON opcfamily=amprocfamily AND opcintype=amproclefttype
            JOIN pg_am ON opcmethod=pg_am.oid
            WHERE opcdefault AND amname='btree' AND amprocnum=3",
        ) {
            s.offsets.entry(num(&r[0])).or_default().push(num(&r[1]));
        }
        for r in rows(
            "SELECT amopopr, amopstrategy, EXISTS (
                 SELECT FROM pg_opclass WHERE opcdefault AND opcfamily=amopfamily
                 AND opcintype=amoplefttype AND amoplefttype=amoprighttype
             ) FROM pg_amop JOIN pg_am ON amopmethod = pg_am.oid
             WHERE amname = 'btree' AND amoppurpose = 's'",
        ) {
            *s.strategies.entry(num(&r[0])).or_default() |= 1 << num::<u8>(&r[1]);
            if r[2] == "t" {
                s.default_orderings.insert(num(&r[0]));
            }
        }
        for r in rows(
            "SELECT p.oid, n.name FROM pg_proc p CROSS JOIN LATERAL unnest(proargnames)
             WITH ORDINALITY n(name, i) WHERE proargmodes IS NULL OR proargmodes[i] IN
             ('i', 'b', 'v') ORDER BY p.oid, i",
        ) {
            s.argnames.entry(num(&r[0])).or_default().push(r[1].clone());
        }
        for r in rows(
            "SELECT p.oid, coalesce(proargnames[i], ''), proallargtypes[i]
             FROM pg_proc p CROSS JOIN LATERAL generate_subscripts(proargmodes, 1) AS i
             WHERE proargmodes[i] IN ('o','b','t') ORDER BY p.oid, i",
        ) {
            s.outputs
                .entry(num(&r[0]))
                .or_default()
                .push((r[1].clone(), num(&r[2])));
        }
        for r in rows(
            "SELECT oid, proname, pronamespace, prokind, proargtypes, prorettype,
             provariadic, pronargdefaults, proretset FROM pg_proc ORDER BY oid",
        ) {
            let p = Proc {
                oid: num(&r[0]),
                ns: num(&r[2]),
                kind: num(&r[3]),
                args: r[4].split_whitespace().map(num).collect(),
                result: num(&r[5]),
                variadic: num(&r[6]),
                defaults: num(&r[7]),
            };
            s.functions.insert(
                p.oid as u32,
                FunctionRow {
                    arg_count: p.args.len(),
                    result: p.result as u32,
                },
            );
            if r[8] == "t" {
                s.sets.insert(p.oid as u32);
            }
            s.procs.entry(r[1].clone()).or_default().push(p);
        }
        for r in rows("SELECT aggfnoid::oid,aggkind,aggnumdirectargs FROM pg_aggregate") {
            s.aggregates.insert(num(&r[0]), (num(&r[1]), num(&r[2])));
        }
        for r in rows("SELECT rngtypid,rngsubtype,rngmultitypid FROM pg_range") {
            let range = (num(&r[0]), num(&r[1]), num(&r[2]));
            s.ranges.insert(range.0, range);
            s.ranges.insert(range.2, range);
        }
        for r in rows(
            "SELECT collname, oid, collnamespace, pg_collation_is_visible(oid) IS TRUE FROM
             pg_collation WHERE collencoding IN (-1,
             pg_char_to_encoding(current_setting('server_encoding')))",
        ) {
            s.collations
                .insert((Some(num(&r[2])), r[0].clone()), num(&r[1]));
            if r[3] == "t" {
                s.collations.insert((None, r[0].clone()), num(&r[1]));
            }
        }
        for r in rows(
            "WITH RECURSIVE ancestors(c, p) AS (SELECT inhrelid, inhparent FROM pg_inherits
             UNION SELECT c, inhparent FROM ancestors JOIN pg_inherits ON inhrelid = p)
             SELECT l.reltype, r.reltype FROM ancestors JOIN pg_class l ON l.oid = c JOIN
             pg_class r ON r.oid = p",
        ) {
            s.parents.insert((num(&r[0]), num(&r[1])));
        }
        for r in rows(
            "SELECT c.relname, c.relnamespace, c.reltype, a.attname, a.atttypid,
             a.atttypmod, a.attcollation, c.relkind, (a.attnum = ANY (k.conkey)) IS TRUE
             FROM pg_class c JOIN pg_attribute a ON a.attrelid = c.oid
             LEFT JOIN pg_constraint k ON k.conrelid = c.oid AND k.contype = 'p'
             AND NOT k.condeferrable WHERE c.reltype<>0 AND a.attnum>0 AND NOT a.attisdropped AND
             pg_table_is_visible(c.oid) ORDER BY c.oid, a.attnum",
        ) {
            let row_type = num(&r[2]);
            if s.relations.last().is_none_or(|t| t.row_type != row_type) {
                s.relations.push(Relation {
                    name: r[0].clone(),
                    namespace: num(&r[1]),
                    row_type,
                    relkind: Some(num(&r[7])),
                    ..Default::default()
                });
            }
            let relation = s.relations.last_mut().unwrap();
            if r[8] == "t" {
                relation.primary_key.push(relation.columns.len());
            }
            relation.columns.push(Column {
                name: r[3].clone(),
                ty: DialectType {
                    id: TypeId(num(&r[4])),
                    modifier: TypeMod(num(&r[5])),
                },
                collation: num(&r[6]),
            });
        }
        let counts = rows(
            "SELECT (SELECT count(*) FROM pg_proc), (SELECT count(*) FROM pg_operator),
             (SELECT count(*) FROM pg_cast), (SELECT count(*) FROM pg_type WHERE
             typisdefined)",
        )
        .next()
        .unwrap();
        assert_eq!(
            counts.iter().map(|c| num::<usize>(c)).collect::<Vec<_>>(),
            [
                s.functions.len(),
                s.operators.values().map(Vec::len).sum(),
                s.casts.len(),
                s.types.len()
            ]
        );
        pg.query("COMMIT").unwrap();
        s
    }
}

fn num<T: std::str::FromStr>(value: &str) -> T
where
    T::Err: std::fmt::Debug,
{
    value.parse().unwrap()
}

impl resolve::Catalog for Snapshot {
    fn argument_names(&self, oid: i64) -> Vec<String> {
        self.argnames.get(&oid).cloned().unwrap_or_default()
    }
    fn pg_type(&self, oid: i64) -> Option<TypeRow> {
        self.types.get(&oid).copied()
    }
    fn pg_type_oid(&self, name: &str) -> Option<i64> {
        self.visible.get(name).copied()
    }
    fn pg_cast(&self, source: i64, target: i64) -> Option<resolve::CastRow> {
        self.casts.get(&(source, target)).copied()
    }
    fn pg_proc(&self, name: &str) -> Vec<ProcRow<'_>> {
        self.procs
            .get(name)
            .into_iter()
            .flatten()
            .map(|p| ProcRow {
                oid: p.oid,
                namespace: p.ns,
                kind: p.kind,
                arg_types: &p.args,
                result: p.result,
                variadic: p.variadic,
                default_count: p.defaults,
            })
            .collect()
    }
    fn format_type_name(&self, oid: i64) -> String {
        self.display[&oid].clone()
    }
    fn range(&self, oid: i64) -> Option<(i64, i64, i64)> {
        self.ranges.get(&oid).copied()
    }
    fn inherits(&self, child: i64, parent: i64) -> bool {
        self.parents.contains(&(child, parent))
    }
}

impl Catalog for Snapshot {
    fn type_oid(&self, name: &str) -> Option<u32> {
        self.visible.get(name).map(|&n| n as u32)
    }
    fn qualified_type(&self, ns: i64, name: &str) -> Option<u32> {
        self.names.get(&(ns, name.to_string())).copied()
    }
    fn namespace(&self, name: &str) -> Option<i64> {
        self.namespaces.get(name).copied()
    }
    fn database(&self) -> Option<&str> {
        Some(&self.db)
    }
    fn search_path(&self) -> &[i64] {
        &self.path
    }
    fn operators(&self, name: &str) -> Vec<OperatorCandidate> {
        self.operators.get(name).cloned().unwrap_or_default()
    }
    fn collation(&self, ns: Option<i64>, name: &str) -> Option<u32> {
        self.collations.get(&(ns, name.to_owned())).copied()
    }
    fn default_opclass_types(&self, method: &str) -> Vec<i64> {
        self.opclasses[method].clone()
    }
    fn range_offsets(&self, input: i64) -> Vec<i64> {
        self.offsets.get(&input).cloned().unwrap_or_default()
    }
    fn negator(&self, operator: u32) -> u32 {
        self.negators[&operator]
    }
    fn default_ordering(&self, operator: u32) -> bool {
        self.default_orderings.contains(&operator)
    }
    fn strategies(&self, operator: u32) -> u8 {
        self.strategies.get(&operator).copied().unwrap_or_default()
    }
    fn returns_set(&self, oid: u32) -> bool {
        self.sets.contains(&oid)
    }
    fn output_parameters(&self, oid: u32) -> Vec<(String, u32)> {
        self.outputs.get(&oid).cloned().unwrap_or_default()
    }
    fn aggregate(&self, oid: u32) -> Option<(char, usize)> {
        self.aggregates.get(&oid).copied()
    }
    fn function(&self, oid: u32) -> Option<FunctionRow> {
        self.functions.get(&oid).copied()
    }
    fn comparison(&self, _: u32) -> Option<turso_ast::Operator> {
        None
    }
}

impl crate::generator::Source for Snapshot {
    fn oid(&self, name: &str) -> i64 {
        self.visible[name]
    }
    fn array(&self, element: i64) -> i64 {
        self.types[&element].array_type
    }
    fn collatable(&self, oid: i64) -> bool {
        self.types[&oid].collation != 0
    }
    fn aggregate(&self, oid: u32) -> Option<(char, usize)> {
        Catalog::aggregate(self, oid)
    }
    fn overloads(&self) -> Vec<crate::generator::Overload> {
        use crate::generator::Overload;
        let mut rows = vec![];
        let ns = self.namespaces["pg_catalog"];
        for (name, procs) in &self.procs {
            for p in procs.iter().filter(|p| p.ns == ns && p.kind != 'p') {
                rows.push(Overload {
                    oid: p.oid as u32,
                    name: name.clone(),
                    args: p.args.clone(),
                    result: p.result,
                    operator: false,
                    variadic: p.variadic != 0,
                    kind: p.kind,
                });
            }
        }
        for (name, ops) in &self.operators {
            for op in ops.iter().filter(|o| o.namespace == ns) {
                rows.push(Overload {
                    oid: op.row.oid,
                    name: name.clone(),
                    args: op
                        .left
                        .into_iter()
                        .chain([op.right])
                        .map(i64::from)
                        .collect(),
                    result: i64::from(op.row.result),
                    operator: true,
                    variadic: false,
                    kind: 'f',
                });
            }
        }
        rows.sort_by_key(|o| (o.operator, o.oid));
        rows
    }
}
