//! Run explicitly with --ignored. A missing reference is a test failure.
mod guided;
#[path = "../../../frontend/tests/type_differential/live_pg.rs"]
mod live_pg;
mod snapshot;
use live_pg::LivePg;
use snapshot::Snapshot;
use std::collections::BTreeMap;
use turso_pg_parser::{parse, translator::PostgreSQLTranslator};
use turso_pg_typing::{resolve::Catalog as _, Analysis, Catalog, Inputs, Kind, TypedExpr};

type Edge = (&'static str, &'static str);

#[derive(Default)]
struct Coverage {
    nodes: BTreeMap<&'static str, usize>,
    edges: BTreeMap<Edge, usize>,
}

#[derive(Debug, PartialEq, Eq)]
enum Observation {
    Types(Vec<u32>, Vec<u32>),
    Error(String),
    Refused(String),
    Invalid(String),
}

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Match,
    Rejected,
    WrongState,
    Refused,
    Mismatch,
}

fn compare(expected: &Observation, actual: &Observation) -> Verdict {
    use Observation::*;
    match (expected, actual) {
        (Types(..), Types(..)) if expected == actual => Verdict::Match,
        (Error(e), Error(a)) if e == a => Verdict::Rejected,
        (Error(_), Error(_)) => Verdict::WrongState,
        (_, Refused(_)) => Verdict::Refused,
        _ => Verdict::Mismatch,
    }
}

/// The oids of the row type of the fuzzers' table `ty` and of its array type.
fn row_types_of_table(pg: &LivePg) -> (i64, i64) {
    let rows = pg
        .query(
            "SELECT t.oid, t.typarray FROM pg_class c JOIN pg_type t ON t.oid = c.reltype \
             WHERE c.oid = 'ty'::regclass",
        )
        .expect("the table has a row type");
    let oid = |index: usize| {
        rows[0][index]
            .clone()
            .unwrap_or_default()
            .parse()
            .expect("an oid")
    };
    (oid(0), oid(1))
}

fn reference(pg: &LivePg, sql: &str) -> Observation {
    match pg.describe(sql) {
        Ok((out, parameters)) => Observation::Types(out, parameters),
        Err(error) => Observation::Error(error.sqlstate),
    }
}

fn connection(pg: Option<LivePg>) -> LivePg {
    pg.expect("PG_DSN must name a running PostgreSQL 18 database")
}

#[test]
#[should_panic(expected = "PG_DSN must name")]
fn reference_is_required() {
    connection(None);
}

#[test]
fn strict_comparison() {
    use Observation::*;
    let yes = Types(vec![23], vec![]);
    let no = Error("42883".into());
    assert_eq!(
        compare(&yes, &Invalid("bypassed".into())),
        Verdict::Mismatch
    );
    assert_eq!(compare(&yes, &Refused("missing".into())), Verdict::Refused);
    assert_eq!(compare(&yes, &Types(vec![], vec![])), Verdict::Mismatch);
    assert_eq!(compare(&no, &yes), Verdict::Mismatch);
    assert_eq!(compare(&no, &Error("42704".into())), Verdict::WrongState);
    assert_eq!(compare(&no, &Error("0A000".into())), Verdict::WrongState);
    assert_eq!(compare(&yes, &Error("0A000".into())), Verdict::Mismatch);
    assert_eq!(compare(&Error("0A000".into()), &no), Verdict::WrongState);
}

fn run<'a>(label: &str, ddl: &str, mut cases: impl Iterator<Item = &'a str>) -> usize {
    run_with(label, ddl, |_| cases.next().map(str::to_owned))
}

fn run_with(label: &str, ddl: &str, mut next: impl FnMut(&Coverage) -> Option<String>) -> usize {
    let pg = connection(LivePg::connect_from_env());
    pg.query("SET statement_timeout='2s'").unwrap();
    pg.query(ddl).unwrap();
    let s = Snapshot::read(&pg);
    let (row, array) = row_types_of_table(&pg);
    assert_eq!(s.pg_type_oid("ty"), Some(row));
    assert_eq!(s.pg_type(row).unwrap().array_type, array);
    assert_eq!(
        s.operators("+")
            .iter()
            .find(|o| o.namespace == 11 && o.left == Some(23) && o.right == 23)
            .unwrap()
            .row
            .oid,
        551
    );
    assert_eq!(s.pg_proc("pg_typeof")[0].arg_types, [2276]);
    println!("{label} fixture={ddl} path={:?}", s.search_path());
    let (
        mut generated,
        mut grammar,
        mut translator,
        mut typed,
        mut matched,
        mut rejected,
        mut states,
        mut refused,
        mut mismatched,
    ) = (0, 0, 0, 0, 0, 0, 0, 0, 0);
    let trace = std::env::var_os("TRACE_CASES").is_some();
    let mut coverage = Coverage::default();
    let mut accepted_exclusions = 0;
    let mut xml_accepted = 0;
    let mut xml_rejected = 0;
    while let Some(statement) = next(&coverage) {
        let sql = statement.as_str();
        let index = generated;
        generated += 1;
        let expected = reference(&pg, sql);
        let parsed = match parse(sql) {
            Ok(parsed) => parsed,
            Err(e) => {
                grammar += 1;
                accepted_exclusions += usize::from(matches!(expected, Observation::Types(..)));
                println!("{label} #{index} grammar {sql} expected={expected:?} {e}");
                continue;
            }
        };
        let stmt = match PostgreSQLTranslator::new().translate(&parsed) {
            Ok(stmt) => stmt,
            Err(turso_pg_parser::ParseError::Sqlstate {
                sqlstate: "0A000",
                ref message,
                ..
            }) if matches!(
                message.as_str(),
                "XML is not supported" | "unsupported PostgreSQL type: xml"
            ) =>
            {
                if matches!(expected, Observation::Types(..)) {
                    xml_accepted += 1;
                } else {
                    xml_rejected += 1;
                }
                println!("{label} #{index} XML 0A000 expected={expected:?} {sql}");
                continue;
            }
            Err(e) => {
                translator += 1;
                accepted_exclusions += usize::from(matches!(expected, Observation::Types(..)));
                println!("{label} #{index} translator {sql} expected={expected:?} {e}");
                continue;
            }
        };
        let (actual, step) = match analyze(&pg, &s, &stmt) {
            Ok(tree) => (
                observe_validated(&tree, &mut coverage),
                "result columns and parameters".to_owned(),
            ),
            Err(turso_pg_typing::Error::Rejected(e)) => (
                Observation::Error(e.sqlstate().into()),
                e.message().to_owned(),
            ),
            Err(e) => (
                Observation::Refused(format!("{e:?}")),
                "analysis".to_owned(),
            ),
        };
        typed += usize::from(matches!(actual, Observation::Types(..)));
        let verdict = compare(&expected, &actual);
        match verdict {
            Verdict::Match => matched += 1,
            Verdict::Rejected => rejected += 1,
            Verdict::WrongState => states += 1,
            Verdict::Refused => refused += 1,
            Verdict::Mismatch => mismatched += 1,
        }
        if !matches!(verdict, Verdict::Match | Verdict::Rejected) || trace {
            println!("{label} #{index} {verdict:?} expected={expected:?} actual={actual:?} step={step:?} {sql}");
        }
    }
    let parsed = generated - grammar - translator - xml_accepted - xml_rejected;
    println!("nodes {label} {:?}", coverage.nodes);
    println!(
        "edges {label} distinct={} {:?}",
        coverage.edges.len(),
        coverage.edges
    );
    println!("summary {label} generated={generated} parsed={parsed} typed={typed} matched={matched} rejected={rejected} states={states} refused={refused} mismatched={mismatched} grammar={grammar} translator={translator} xml_accepted={xml_accepted} xml_rejected={xml_rejected} accepted_exclusions={accepted_exclusions}");
    assert_eq!(parsed, matched + rejected + states + refused + mismatched);
    assert!(parsed > 0);
    // Count all pre-AST exclusions. Never let a new translation refusal
    // turn a previously covered input into a passing result.
    states + refused + mismatched + translator + accepted_exclusions
}

fn analyze(
    pg: &LivePg,
    catalog: &Snapshot,
    stmt: &turso_ast::Stmt,
) -> Result<Analysis, turso_pg_typing::Error> {
    turso_pg::analyze(
        catalog.connection().inner(),
        stmt,
        catalog,
        Inputs {
            read_literal: Some(&|oid, text: &str| catalog.read_literal(pg, oid, text)),
            relations: &catalog.relations,
            ..Default::default()
        },
    )
}

fn observe_validated(tree: &Analysis, coverage: &mut Coverage) -> Observation {
    for (context, items) in [
        ("target", &tree.query.targets),
        ("clause", &tree.query.clauses),
        ("group", &tree.query.group_keys),
    ] {
        for e in items {
            visit(context, e, coverage)
        }
    }
    Observation::Types(
        tree.query.targets.iter().map(|e| e.ty.id.0).collect(),
        tree.parameters.clone(),
    )
}

fn visit(parent: &'static str, e: &TypedExpr, counts: &mut Coverage) {
    let key = match e.kind {
        Kind::Constant(_) => "constant",
        Kind::Parameter(_) => "parameter",
        Kind::Column { .. } => "column",
        Kind::BoundColumn(..) => "bound column",
        Kind::Function {
            window: Some(_), ..
        } => "window",
        Kind::Function {
            aggregate: true, ..
        } => "aggregate",
        Kind::Function { .. } => "function",
        Kind::Operator { .. } => "operator",
        Kind::TableSample { .. } => "table sample",
        Kind::Coerce(_) => "coercion",
        Kind::Collate => "collation",
        Kind::Row => "row",
        Kind::Field(_) => "field",
        Kind::Grouping { .. } => "grouping",
        Kind::QueryOutput(_) => "query output",
        Kind::CaseTest => "case test",
        Kind::SqlValue(_) => "SQL value",
        Kind::BooleanTest { .. } => "boolean test",
        Kind::Array => "array",
        Kind::Subscript => "subscript",
        Kind::Subquery { .. } => "subquery",
        Kind::Construct(name) => name,
    };
    *counts.nodes.entry(key).or_default() += 1;
    *counts.edges.entry((parent, key)).or_default() += 1;
    for child in &e.children {
        visit(key, child, counts)
    }
}

#[test]
#[ignore = "requires PG_DSN"]
fn regressions() {
    let sql = [
        "SELECT (NULL::name)[:1]",
        "SELECT (ARRAY[1])['a' COLLATE \"C\"]",
        "SELECT pg_typeof('x' COLLATE \"C\")",
        "SELECT pg_catalog.txid_current_if_assigned()",
        "SELECT no_such_func(1)",
        "SELECT * FROM nosuchschema.t",
        "DELETE FROM nosuchschema.t",
        "SELECT nextval('nosuchschema.q')",
        "SELECT 'nosuchschema.ty'::regtype",
        "SELECT zeroblob(1000000001)",
        "SELECT 1::no_such_type",
        "SELECT no_such_func(1::no_such_type)",
        "SELECT CASE WHEN true THEN 1 ELSE 1.5 END",
        "SELECT NULLIF(1, 1.5), COALESCE(NULL, NULL), 'x', NULL",
        "SELECT -2147483648, 2147483648, 9223372036854775808, -9223372036854775808",
        "SELECT array_append(ARRAY[1], 2::bigint), array_cat(ARRAY[1], ARRAY[1.2])",
        "SELECT array_length(NULL, 1)",
        "SELECT (SELECT t.x + 1) FROM ty t",
        "SELECT a.x FROM ty a, ty b WHERE a.x=b.x",
        "SELECT x FROM ty a, ty b",
        "SELECT $1 + 1, $1::float8",
        "SELECT $2::int",
        "SELECT $1 IS NULL",
        "SELECT 'a' UNION SELECT 'b'",
        "SELECT 1 UNION SELECT 1.5",
        "VALUES (NULL), (2)",
        "WITH t(v) AS (SELECT 1.2) SELECT (SELECT v) FROM t",
        "SELECT (1,2) = (SELECT 1,2)",
        "SELECT 1 = ANY(ARRAY[1.0,2.0]), 2 < ALL (SELECT 3)",
        "SELECT sum(x) FILTER (WHERE x > 0) OVER () FROM ty",
        "SELECT count(*) FROM ty WHERE x",
        "SELECT pg_typeof($1)",
        "SELECT 1::varchar(3), 'a'::text COLLATE \"C\"",
    ];
    assert_eq!(
        run("regression", "CREATE TEMP TABLE ty(x int)", sql.into_iter()),
        0
    );
}

#[allow(dead_code)]
#[path = "../../../frontend/tests/type_differential/generator.rs"]
mod generator;

#[test]
#[ignore = "requires PG_DSN"]
fn generated() {
    if let Ok(path) = std::env::var("REPLAY_CASES") {
        let stored = std::fs::read_to_string(&path).unwrap();
        let mut lines = stored.lines();
        assert_eq!(run(&path, lines.next().unwrap(), lines), 0);
        return;
    }
    let seed = std::env::var("SEED")
        .unwrap_or_else(|_| "42".into())
        .parse::<u64>()
        .unwrap();
    let count = std::env::var("GEN_CASES")
        .unwrap_or_else(|_| "512".into())
        .parse::<usize>()
        .unwrap();
    let wrong = std::env::var("WRONG_ARGS").unwrap_or_else(|_| "1".into()) != "0";
    let mut guide = match std::env::var("GUIDED").as_deref() {
        Ok("1") => Some(guided::Guide::default()),
        Ok("0") | Err(_) => None,
        _ => panic!("GUIDED must be 0 or 1"),
    };
    run_generated(
        seed,
        count,
        wrong,
        guide.as_mut(),
        std::env::var_os("SAVE_CASES"),
    );
}

fn run_generated(
    seed: u64,
    count: usize,
    wrong: bool,
    mut guide: Option<&mut guided::Guide>,
    save: Option<std::ffi::OsString>,
) {
    let pg = connection(LivePg::connect_from_env());
    let source = Snapshot::read(&pg);
    let mut generator = generator::Generator::new(seed, wrong, &source);
    let ddl = generator.create_table_sql(true);
    let label = format!(
        "seed={seed} wrong={} guided={}",
        u8::from(wrong),
        u8::from(guide.is_some())
    );
    let mut save = save.map(|path| std::fs::File::create(path).unwrap());
    use std::io::Write;
    if let Some(file) = &mut save {
        writeln!(file, "{ddl}").unwrap();
    }
    let mut seen = std::collections::HashSet::new();
    let mut remaining = count;
    let failures = run_with(&label, &ddl, |coverage| {
        if remaining == 0 {
            if let Some(g) = &mut guide {
                g.report(coverage);
            }
            return None;
        }
        remaining -= 1;
        generator.wrong_args = wrong && generator.r.one_in(3);
        let sql = if let Some(g) = &mut guide {
            g.generate(&source, &mut generator, coverage)
        } else {
            let case = generator.begin_case(true);
            let expr = generator.expression();
            format!("SELECT {expr} AS c{} LIMIT 1", case.from)
        };
        if let Some(file) = &mut save {
            writeln!(file, "{sql}").unwrap();
        }
        seen.insert(sql.clone());
        Some(sql)
    });
    println!("distinct {label} count={}", seen.len());
    assert_eq!(failures, 0);
}

#[path = "../../../frontend/tests/type_differential/expressions.rs"]
mod expressions;

#[test]
#[ignore = "requires PG_DSN"]
fn executable_expressions() {
    let pg = connection(LivePg::connect_from_env());
    pg.query(&format!("CREATE TEMP {}", expressions::TABLE))
        .unwrap();
    pg.query(expressions::ROW).unwrap();
    let catalog = Snapshot::read(&pg);
    let seed = std::env::var("SEED")
        .unwrap_or_else(|_| "42".into())
        .parse()
        .unwrap();
    let cases = std::env::var("GEN_CASES")
        .unwrap_or_else(|_| "512".into())
        .parse()
        .unwrap();
    let mut rng = generator::Lcg(seed);
    let mut failed = 0;
    for index in 0..cases {
        let case = expressions::generate(&mut rng, index);
        let (out, arg) = case.reference(&pg);
        for (sql, expected, child) in [(case.sql(), out, None), (case.probe(), 2206, Some(arg))] {
            let stmt = PostgreSQLTranslator::new()
                .translate(&parse(&sql).unwrap())
                .unwrap();
            let analysis = analyze(&pg, &catalog, &stmt);
            let actual = analysis.map(|a| {
                let expr = &a.query.targets[0];
                (expr.ty.id.0, child.map(|_| expr.children[0].ty.id.0))
            });
            if actual != Ok((expected, child)) {
                failed += 1;
                println!("seed={seed} #{index} expected={expected} child={child:?} actual={actual:?} | {sql}");
            }
        }
    }
    println!("live catalog seed={seed} cases={cases} failed={failed}");
    assert_eq!(failed, 0);
}

#[test]
#[ignore = "requires PG_DSN"]
fn inferred_parameters() {
    let (seed, sql) = expressions::parameterized();
    assert_eq!(
        run(
            &format!("parameters seed={seed}"),
            &format!("CREATE TEMP {}", expressions::TABLE),
            sql.iter().map(String::as_str)
        ),
        0
    );
}
