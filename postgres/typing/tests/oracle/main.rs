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

fn observe(tree: &Analysis, s: &Snapshot, coverage: &mut Coverage) -> Observation {
    if let Err(e) = tree.validate(s) {
        return Observation::Invalid(e);
    }
    observe_validated(tree, coverage)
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

#[test]
fn xml_requires_feature_support() {
    let ordinary = parse("SELECT '<x/>'::text AS xml").unwrap();
    PostgreSQLTranslator::new().prepare(&ordinary).unwrap();
    PostgreSQLTranslator::new().translate(&ordinary).unwrap();
    for sql in include_str!("xml_refusals.cases").lines() {
        let raw = parse(sql).unwrap_or_else(|err| panic!("{sql}: {err}"));
        for result in [
            PostgreSQLTranslator::new().prepare(&raw).map(|_| ()),
            PostgreSQLTranslator::new().translate(&raw).map(|_| ()),
        ] {
            assert!(
                matches!(
                    result,
                    Err(turso_pg_parser::ParseError::Sqlstate {
                        sqlstate: "0A000",
                        ..
                    })
                ),
                "{sql}: {result:?}"
            );
        }
    }
}

#[test]
#[ignore = "requires PG_DSN"]
fn result_modifiers_and_collations() {
    let pg = connection(LivePg::connect_from_env());
    pg.query(r#"CREATE TEMP TABLE ty(v varchar(5) COLLATE "C", n numeric(9,2))"#)
        .unwrap();
    let snapshot = Snapshot::read(&pg);
    // PREPARE exposes only the OIDs. A view also records the length,
    // precision and collation without executing the expression.
    for (i, sql) in [
        "SELECT v, v::varchar, v::varchar(5), n, n::numeric FROM ty",
        "SELECT coalesce(v,v), greatest(n,n), nullif(v,v) FROM ty",
        "SELECT ARRAY[v], (ARRAY[v]::varchar[])[1], ARRAY(SELECT n FROM ty) AS nums FROM ty",
        "SELECT (SELECT v) AS s, (ROW(v,n)).f2 FROM ty",
        "SELECT min(v), array_agg(v), percentile_disc(0.5) WITHIN GROUP (ORDER BY v) FROM ty",
        "SELECT lag(v) OVER (), first_value(n) OVER () FROM ty",
        "SELECT v FROM ty UNION ALL SELECT v FROM ty",
        r#"SELECT v COLLATE "POSIX" FROM ty"#,
    ]
    .iter()
    .enumerate()
    {
        let stmt = PostgreSQLTranslator::new()
            .translate(&parse(sql).unwrap())
            .unwrap();
        let tree = analyze(&pg, &snapshot, &stmt).unwrap();
        let targets = &tree.query.targets;
        let names = (1..=targets.len())
            .map(|n| format!("c{n}"))
            .collect::<Vec<_>>()
            .join(",");
        let rows = pg
            .query(&format!(
                "CREATE TEMP VIEW metadata{i} ({names}) AS {sql};
                 SELECT atttypid, atttypmod, attcollation FROM pg_attribute
                 WHERE attrelid='pg_temp.metadata{i}'::regclass AND attnum > 0 ORDER BY attnum"
            ))
            .unwrap();
        assert_eq!(targets.len(), rows.len(), "{sql}");
        for (target, row) in targets.iter().zip(rows) {
            assert_eq!(
                [
                    Some(target.ty.id.0.to_string()),
                    Some(target.ty.modifier.0.to_string()),
                    Some(target.collation.to_string()),
                ],
                row.as_slice(),
                "{sql}"
            );
        }
    }
}

#[test]
#[ignore = "requires PG_DSN"]
fn analysis_only() {
    let mut lines = include_str!("analysis_only.cases").lines();
    let ddl = lines.next().unwrap();
    assert_eq!(run("analysis", ddl, lines), 0);

    let pg = connection(LivePg::connect_from_env());
    pg.query(ddl).unwrap();
    let s = Snapshot::read(&pg);
    let check = |sql: &str, inspect: fn(&Analysis)| {
        let stmt = PostgreSQLTranslator::new()
            .translate(&parse(sql).unwrap())
            .unwrap();
        let tree = analyze(&pg, &s, &stmt).unwrap();
        assert_eq!(
            observe(&tree, &s, &mut Coverage::default()),
            reference(&pg, sql)
        );
        inspect(&tree);
    };
    check(
        "WITH RECURSIVE x(n,k) AS (SELECT 1, 'ab'::character(2) UNION ALL SELECT n+1, 'xy'::character(2) FROM x WHERE n<3) SELECT k FROM x",
        |tree| assert_eq!(tree.query.targets[0].ty.modifier.0, 6),
    );
    check(
        "SELECT y, y::varchar, coalesce(y,y), y::varchar(5), (ARRAY[y]::varchar[])[1] FROM ty",
        |tree| {
            let columns = &tree.query.targets;
            assert_eq!(columns[0].ty.modifier.0, 9);
            assert_eq!(columns[1].ty.modifier.0, -1);
            assert_eq!(columns[1].collation, columns[0].collation);
            assert_eq!(columns[2].ty, columns[0].ty);
            assert_eq!(columns[3].ty, columns[0].ty);
            assert_eq!(columns[4].ty, columns[1].ty);
        },
    );
    check(
        "SELECT rank(1,'a') WITHIN GROUP (ORDER BY 2::bigint,y) FROM ty",
        |tree| {
            let rank = &tree.query.targets[0];
            assert_eq!(rank.argument_types, [20, 1043, 20, 1043]);
        },
    );
    check(
        r#"SELECT rank('a' COLLATE "POSIX") WITHIN GROUP (ORDER BY y),
                  mode() WITHIN GROUP (ORDER BY y) FROM ty"#,
        |tree| {
            let rank = &tree.query.targets[0];
            let mode = &tree.query.targets[1];
            assert_eq!(rank.input_collation, 0);
            assert_ne!(rank.children[0].collation, 0);
            assert_eq!(rank.children[0].collation, rank.children[1].collation);
            assert_ne!(rank.children[1].collation, mode.input_collation);
            assert_eq!(mode.input_collation, mode.children[0].collation);
        },
    );
    check("SELECT (ROW(x,y)).* FROM ty", |tree| {
        assert_eq!(tree.query.names, ["f1", "f2"]);
        let field = &tree.query.targets[1];
        assert_eq!(field.kind, Kind::Field(1));
        let source = &field.children[0].children[1];
        assert_eq!((field.ty, field.collation), (source.ty, source.collation));
    });
    check(
        "SELECT count('a'), count(DISTINCT 'a'), count('a' ORDER BY 'a')",
        |tree| {
            // parse_agg.c collects aggargtypes after it resolves the sort keys.
            let calls = &tree.query.targets;
            assert_eq!(calls[0].argument_types, [705]);
            assert_eq!(calls[1].argument_types, [25]);
            assert_eq!(calls[2].argument_types, [25]);
        },
    );
    check(
        r#"SELECT min(y ORDER BY y COLLATE "POSIX"), min(y) FROM ty"#,
        |tree| {
            let [ordered, plain] = tree.query.targets.as_slice() else {
                panic!("expected two aggregates")
            };
            assert_eq!(ordered.collation, plain.collation);
            assert_eq!(ordered.input_collation, plain.input_collation);
        },
    );
    check(
        "SELECT grouping(x) FROM ty GROUP BY GROUPING SETS ((x,y),(x),())",
        |tree| {
            let keys = &tree.query.group_keys;
            assert_eq!(keys.len(), 2);
            assert_eq!(tree.query.targets[0].children, keys[..1]);
        },
    );
    check(
        "SELECT JSON_OBJECT('x' VALUE $1, 'j' VALUE j) FROM ty",
        |tree| {
            let json = &tree.query.targets[0];
            assert_eq!(json.argument_types, [705, 25, 705, 3802]);
            assert_eq!(json.ty.id.0, 3802);
        },
    );
    check(
        "SELECT x FROM ty TABLESAMPLE SYSTEM($1) REPEATABLE ($2)",
        |tree| {
            let sample = &tree.query.clauses[0];
            assert!(matches!(sample.kind, Kind::TableSample { .. }));
            assert_eq!(sample.argument_types, [700, 701]);
            assert_eq!(sample.children[1].kind, Kind::Parameter(2));
        },
    );
}

#[test]
#[ignore = "requires PG_DSN"]
fn expanded_regressions() {
    let mut lines = include_str!("expanded.cases").lines();
    assert_eq!(run("expanded", lines.next().unwrap(), lines), 0);
}

#[test]
#[ignore = "requires PG_DSN"]
fn symmetric_between_checks_both_orders() {
    let pg = connection(LivePg::connect_from_env());
    let s = Snapshot::read(&pg);
    for (sql, join) in [
        ("SELECT 1 BETWEEN SYMMETRIC 2::int8 AND 0::int4", "or"),
        ("SELECT 1 NOT BETWEEN SYMMETRIC 2::int8 AND 0::int4", "and"),
    ] {
        let parsed = PostgreSQLTranslator::new()
            .translate(&parse(sql).unwrap())
            .unwrap();
        let tree = analyze(&pg, &s, &parsed).unwrap();
        let predicate = &tree.query.targets[0];
        assert_eq!(predicate.kind, Kind::Construct(join), "{sql}");
        assert_eq!(predicate.children.len(), 2);
        for (pair, bounds) in predicate.children.iter().zip([[20, 23], [23, 20]]) {
            assert_eq!(pair.children.len(), 2);
            for (comparison, bound) in pair.children.iter().zip(bounds) {
                assert!(matches!(comparison.kind, Kind::Operator { .. }));
                assert_eq!(comparison.argument_types[1], bound);
            }
        }
    }
}

#[test]
#[ignore = "requires PG_DSN"]
fn grouped_primary_key() {
    let cases = [
        "SELECT i, t FROM ty GROUP BY i, j",
        "SELECT a.t FROM ty a GROUP BY a.i, a.j",
        "SELECT (SELECT a.t) FROM ty a GROUP BY a.i, a.j",
        "SELECT i, t FROM ty GROUP BY i",
        "SELECT i, t FROM ty GROUP BY GROUPING SETS ((i,j),(i))",
        "SELECT i, t FROM ty GROUP BY GROUPING SETS ((i,j),(i,j,t))",
        "SELECT a.t FROM ty a, ty b GROUP BY a.i, b.j",
        "SELECT t FROM (SELECT * FROM ty) a GROUP BY i, j",
    ];
    assert_eq!(
        run(
            "grouped keys",
            "CREATE TEMP TABLE ty (i int, j int, t text, PRIMARY KEY(i,j))",
            cases.into_iter(),
        ),
        0
    );
}

#[test]
#[ignore = "requires PG_DSN"]
fn assignments() {
    let cases = [
        "INSERT INTO ty VALUES ($1, $2) RETURNING i, t",
        "INSERT INTO ty(i,i) VALUES (1,1) RETURNING i",
        "INSERT INTO ty VALUES (1,'a') RETURNING max(i)",
        "UPDATE ty SET i=1 RETURNING row_number() OVER ()",
        "UPDATE ty SET i=1 RETURNING generate_series(1,2)",
        "UPDATE ty SET i=sum(i)",
        "UPDATE ty SET i=row_number() OVER ()",
        "UPDATE ty SET i=generate_series(1,2)",
        "UPDATE ty SET i=1,i=2",
        "UPDATE ty SET i=1,i=nosuch",
        "DELETE FROM ty RETURNING count(*)",
        "UPDATE ty SET i=DEFAULT RETURNING i",
        "INSERT INTO ty (i) VALUES (DEFAULT) RETURNING *",
        "UPDATE ty SET t=42 WHERE i=1 RETURNING t",
        "UPDATE ty SET i=1 FROM ty b WHERE ty.i=b.i RETURNING *",
        "UPDATE ty SET i=1 FROM ty b WHERE ty.i=b.i RETURNING b.i",
        "INSERT INTO ty (i) VALUES ('nonsense') RETURNING i",
        "INSERT INTO ty (i) SELECT '1' RETURNING i+1",
        "INSERT INTO ty (t) VALUES (1),(NULL) RETURNING t",
        "INSERT INTO ty DEFAULT VALUES RETURNING *",
        "UPDATE ty SET i=$1, t=$1::integer",
        "UPDATE ty SET i=$1::integer, t=$1",
        "UPDATE ty SET i=$1, t=$1 WHERE i=$1",
        "UPDATE ty SET t=$1 WHERE i=$1",
        "UPDATE ty SET i=$1::int RETURNING $1",
        "UPDATE ty SET i=$1::int RETURNING $1::bigint",
        "UPDATE ty SET i=$1 RETURNING $1::bigint",
        "UPDATE ty SET t=$1 RETURNING $1::int",
        "UPDATE ty SET i=$1::bigint RETURNING $1::int",
        "UPDATE ty SET i=1 WHERE i=$1 RETURNING $1::bigint",
        "UPDATE ty SET i=$1 WHERE i=$1 RETURNING $1",
        "UPDATE ty SET i=$1 WHERE i=$1 RETURNING $1::text",
        "UPDATE ty SET i=$1::int WHERE t=$1 RETURNING $1",
        "UPDATE ty SET i=$1 WHERE $2 RETURNING $2",
        "UPDATE ty SET t=$1 + 1 WHERE i=$1 RETURNING $1",
        "UPDATE ty SET i=$1 WHERE $1::bigint = 1 RETURNING $1::integer",
        "UPDATE ty SET i=$1 + 1 WHERE $1::bigint = 1 RETURNING $1",
        "UPDATE ty SET i=1 FROM ty a WHERE ty.i=$1 RETURNING a.i,$1",
        "UPDATE ty SET i=1 WHERE i=$1 RETURNING (SELECT $1)",
        "UPDATE ty SET i=1 WHERE i=$1 RETURNING pg_typeof($1)",
        "UPDATE ty SET i=$1 WHERE $1::text='1' RETURNING $1",
        "UPDATE ty SET i='bad' WHERE i=true RETURNING ty.i",
        "UPDATE ty SET i=1/false WHERE i=1 RETURNING nonexistent",
        "UPDATE ty SET i=1 WHERE i=true RETURNING nonexistent",
        "UPDATE ty SET t=$1 WHERE i=$2 RETURNING t,$2",
        "UPDATE ty SET i=1 WHERE i=$1 RETURNING $1",
        "UPDATE ty SET i=1 WHERE $1 RETURNING $1",
        "UPDATE ty SET i=1 WHERE i=$1 RETURNING $1::text",
        "UPDATE ty SET i=$1 RETURNING $1",
        "DELETE FROM ty WHERE i=$1 RETURNING $1",
        "INSERT INTO ty(i) VALUES ($1) RETURNING $1",
        "UPDATE ty SET i=$1, t=i WHERE i=$2 RETURNING i, $1",
        "UPDATE ty SET i=$1, t=$1",
        "UPDATE ty SET i=$1, t=$1::text",
        "UPDATE ty SET t=$1, i=$1",
        "UPDATE ty SET t=$1, i=$1::int",
        "UPDATE ty SET i=$1, t=$1::varchar",
        "UPDATE ty SET i=$1, t=$1::text RETURNING $1::int",
        "INSERT INTO ty(i,t) SELECT $1,$1",
        "INSERT INTO ty(i,t) SELECT $1,$1::text",
        "INSERT INTO ty(i,t) VALUES ($1,$1),($1,$1)",
        "UPDATE ty SET i=$1,t=$1 WHERE i=$1",
        "UPDATE ty SET i=$1,t=$1 WHERE t=$1",
        "INSERT INTO ty(i,t) VALUES ($1,$1)",
        "INSERT INTO ty(i,t) VALUES ($1,$1::text)",
        "INSERT INTO ty(i,t) VALUES ($1,'ok'),(2,$1)",
        "INSERT INTO ty(i,t) VALUES ($1,$1) RETURNING $1",
        "INSERT INTO ty(i,t) VALUES ($1::int,$1) RETURNING $1",
        "INSERT INTO ty(i,t) VALUES ($1,($1 + 1)) RETURNING $1",
        "INSERT INTO ty(i,t) VALUES ($1,upper($1)) RETURNING $1",
        "INSERT INTO ty(i,t) VALUES ($1,$1::int) RETURNING $1",
        "INSERT INTO ty(i,t) VALUES ($1,'ok'),(2,upper($1))",
        "INSERT INTO ty(i,t) VALUES ($1,'ok'),(2,$1::text)",
        "INSERT INTO ty(i,t) VALUES ($1,'ok'),(2,$1::int)",
        "INSERT INTO ty(i,t) VALUES ($1,DEFAULT),(DEFAULT,$1)",
        "INSERT INTO ty(i,t) VALUES($1, (SELECT $1::text))",
        "INSERT INTO ty(i,t) VALUES(DEFAULT,$1) RETURNING $1",
        "INSERT INTO ty(i,t) VALUES ($1,'ok'),(2,$1) RETURNING $1",
        "INSERT INTO ty(i,t) VALUES ($1,'ok'),(2,'go') RETURNING $1",
        "INSERT INTO ty(i,t) SELECT $1,'ok' RETURNING $1",
        "INSERT INTO ty(i,t) SELECT 1,'ok' RETURNING $1",
        "INSERT INTO ty(i,t) SELECT $1,$1::int RETURNING $1",
        "INSERT INTO ty(i,t) SELECT 'bad','ok' RETURNING bad",
        "INSERT INTO ty(i,t) SELECT $1,'a' UNION ALL SELECT 1,'b' RETURNING $1",
        "INSERT INTO ty(i) SELECT 'abc' UNION ALL SELECT 1",
        "INSERT INTO ty(i) SELECT 'bad' UNION ALL SELECT '1'",
        "INSERT INTO ty(i) SELECT 'ok'::text UNION ALL SELECT 'ok'",
        "INSERT INTO ty(i) SELECT '1' INTERSECT SELECT '2'",
        "INSERT INTO ty(i) SELECT $1 UNION SELECT 1 RETURNING i,$1",
        "INSERT INTO ty(i) SELECT 'a' EXCEPT SELECT 'b'",
        "INSERT INTO ty(i) SELECT 1 UNION SELECT true",
        "INSERT INTO ty(i) SELECT 1,2 UNION ALL SELECT 3,4",
        "INSERT INTO ty(t) SELECT 1 UNION ALL SELECT 2",
        "INSERT INTO ty(i) VALUES (1) UNION ALL SELECT '2'",
        "INSERT INTO ty(i) VALUES (1),(2) UNION ALL SELECT 3",
        "INSERT INTO ty(i) SELECT 1 UNION ALL VALUES (2),(3)",
        "INSERT INTO ty(i) VALUES (1),(2) UNION ALL VALUES (3),(4)",
        "INSERT INTO ty(i) VALUES ('bad') UNION ALL SELECT 1",
        "INSERT INTO ty(i) VALUES ('1') UNION ALL SELECT '1'",
        "INSERT INTO ty(i) SELECT '1' UNION ALL VALUES ('2')",
        "INSERT INTO ty(i) SELECT 1 UNION ALL VALUES ('bad')",
        "INSERT INTO ty(t) SELECT 1 UNION ALL VALUES ('2')",
        "UPDATE ty SET i=now() RETURNING i",
        "UPDATE ty SET z=1",
        "DELETE FROM ty WHERE i=$1 RETURNING *",
        "DELETE FROM ty WHERE i RETURNING 'ok'",
        "SELECT a.z FROM ty AS a(z)",
        "SELECT a.* FROM ty AS a(z,z)",
        "SELECT a.z FROM ty AS a(z,z)",
        "SELECT a.z FROM ty AS a(z,s,q)",
        "SELECT a.z FROM ty AS a(z) TABLESAMPLE SYSTEM (10)",
        "SELECT d::ty FROM (SELECT 1 AS x, 'a'::text AS x) AS d",
        "SELECT i FROM ty JOIN ty b USING(i)",
        "SELECT * FROM ty a JOIN ty b USING(i)",
        "SELECT lefty.i FROM ty lefty JOIN ty righty ON lefty.i=righty.i",
        "SELECT (SELECT x.i FROM ty x WHERE x.i=ty.i) FROM ty",
        "WITH x AS (SELECT 2 AS i) UPDATE ty SET i=x.i FROM x RETURNING ty.i",
    ];
    assert_eq!(
        run(
            "assignment",
            "CREATE TEMP TABLE ty (i int, t text)",
            cases.into_iter()
        ),
        0
    );
}

#[test]
#[ignore = "requires PG_DSN"]
fn typed_children_without_execution() {
    let pg = connection(LivePg::connect_from_env());
    pg.query(
        r#"CREATE TEMP TABLE ty (v varchar(5) COLLATE "C", i int);
        CREATE FUNCTION pg_temp.f(x integer, y integer DEFAULT 0) RETURNS bigint
          LANGUAGE SQL AS 'SELECT 1::bigint / 0';
        CREATE FUNCTION pg_temp.f(x text) RETURNS text
          LANGUAGE SQL AS 'SELECT x';
        CREATE TEMP VIEW observed AS
          SELECT v, coalesce(v,v) AS c, CASE WHEN true THEN v ELSE v END AS k,
                 nullif(v,v) AS n, ARRAY[v,v] AS a FROM ty"#,
    )
    .unwrap();
    let s = Snapshot::read(&pg);
    let sql="SELECT 'a', NULL, pg_typeof('a'), pg_typeof(NULL), pg_temp.f(1),
          pg_temp.f('x'), array_append(ARRAY[i],2::bigint), (i+1)::bigint IS NULL,
          $1+i, v, coalesce(v,v), CASE WHEN true THEN v ELSE v END, nullif(v,v), ARRAY[v,v] FROM ty";
    let stmt = PostgreSQLTranslator::new()
        .translate(&parse(sql).unwrap())
        .unwrap();
    let mut tree = analyze(&pg, &s, &stmt).unwrap();
    let expected = reference(&pg, sql);
    assert_eq!(observe(&tree, &s, &mut Coverage::default()), expected);
    let t = &tree.query.targets;
    assert_eq!((t[0].ty.id.0, t[1].ty.id.0), (25, 25));
    let args = pg
        .query("SELECT pg_typeof('a')::oid, pg_typeof(NULL)::oid")
        .unwrap();
    for (call, oid) in t[2..4].iter().zip(&args[0]) {
        assert_eq!(call.children[0].ty.id.0.to_string(), *oid.as_ref().unwrap());
        assert_eq!(call.argument_types, [705]);
    }
    assert_ne!(t[4].kind, t[5].kind);
    assert!(
        matches!(t[4].kind,Kind::Function{oid,..} if s.pg_proc("f").iter().any(|p|p.oid==i64::from(oid) && p.default_count==1))
    );
    assert_eq!(t[6].argument_types, [1016, 20]);
    assert_eq!(t[6].children[0].children[0].ty.id.0, 1007);
    assert_eq!(tree.parameters, [23]);
    assert!(matches!(
        t[7].children[0].children[0].kind,
        Kind::Operator { oid: 551, .. }
    ));
    let attrs = pg
        .query(
            "SELECT atttypid,atttypmod,attcollation FROM pg_attribute
          WHERE attrelid='observed'::regclass AND attnum>0 ORDER BY attnum",
        )
        .unwrap();
    assert_eq!(attrs.len(), t[9..].len());
    for (node, row) in t[9..].iter().zip(attrs) {
        assert_eq!(
            vec![
                Some(node.ty.id.0.to_string()),
                Some(node.ty.modifier.0.to_string()),
                Some(node.collation.to_string())
            ],
            row,
            "{node:?}"
        );
    }
    // A plausible result OID is still invalid for the selected function.
    let original = tree.query.targets[4].ty;
    tree.query.targets[4].ty.id.0 = 25;
    assert!(tree.validate(&s).is_err());
    tree.query.targets[4].ty = original;
    // Keep the correct boolean parent and replace a child with a valid
    // but incorrect type. A result-only comparison would accept this.
    tree.query.targets[7].children[0].ty.id.0 = 25;
    let corrupted = observe(&tree, &s, &mut Coverage::default());
    assert!(matches!(corrupted, Observation::Invalid(_)));
    assert_eq!(compare(&expected, &corrupted), Verdict::Mismatch);
    let sql = "SELECT $1, $2";
    let stmt = PostgreSQLTranslator::new()
        .translate(&parse(sql).unwrap())
        .unwrap();
    let declared = turso_pg::analyze(
        s.connection().inner(),
        &stmt,
        &s,
        Inputs {
            read_literal: Some(&|oid, text: &str| s.read_literal(&pg, oid, text)),
            parameters: &[20, 16],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        observe(&declared, &s, &mut Coverage::default()),
        Observation::Types(vec![20, 16], vec![20, 16])
    );
}

// PREPARE does not accept utility statements. Inspect the expressions of
// translated utility statements without creating the objects in Turso.
#[test]
#[ignore = "requires PG_DSN"]
fn definition_expressions() {
    let pg = connection(LivePg::connect_from_env());
    pg.query("CREATE TEMP TABLE ty(i int, t text)").unwrap();
    let s = Snapshot::read(&pg);
    for (sql, expected) in [
        (
            "CREATE TABLE t (i integer DEFAULT '1', t text CHECK(length(t)>0), CHECK(i>0))",
            vec![23, 16, 16],
        ),
        (
            "ALTER TABLE ty ADD COLUMN v varchar(12) DEFAULT 'v'",
            vec![1043],
        ),
        ("ALTER TABLE ty ADD CHECK (i>0)", vec![16]),
        (
            "CREATE TABLE t (i integer, g bigint GENERATED ALWAYS AS (i+1) STORED)",
            vec![20],
        ),
        (
            "CREATE DOMAIN id AS int DEFAULT '3' CHECK (VALUE>0)",
            vec![23, 16],
        ),
        ("CREATE DOMAIN d AS int[] CHECK (VALUE[1] > 0)", vec![16]),
        ("CREATE DOMAIN d AS varchar(4) DEFAULT 'test'", vec![1043]),
        (
            "CREATE TABLE t (i int, j int GENERATED ALWAYS AS (i+1) STORED, CHECK (j>0))",
            vec![23, 16],
        ),
        (
            "CREATE POLICY pol ON ty USING (i>0) WITH CHECK (t IS NOT NULL)",
            vec![16, 16],
        ),
    ] {
        let parsed = PostgreSQLTranslator::new()
            .translate(&parse(sql).unwrap())
            .unwrap_or_else(|e| panic!("{sql} {e:?}"));
        let result = analyze(&pg, &s, &parsed).unwrap_or_else(|e| panic!("{sql} {e:?}"));
        if sql.contains("varchar(4)") {
            assert_eq!(result.query.clauses[0].ty.modifier.0, 8);
        }
        assert_eq!(
            result
                .query
                .clauses
                .iter()
                .map(|v| v.ty.id.0)
                .collect::<Vec<_>>(),
            expected,
            "{sql}"
        );
    }
}

#[test]
#[ignore = "requires PG_DSN"]
fn subqueries_in_definitions() {
    let pg = connection(LivePg::connect_from_env());
    pg.query("CREATE TEMP TABLE ty(i int)").unwrap();
    let s = Snapshot::read(&pg);
    for sql in [
        "CREATE TABLE t (a int CHECK (a > (SELECT 1)))",
        "CREATE TABLE t (a int DEFAULT (SELECT 1))",
        "CREATE DOMAIN d AS int CHECK (VALUE > (SELECT 1))",
        "ALTER TABLE ty ADD COLUMN j int DEFAULT (SELECT 1)",
        "ALTER TABLE ty ADD CHECK (i > (SELECT 1))",
    ] {
        // PREPARE rejects the DDL before it checks the expression.
        pg.query("BEGIN; SET LOCAL search_path = pg_temp").unwrap();
        let error = pg.query(sql).unwrap_err();
        pg.query("ROLLBACK").unwrap();
        assert_eq!(error.sqlstate, "0A000", "{sql}");
        let stmt = PostgreSQLTranslator::new()
            .translate(&parse(sql).unwrap())
            .unwrap_or_else(|e| panic!("{sql} {e:?}"));
        let result = analyze(&pg, &s, &stmt);
        assert!(
            matches!(&result, Err(turso_pg_typing::Error::Rejected(e)) if e.sqlstate() == "0A000"),
            "{sql}: {result:?}"
        );
    }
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
fn session_types() {
    let ddl = "CREATE TEMP TABLE ty(i int);
               CREATE DOMAIN pg_temp.posint AS int;
               CREATE TYPE pg_temp.mood AS ENUM ('happy');
               CREATE TEMP TABLE local_types(x pg_temp.posint, y pg_temp.mood, z pg_temp.mood[])";
    let sql = [
        "SELECT x, y, z, x + 1 FROM local_types",
        "SELECT pg_typeof(x), pg_typeof(y), pg_typeof(z) FROM local_types",
        "SELECT NULL::pg_temp.posint, NULL::pg_temp.mood",
        "SELECT ARRAY[y], z[1], coalesce(y, y) FROM local_types",
        "SELECT y = 'nope' FROM local_types",
        "SELECT '{happy,nope}'::pg_temp.mood[]",
        "SELECT 'happy'::pg_temp.mood, '{happy}'::pg_temp.mood[]",
        "SELECT ARRAY[1,2]::pg_temp.mood",
    ];
    assert_eq!(run("session types", ddl, sql.into_iter()), 0);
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

#[test]
#[ignore = "requires PG_DSN"]
fn literal_inputs() {
    let mut lines = include_str!("literals.cases").lines();
    let ddl = lines.next().unwrap();
    assert_eq!(run("literals", ddl, lines), 0);
}
