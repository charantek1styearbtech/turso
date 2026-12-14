//! Compares the type of the result column of generated `SELECT <expression>`
//! statements in tursopg with the type in PostgreSQL. Runs when PG_DSN names
//! a PostgreSQL server.

mod expressions;
mod generator;
mod live_pg;
mod run;
mod source;

use generator::Generator;
use live_pg::LivePg;
use run::{skip_where_the_parser_differs, Answer, Expected, Run};
use turso_pg::{Connection, DatabaseOpts, OpenFlags, TypingMode};

#[test]
fn result_column_types_agree_with_postgres() {
    let Some(pg) = LivePg::connect_from_env() else {
        eprintln!("PG_DSN is not set; skipping");
        return;
    };
    pg.query("SET statement_timeout = '2s'")
        .expect("the timeout is set");
    let mut run = Run::from_env("type_differential");
    let mut generator = Generator::new(run.seed, run.wrong_args, &source::Builtins);
    // Exercise the same execution path as an ordinary connection.
    let (_io, db) = turso_pg::open_database_with_typing(
        ":memory:",
        None,
        OpenFlags::default(),
        DatabaseOpts::new(),
        TypingMode::Fallback,
    )
    .expect("the database opens");
    let tursopg = Connection::connect(&db).expect("the connection opens");
    if let Some(path) = std::env::var_os("REPLAY_CASES") {
        let stored = std::fs::read_to_string(path).expect("read replay file");
        let mut lines = stored.lines();
        let ddl = lines.next().unwrap();
        let columns = ddl
            .strip_prefix("CREATE TEMP TABLE ty ")
            .expect("temporary table fixture");
        pg.query(ddl).unwrap();
        tursopg
            .execute(format!("CREATE TABLE ty {columns}"))
            .unwrap();
        run.cases = lines.clone().count();
        assert!(run.cases > 0);
        for sql in lines {
            compare_statement(&pg, &tursopg, &mut run, sql);
        }
        run.finish();
        return;
    }
    // Both databases get the same table, so it has only the column types that
    // tursopg can create.
    let dropped = generator.retain_columns(|sql_type| {
        let created = tursopg.execute(format!("CREATE TABLE probe (x {sql_type})"));
        if created.is_ok() {
            tursopg
                .execute("DROP TABLE probe")
                .expect("the probe table is dropped");
        }
        created.is_ok()
    });
    println!("column types that tursopg can't create: {dropped:?}");
    pg.query(&generator.create_table_sql(true))
        .expect("the table is created");
    tursopg
        .execute(generator.create_table_sql(false))
        .expect("tursopg creates the table");
    let mut replay = std::env::var_os("SAVE_CASES")
        .map(|path| std::fs::File::create(path).expect("create replay file"));
    if let Some(file) = &mut replay {
        use std::io::Write;
        writeln!(file, "{}", generator.create_table_sql(true)).unwrap();
    }
    for _ in 0..run.cases {
        generator.wrong_args = run.wrong_args && generator.r.one_in(3);
        let case = generator.begin_case(true);
        let expression = generator.expression();
        let select = format!("SELECT {expression} AS c{} LIMIT 1", case.from);
        if let Some(file) = &mut replay {
            use std::io::Write;
            writeln!(file, "{select}").unwrap();
        }
        compare_statement(&pg, &tursopg, &mut run, &select);
    }
    run.finish();
}

fn compare_statement(pg: &LivePg, tursopg: &Connection, run: &mut Run, sql: &str) {
    let expected = match pg.describe(sql) {
        Ok((columns, _)) => Expected::Value(columns[0]),
        Err(error) => Expected::Error(error),
    };
    let expected = skip_where_the_parser_differs(sql, expected);
    run.compare(sql, expected, ask_tursopg(tursopg, sql));
}

fn ask_tursopg(tursopg: &Connection, select: &str) -> Answer {
    let statement = match tursopg.prepare(select) {
        Ok(statement) => statement,
        Err(error) => {
            return Answer::Error {
                sqlstate: error.sqlstate,
                message: error.to_string(),
            }
        }
    };
    let analyzed = statement
        .result_type(0)
        .unwrap_or_else(|| panic!("no analyzed type: {select}"));
    let ty = statement
        .get_column_type_info(0)
        .unwrap_or_else(|err| panic!("missing result metadata: {select}: {err}"))
        .and_then(|info| info.dialect_type)
        .unwrap_or_else(|| panic!("no PostgreSQL type: {select}"));
    assert_eq!(ty, analyzed, "{select}");
    Answer::Type(ty.id.0)
}

#[test]
#[ignore = "requires PG_DSN"]
fn executed_argument_types() {
    let pg = LivePg::connect_from_env().expect("PG_DSN must name PostgreSQL 18");
    let run = Run::from_env("type_differential");
    let conn = create_fixture(&pg);
    pg.query(expressions::ROW).unwrap();
    conn.execute(expressions::ROW).unwrap();
    let mut rng = generator::Lcg(run.seed);
    let mut distinct = std::collections::BTreeSet::new();
    let mut failed = 0;
    let mut matched = 0;
    for index in 0..run.cases {
        let case = expressions::generate(&mut rng, index);
        let sql = case.sql();
        let probe = case.probe();
        distinct.insert(sql.clone());
        let (out, arg) = case.reference(&pg);
        let check = || -> Result<(), String> {
            let stmt = conn
                .prepare(&sql)
                .map_err(|e| format!("prepare {} {e}", e.sqlstate))?;
            let ty = stmt.result_type(0).ok_or("missing result type")?;
            let info = stmt
                .get_column_type_info(0)
                .unwrap()
                .and_then(|c| c.dialect_type);
            if ty.id.0 != out || info != Some(ty) {
                return Err(format!("result {ty:?} metadata {info:?}"));
            }
            let mut stmt = conn
                .prepare(&probe)
                .map_err(|e| format!("probe {} {e}", e.sqlstate))?;
            if stmt.result_type(0).map(|ty| ty.id.0) != Some(2206) {
                return Err("pg_typeof must return regtype".into());
            }
            let rows = stmt
                .run_collect_rows()
                .map_err(|e| format!("execution {} {e}", e.sqlstate))?;
            if rows.len() != 1 || rows[0][0].as_int() != Some(i64::from(arg)) {
                return Err(format!("pg_typeof returned {rows:?}"));
            }
            Ok(())
        };
        match check() {
            Ok(()) => matched += 1,
            Err(error) => {
                failed += 1;
                println!(
                    "seed={} #{index} output={out} argument={arg} {error} | {sql}",
                    run.seed
                );
            }
        }
    }
    println!(
        "executed seed={} cases={} distinct={} matched={matched} failed={failed}",
        run.seed,
        run.cases,
        distinct.len()
    );
    assert_eq!(failed, 0);
}

#[test]
#[ignore = "requires PG_DSN"]
fn inferred_parameters() {
    let pg = LivePg::connect_from_env().expect("PG_DSN must name PostgreSQL 18");
    let conn = create_fixture(&pg);
    let (seed, queries) = expressions::parameterized();
    let mut failed = 0;
    let mut rejected = 0;
    for (index, sql) in queries.iter().enumerate() {
        let expected = pg.describe(sql).map_err(|e| e.sqlstate);
        let actual = conn
            .prepare(sql)
            .map(|stmt| {
                let out = (0..stmt.num_columns())
                    .map(|i| {
                        stmt.result_type(i)
                            .unwrap_or_else(|| panic!("missing type for column {i}: {sql}"))
                            .id
                            .0
                    })
                    .collect();
                (out, stmt.parameter_types().to_vec())
            })
            .map_err(|e| e.sqlstate.to_owned());
        if actual != expected {
            failed += 1;
            println!("seed={seed} #{index} expected={expected:?} actual={actual:?} | {sql}");
        } else if actual.is_err() {
            rejected += 1;
        }
    }
    println!(
        "parameters seed={seed} cases={} rejected={rejected} failed={failed}",
        queries.len()
    );
    assert_eq!(failed, 0);
}

#[test]
#[ignore = "requires PG_DSN"]
fn create_table_as_keeps_the_result_types() {
    let pg = LivePg::connect_from_env().expect("PG_DSN must name PostgreSQL 18");
    let conn = create_fixture(&pg);
    // The output of the SELECT can be right while a later statement sees
    // a different type. Read the columns back after the schema is stored.
    for (i, query) in [
        "SELECT v, n, c, a FROM src",
        "SELECT v::varchar(8), n::numeric(6,-2), c::text, a::varchar(9)[] FROM src",
        "SELECT * FROM src UNION ALL SELECT * FROM src",
        "SELECT * FROM src UNION ALL SELECT v::varchar(8), n::numeric(8,3), c::char(7), a::varchar(9)[] FROM src",
    ]
    .iter()
    .enumerate()
    {
        let ddl = format!(
            "TABLE copy{i} AS WITH src AS (SELECT 'x'::varchar(3) AS v, 1::numeric(5,2) AS n, \
             'y'::char(2) AS c, ARRAY['a']::varchar(4)[] AS a) {query}"
        );
        pg.query(&format!("CREATE TEMP {ddl}")).unwrap();
        conn.execute(format!("CREATE {ddl}")).unwrap();
        let rows = pg
            .query(&format!(
                "SELECT atttypid, atttypmod FROM pg_attribute \
                 WHERE attrelid='pg_temp.copy{i}'::regclass AND attnum > 0 ORDER BY attnum"
            ))
            .unwrap();
        let stmt = conn.prepare(&format!("SELECT * FROM copy{i}")).unwrap();
        assert_eq!(stmt.num_columns(), rows.len(), "{ddl}");
        for (index, row) in rows.iter().enumerate() {
            let ty = stmt.result_type(index).unwrap();
            assert_eq!(
                row.as_slice(),
                [Some(ty.id.0.to_string()), Some(ty.modifier.0.to_string())],
                "{ddl}, column {index}"
            );
        }
    }
}

fn create_fixture(pg: &LivePg) -> Connection {
    let (_io, db) =
        turso_pg::open_database(":memory:", None, OpenFlags::default(), DatabaseOpts::new())
            .unwrap();
    let conn = Connection::connect(&db).unwrap();
    pg.query(&format!("CREATE TEMP {}", expressions::TABLE))
        .unwrap();
    conn.execute(format!("CREATE {}", expressions::TABLE))
        .unwrap();
    conn
}
