//! Compares the type of the result column of generated `SELECT <expression>`
//! statements in tursopg with the type in PostgreSQL. Runs when PG_DSN names
//! a PostgreSQL server.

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
