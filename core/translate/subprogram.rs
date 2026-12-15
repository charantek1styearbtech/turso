//! The build and the call of a subprogram: a trigger body or a foreign-key
//! action.
//!
//! A subprogram starts no transaction and has no statement journal. The
//! statement that runs it does these for it. Thus the caller of a subprogram
//! adds the needs of the subprogram to its own needs, and a caller that is
//! also a subprogram sends them to its own caller, up to the statement. This
//! module is the only place that sends the needs of a subprogram to its
//! caller.

use crate::alloc::{DynBox, TryClone};
use crate::sync::{Arc, OnceLock, Weak};
use crate::translate::emitter::Resolver;
use crate::translate::plan::BitSet;
use crate::translate::{build_program, ProgramBuilder};
use crate::vdbe::insn::{Insn, Subprogram};
use crate::vdbe::{BranchOffset, PreparedProgram};
use crate::{Connection, Result};

/// A built subprogram, and what the statement that runs it needs because of
/// it. Only [build_subprogram] makes one.
pub(super) struct BuiltSubprogram {
    program: Arc<PreparedProgram>,
    needs: SubprogramNeeds,
}

impl BuiltSubprogram {
    /// The program, for the slot that a recursive call reads (see
    /// [emit_recursive_subprogram_call]).
    pub(super) fn program(&self) -> &Arc<PreparedProgram> {
        &self.program
    }
}

/// What a subprogram needs from the statement that runs it.
struct SubprogramNeeds {
    /// The subprogram can raise ABORT. A statement that writes more than one
    /// row and can abort needs a statement journal.
    may_abort: bool,
    /// The databases that the subprogram writes. The statement starts a
    /// write transaction on each of them.
    write_databases: BitSet,
    /// The databases that the subprogram reads. The statement starts a read
    /// transaction on each of them that it does not write.
    read_databases: BitSet,
}

/// Emits the call of `callee` in `program`, and adds the needs of `callee`
/// to the needs of `program`. Each register of `param_registers` holds a
/// parameter of `callee`, in the order of the parameters. When `callee`
/// stops with RAISE(IGNORE), `program` continues at `ignore_jump_target`.
pub(super) fn emit_subprogram_call(
    program: &mut ProgramBuilder,
    resolver: &Resolver,
    callee: &BuiltSubprogram,
    param_registers: Vec<usize>,
    ignore_jump_target: BranchOffset,
) -> Result<()> {
    let needs = &callee.needs;
    // SQLite compiles a subprogram with the statement that runs it as its
    // top-level parse, so the sqlite3MayAbort() calls of the subprogram set
    // the mayAbort flag of the statement (trigger.c codeRowTrigger). A
    // subprogram that cannot abort does not make the statement use a
    // statement journal.
    if needs.may_abort {
        program.mark_may_abort();
    }
    // A subprogram emits no Transaction instruction, so the caller starts the
    // transactions of the subprogram before Insn::Program enters it.
    for db_id in &needs.write_databases {
        program.begin_write_on_database(db_id, resolver)?;
    }
    for db_id in &needs.read_databases {
        if !needs.write_databases.get(db_id) {
            program.begin_read_on_database(db_id, resolver)?;
        }
    }
    program.emit_insn(Insn::Program {
        param_registers: param_registers.into(),
        program: Subprogram::PreparedProgram(callee.program.clone()),
        ignore_jump_target,
    });
    Ok(())
}

/// Emits the call of a subprogram whose build is not finished: a foreign-key
/// action that fires itself again. `slot` gets the program when its build is
/// finished. The parameters are as for [emit_subprogram_call].
///
/// The call adds no needs to `program`. The callee calls `program`, directly
/// or through other subprograms. When the build of the callee is finished,
/// its own call adds the needs of the callee to its caller, and from there
/// they go to the statement.
pub(super) fn emit_recursive_subprogram_call(
    program: &mut ProgramBuilder,
    slot: Arc<OnceLock<Weak<PreparedProgram>>>,
    param_registers: Vec<usize>,
    ignore_jump_target: BranchOffset,
) {
    program.emit_insn(Insn::Program {
        param_registers: param_registers.into(),
        program: Subprogram::Pending(slot),
        ignore_jump_target,
    });
}

/// Builds the program of `builder`, a subprogram, with its needs.
/// `description` is the text of the program in EXPLAIN.
pub(super) fn build_subprogram(
    builder: DynBox<ProgramBuilder>,
    connection: &Arc<Connection>,
    description: &str,
) -> Result<BuiltSubprogram> {
    let may_abort = builder.may_abort();
    let built = build_program(builder, connection, true, description)?;
    let program = built.prepared().clone();
    let needs = SubprogramNeeds {
        may_abort,
        write_databases: program.write_databases.try_clone()?,
        read_databases: program.read_databases.try_clone()?,
    };
    Ok(BuiltSubprogram { program, needs })
}
