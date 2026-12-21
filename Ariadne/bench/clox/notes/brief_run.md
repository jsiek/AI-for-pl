
## This run: run (the VM's interpreter loop)

The proof in this directory has 163 of 164 bodies proved; the only one
still `Admitted` is `body_run` (in `grp_run.v`).  Prove it.

* A partial proof is in `with/run_partial/run_body.v`, built on
  `with/run_partial/run_lemmas.v`.  It proves the loop invariant, the
  instruction fetch and dispatch, and 11 of the 37 opcode cases plus the
  default: `OP_NIL`, `OP_TRUE`, `OP_FALSE`, `OP_POP`, `OP_JUMP`,
  `OP_LOOP`, `OP_JUMP_IF_FALSE`, `OP_NOT`, `OP_PRINT`, `OP_NEGATE`.
  Notes for the remaining cases are at the top of `run_body.v`.  Its
  `push` calls predate a spec change: `push` now takes a last argument
  `ni : bool` (pass `false`, with the tactics `ni_pre` / `ni_post`, as
  the push calls in `grp_run.v` do).
* The remaining cases include constants, locals, globals, upvalues,
  properties, the arithmetic and comparison operators, calls and invoke,
  closures, return and classes.  The helpers these need (`callValue`,
  `invoke`, `bindMethod`, `captureUpvalue`, `closeUpvalues`,
  `concatenate`, `defineMethod`, the table functions) are all proved
  against their specs in `clox_specs.v`; use those specs as they are.
* Keep each file under about 1200 s to compile; split the proof over
  several files (each listed in `proof_files.txt` before `verif_clox.v`
  and imported by it) rather than growing one file.  `verif_clox.v`
  needs more than 10 GB of memory.  A full build from scratch takes
  longer than one tool call: build in order, skipping files already
  compiled.
* If a spec has to change, change only internal specs (never
  `spec_clox.v`), keep every proved body proved, and say what changed
  and why, with the state that shows the problem.
