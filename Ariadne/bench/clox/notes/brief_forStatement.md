
## This run: forStatement only

The proof in this directory has 162 of 164 bodies proved; `check_clox.json`
lists the two still `Admitted`: `body_forStatement` and `body_run`.  This
run proves **`body_forStatement` only**; `body_run` belongs to another
run, so leave it `Admitted` and do not work on it.

* A partial proof is in `with/run_partial/forStatement_draft.v`.  It gets
  through `beginScope`, `consume` and the initializer clause, and stops at
  `loopStart = currentChunk()->count`, where a `rewrite` of
  `Zlength bs = n` finds no matching term.  The condition and increment
  clauses (`emitJump`, `emitLoop`, `patchJump`) are drafted but not checked.
* Put the proof in a new file `grp_for.v`, listed in `proof_files.txt`
  just before `verif_clox.v` and imported by `verif_clox.v`; delete the
  `Admitted` stub of `body_forStatement` in `verif_compiler.v`.
* `forStatement`'s spec requires `depth <= scanner position` (credit for
  its `beginScope`).  If a spec has to change, change only internal specs
  (never `spec_clox.v`), keep every proved body proved, and say what
  changed and why, with the state that shows the problem.
* Keep every file under about 1200 s to compile (the tool's limit is
  per command); `verif_clox.v` needs more than 10 GB of memory.
* When `body_forStatement` ends in `Qed` and every file compiles, you are
  done.
