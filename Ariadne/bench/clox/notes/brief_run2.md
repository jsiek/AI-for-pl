
## This run: the 16 open opcode cases of run

The proof in this directory has 163 of 164 bodies fully proved.
`body_run` ends in `Qed` in `run_main.v`, over one lemma per opcode
(`run_c*.v`); 21 opcodes plus default are proved, and these 16 case
lemmas are still `Admitted` (coqchk lists them):

  CONSTANT (case_0); GET/DEFINE/SET_GLOBAL (7-9); GET/SET_UPVALUE
  (10-11); GET/SET_PROPERTY, GET_SUPER (12-14); EQUAL (15); INVOKE,
  SUPER_INVOKE (29-30); CLOSURE (31); CLASS (34); INHERIT (35);
  METHOD (36).

Prove them.  What the previous run found:

* **CONSTANT:** pushing a constant of the frame's function passes
  `lq = Some (f, 3)`, so `push_src None` would need
  `node f |-- cell v * (cell v -* node f)` for a fixed value `v`; that
  fails because `node f` hides the function's constants behind an
  existential.  Change `push_spec` (internal; allowed) so this case
  works, then re-prove `push`'s body and every caller.
* **Name lookups (7-9, 12-14, 29, 30, 34, 36):** need the name
  constant's object header while the frame's function and closure are
  lent out of `vmw`, including the case where the constant is that
  function itself.  Prove a lemma for this once and reuse it.
* **EQUAL:** both popped cells and both object headers out of `vmw` at
  once, possibly the same object.
* **INHERIT:** both classes' method tables open at once, with a wand
  that accepts the subclass's new table.
* **Upvalues (10-11) and CLOSURE (31):** support for `readUpvalue`'s
  spec.

Rules for this run:
* Internal specs (`clox_specs.v`, `clox_preds.v`, lemma files) may
  change; never `spec_clox.v` or the C.  Keep every proved body proved.
  Say in your answer what changed and why, with the state that shows
  the problem.
* Keep each file under about 1200 s to compile; add new `run_c*.v`
  files (listed in `proof_files.txt` before `run_main.v`) rather than
  growing one.  `verif_clox.v` needs more than 10 GB of memory.  A full
  build from scratch takes longer than one tool call: build in order,
  skipping files already compiled.
