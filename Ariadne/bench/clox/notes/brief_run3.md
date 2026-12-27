
## This run: OP_CLOSURE (case_31 of run)

The proof in this directory has 163 of 164 bodies fully proved.
`body_run` ends in `Qed` in `run_main.v`; all 37 opcode cases but one
are proved.  The one left is `case_31` (OP_CLOSURE), still `Admitted`
in `run_c6.v` (coqchk lists only it).  Prove it.

The previous run got most of the way.  Its partial proof is in
`with/run_partial/`:

* `run_c31a.v` compiles.  Support lemmas for keeping the new closure
  lent: its fields explicit (`cnode`), opening the current frame when
  its closure may be the new closure (`open_c`/`close_c`), writing the
  upvalues array (`cnode_arr`/`cnode_arr_close`), unlending
  (`vmw_c_unlend`).
* `run_c31.v` gets through the constant read and function check,
  `newClosure` and the push, the loop invariant, both byte reads, the
  whole `isLocal` branch (bounds check on `index + 1`,
  `captureUpvalue`), the `index < upvalueCount` check and the loads in
  the `else` branch.  It stops at line 403, in the `else` branch where
  the frame's closure is the new closure itself: loading
  `upvalues[index]` leaves the side goal that the loaded value is a
  valid pointer or null, which should follow from
  `Hnv : null_or U' 7 (Znth b2 uscl)`.  Then come the array store, the
  closing `entailer!`, and the other sub-branch (the frame's closure is
  a different one); none of these were checked.

To finish:
1. Copy both files here, close that side goal and get the rest of
   `run_c31.v` to compile.
2. Delete the `Admitted` `case_31` from `run_c6.v`.
3. Import `Clox.run_c31a Clox.run_c31` in `run_main.v`.
4. Add `run_c31a.v` and `run_c31.v` to `proof_files.txt` after
   `run_c8i.v`.
5. Rebuild `run_main.v` and `verif_clox.v`.

Rules for this run:
* Internal specs (`clox_specs.v`, `clox_preds.v`, lemma files) may
  change; never `spec_clox.v` or the C.  Keep every proved body proved.
  Say in your answer what changed and why, with the state that shows
  the problem.
* Keep each file under about 1200 s to compile; split rather than grow
  one.  `verif_clox.v` needs more than 10 GB of memory.  A full build
  from scratch takes longer than one tool call: build in order,
  skipping files already compiled.
