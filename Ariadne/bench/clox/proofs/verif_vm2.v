Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.



Lemma freeVM_post : forall gv (V : reptype tVM) (Delta : tycontext),
  ENTAIL Delta, PROP () LOCAL (gvars gv) SEP (data_at Ews tVM V (gv _vm); mem_mgr gv)
  |-- (PROP () RETURN () SEP (mem_mgr gv; EX v : reptype tVM, data_at Ews tVM v (gv _vm)) *
       stackframe_of f_freeVM)%logic.
Proof.
  intros. forget (gv _vm) as p.
  go_lowerx.
  Exists V. unfold stackframe_of. cbn [f_freeVM fn_vars map fold_right].
  cancel.
Qed.

Lemma body_freeVM : semax_body Vprog Gprog f_freeVM freeVM_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
