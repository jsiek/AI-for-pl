(* body_run, the cases of upvalues and closures *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma case_10 : run_case 10.
Proof.
  case_start.
Admitted.

Lemma case_11 : run_case 11.
Proof.
  case_start.
Admitted.

Lemma case_31 : run_case 31.
Proof.
  case_start.
Admitted.
