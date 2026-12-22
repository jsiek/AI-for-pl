(* body_run, the cases of properties and classes *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma case_12 : run_case 12.
Proof.
  case_start.
Admitted.

Lemma case_13 : run_case 13.
Proof.
  case_start.
Admitted.

Lemma case_14 : run_case 14.
Proof.
  case_start.
Admitted.

Lemma case_34 : run_case 34.
Proof.
  case_start.
Admitted.

Lemma case_35 : run_case 35.
Proof.
  case_start.
Admitted.

Lemma case_36 : run_case 36.
Proof.
  case_start.
Admitted.
