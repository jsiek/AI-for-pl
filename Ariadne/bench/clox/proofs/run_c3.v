(* body_run, the cases of the operators *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* OP_EQUAL: valuesEqual needs both popped cells and both headers (maybe
   of one object) out of vmw at once; open. *)
Lemma case_15 : run_case 15.
Proof.
  case_start.
Admitted.

(* OP_GREATER *)
Lemma case_16 : run_case 16.
Proof.
  case_start.
  binop_proof 0 (fun a b => Float.cmp Cgt a b) (fun a b : float => Float.of_int (Int.repr 0)).
Qed.

(* OP_LESS *)
Lemma case_17 : run_case 17.
Proof.
  case_start.
  binop_proof 0 (fun a b => Float.cmp Clt a b) (fun a b : float => Float.of_int (Int.repr 0)).
Qed.

(* OP_ADD: run_c3b.v *)

(* OP_SUBTRACT *)
Lemma case_19 : run_case 19.
Proof.
  case_start.
  binop_proof 2 (fun a b : float => false) (fun a b => Float.sub a b).
Qed.

(* OP_MULTIPLY *)
Lemma case_20 : run_case 20.
Proof.
  case_start.
  binop_proof 2 (fun a b : float => false) (fun a b => Float.mul a b).
Qed.

(* OP_DIVIDE *)
Lemma case_21 : run_case 21.
Proof.
  case_start.
  binop_proof 2 (fun a b : float => false) (fun a b => Float.div a b).
Qed.
