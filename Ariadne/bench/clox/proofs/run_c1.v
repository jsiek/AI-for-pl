(* body_run, the cases OP_NIL, OP_TRUE, OP_FALSE *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.run_frame Clox.run_cdefs.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma case_1 : run_case 1.
Proof.
  case_start.
  forward_call (v_value, 1, false, Float.of_int (Int.repr 0), nullval).
  push_simple2 gv U1 js1 t1 stk1 1 false v_value v_instruction.
Qed.

Lemma case_2 : run_case 2.
Proof.
  case_start.
  forward_call (v_value, 0, true, Float.of_int (Int.repr 0), nullval).
  push_simple2 gv U1 js1 t1 stk1 0 true v_value v_instruction.
Qed.

Lemma case_3 : run_case 3.
Proof.
  case_start.
  forward_call (v_value, 0, false, Float.of_int (Int.repr 0), nullval).
  push_simple2 gv U1 js1 t1 stk1 0 false v_value v_instruction.
Qed.
