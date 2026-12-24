(* body_run, the cases of globals *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
Require Import Clox.run_c3e Clox.run_up Clox.run_name.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* OP_GET_GLOBAL *)
Lemma case_7 : run_case 7.
Proof.
  case_start.
  apply -> seq_assoc.
  rs_prefix gv U1 js1 t1 stk1 Hne v_name v_value ov Hov.
  sep_apply (vmw_glob gv U1 js1 t1 stk1). Intros cnt gcap es e LL.
  forward.
  forward_call (Ews, field_address tVM (DOT _globals) (gv _vm), cnt, gcap, es, e, ov, gv, U1, LL, v_value).
  Intros vret. destruct vret as [bf v]. simpl fst in *; simpl snd in *.
  match goal with H : table_in U1 cnt gcap es |- _ =>
    sep_apply (glob_close gv U1 js1 t1 stk1 cnt gcap es e LL H) end.
  destruct bf.
  - fif; [ bad_br | ].
    assert (Hv : value_in U1 v) by auto.
    push_value gv U1 js1 t1 stk1 v_value v.
    forward.
    fin_inv U1 js1 (t1 + 1) (upd_Znth t1 stk1 v).
    all: try (apply Forall_upd_Znth; auto).
  - fif; [ | bad_br ].
    forward.
    forward_call (gv, U1, @nil val, js1, t1, stk1, gv ___stringlit_101, lit_s ___stringlit_101, ov).
    all: try solve [repeat split; first [lit_ok | right; reflexivity | auto]].
    try sep_apply (data_at_data_at_ Ews tValue _ v_value).
    sep_apply (data_at__Tsh_join tValue v_value).
    forward.
    Exists 2 U1 0 stk1. to_blank_all. entailer!.
Qed.

(* NEED(1), then peek(0) and the globals table with the peeked cell *)
Ltac glob_peek gv U1 js1 t1 stk1 Hne v_value :=
  destruct (Z.leb 1 (t1 - jtop js1)) eqn:Ec;
  [ | apply Z.leb_gt in Ec; need_fail gv U1 js1 t1 stk1 Hne v_value ];
  apply Z.leb_le in Ec;
  let Hj := fresh "Hj" in
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto);
  need_ok gv U1 js1 t1 stk1 Hne;
  let Hv := fresh "Hv" in
  assert (Hv : value_in U1 (Znth (t1 - 1) stk1))
    by (match goal with H : Forall (value_in U1) stk1 |- _ =>
          rewrite Forall_forall in H; apply H, Znth_In; lia end);
  peek_tac gv U1 js1 t1 stk1 0; replace (t1 - 1 - 0) with (t1 - 1) by lia;
  sep_apply (vmw_glob1 gv U1 js1 t1 stk1 (t1 - 1) ltac:(lia)).

(* OP_DEFINE_GLOBAL *)
Lemma case_8 : run_case 8.
Proof.
  case_start.
  apply -> seq_assoc.
  rs_prefix gv U1 js1 t1 stk1 Hne v_name__1 v_value ov Hov.
  glob_peek gv U1 js1 t1 stk1 Hne v_value.
  Intros cnt gcap es e LL.
  forward.
  forward_call (gv, field_address tVM (DOT _globals) (gv _vm), cnt, gcap, es, e, ov, U1, LL, Ews,
                stack_slot gv (t1 - 1), Znth (t1 - 1) stk1).
  Intros vret. destruct vret as [[[[b cnt'] cap'] es'] e']. simpl fst in *; simpl snd in *.
  match goal with H : table_in U1 cnt' cap' es' |- _ =>
    sep_apply (glob_close1 gv U1 js1 t1 stk1 (t1 - 1) cnt' cap' es' e' LL H) end.
  pop_tac gv U1 js1 t1 stk1.
  forward.
  fin_inv U1 js1 (t1 - 1) stk1.
Qed.

(* OP_SET_GLOBAL *)
Lemma case_9 : run_case 9.
Proof.
  case_start.
  apply -> seq_assoc.
  rs_prefix gv U1 js1 t1 stk1 Hne v_name__2 v_value ov Hov.
  glob_peek gv U1 js1 t1 stk1 Hne v_value.
  Intros cnt gcap es e LL.
  forward.
  forward_call (gv, field_address tVM (DOT _globals) (gv _vm), cnt, gcap, es, e, ov, U1, LL, Ews,
                stack_slot gv (t1 - 1), Znth (t1 - 1) stk1).
  Intros vret. destruct vret as [[[[b cnt'] cap'] es'] e']. simpl fst in *; simpl snd in *.
  match goal with H : table_in U1 cnt' cap' es' |- _ =>
    sep_apply (glob_close1 gv U1 js1 t1 stk1 (t1 - 1) cnt' cap' es' e' LL H) end.
  destruct b.
  - fif; [ | bad_br ].
    sep_apply (vmw_glob gv U1 js1 t1 stk1). Intros cnt2 gcap2 es2 e2 LL2.
    forward.
    forward_call (field_address tVM (DOT _globals) (gv _vm), cnt2, gcap2, es2, e2, ov, gv, U1, LL2).
    Intros vret. destruct vret as [b2 es3]. simpl fst in *; simpl snd in *.
    match goal with H : table_in U1 cnt2 gcap2 es3 |- _ =>
      sep_apply (glob_close gv U1 js1 t1 stk1 cnt2 gcap2 es3 e2 LL2 H) end.
    forward.
    forward_call (gv, U1, @nil val, js1, t1, stk1, gv ___stringlit_101, lit_s ___stringlit_101, ov).
    all: try solve [repeat split; first [lit_ok | right; reflexivity | auto]].
    try sep_apply (data_at_data_at_ Ews tValue _ v_value).
    sep_apply (data_at__Tsh_join tValue v_value).
    forward.
    Exists 2 U1 0 stk1. to_blank_all. entailer!.
  - fif; [ bad_br | ].
    forward.
    fin_inv U1 js1 t1 stk1.
Qed.
