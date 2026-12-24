(* body_run, OP_GET_UPVALUE and OP_SET_UPVALUE *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
Require Import Clox.run_c0 Clox.run_up.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma vmw_fc : forall gv U L js t stk, vmw gv U L js t stk |-- !! field_compatible tVM [] (gv _vm).
Proof. intros. unfold vmw, vm_state. Intros frs gl st ini os. entailer!. Qed.

Lemma closed_isptr : forall u, field_compatible tUpvalue (DOT _location) u ->
  is_pointer_or_null (field_address tUpvalue (DOT _closed) u).
Proof.
  intros u H. rewrite field_compatible_cons in H. simpl in H. destruct H as [_ H].
  apply isptr_is_pointer_or_null. apply field_address_isptr.
  rewrite field_compatible_cons. simpl. split; [ | exact H].
  unfold in_members. simpl. repeat (first [left; reflexivity | right]).
Qed.

Lemma fc_closed : forall u, field_compatible tUpvalue (DOT _location) u ->
  field_compatible tUpvalue (DOT _closed) u.
Proof.
  intros u H. rewrite field_compatible_cons in H. simpl in H. destruct H as [_ H].
  rewrite field_compatible_cons. simpl. split; [ | exact H].
  unfold in_members. simpl. repeat (first [left; reflexivity | right]).
Qed.

Lemma up_valid_all : forall gv U os f cl n us, U_ok U -> Forall (null_or U 7) us -> Zlength us = n ->
  In (f, 3) U -> In (cl, 2) U ->
  forall i, 0 <= i < n -> Znth i us <> nullval ->
  objlist_l gv U (f :: cl :: map fst os) U * open_chain gv U os (head_ptr os) |-- valid_pointer (Znth i us).
Proof.
  intros. apply up_valid; auto. apply up_in; auto. lia.
Qed.

Ltac ru_side :=
  repeat split; auto with share; try rep_lia;
  try (eapply null_or_pn; eauto); try (eapply vh_U_ptr; eauto);
  try (eapply up_valid_all; eassumption);
  try match goal with |- context [valid_pointer] =>
    idtac "CTXRU"; match goal with H : ?T |- _ => idtac H ":" T; fail end end.

(* CHECK(readUpvalue(frame, &up)): the VM opened (vw_up), the call, and,
   if the check fails, the runtime error; on success the VM closed again
   and u, the upvalue, an upvalue of U1 *)
Ltac ru_prefix gv U1 js1 t1 stk1 Hne vb v_value u Hu :=
  sep_apply (vw_up gv U1 js1 t1 stk1 Hne);
  let cl := fresh "cl" in let pos := fresh "pos" in let f := fresh "f" in
  let n := fresh "n" in let ups := fresh "ups" in let us := fresh "us" in
  let os := fresh "os" in
  match goal with H : U_ok U1 |- _ => clear H end;
  Intros cl pos f n ups us os;
  match goal with H : U_ok U1 |- _ => rename H into HU1 end;
  sep_apply (vw_fn gv U1 f (next_of f U1));
  let bs := fresh "bs" in let cap := fresh "cap" in let code := fresh "code" in
  let vals := fresh "vals" in let vcap := fresh "vcap" in let varr := fresh "varr" in
  Intros bs cap code vals vcap varr;
  sep_apply (fn_code_out f bs cap code vals vcap varr);
  sep_apply (up_fields_out gv U1 js1 cl pos f n ups us);
  sep_apply (fc_fold (fptr gv js1) cl f pos bs cap code Ews);
  let Hups := fresh "Hups" in
  assert_PROP (is_pointer_or_null ups) as Hups;
  [ destruct (Z.eq_dec n 0) as [E0|E0];
    [ match goal with H : n = 0 -> ups = nullval |- _ => rewrite (H E0) end; entailer!
    | rewrite if_false by auto; entailer!; apply isptr_is_pointer_or_null; auto ] | ];
  let Erb := fresh "Erb" in
  destruct (andb (andb (pos <? Zlength bs) (Znth pos bs <? n))
             (if Val.eq (Znth (Znth pos bs) us) nullval then false else true)) eqn:Erb;
  [ | eapply semax_dw with (Q := FF); [| apply semax_ff];
      forward_call (fptr gv js1, vb, cl, f, code, pos, cap, bs, Ews, Tsh, n, ups, us, gv, U1,
                    f :: cl :: map fst os, os, head_ptr os);
      [ ru_side | ];
      rewrite Erb; idtac "M1";
      let Hp1 := fresh "Hp1" in
      assert (Hp1 : 0 <= (if pos <? Zlength bs then pos + 1 else pos) <= Int.max_signed)
        by (let EE := fresh "EE" in
            destruct (pos <? Zlength bs) eqn:EE; [apply Z.ltb_lt in EE|]; rep_lia);
      idtac "M1a";
      sep_apply (fc_unfold (fptr gv js1) cl f (if pos <? Zlength bs then pos + 1 else pos) bs cap code Ews);
      idtac "M1b";
      sep_apply (fn_code_in f bs cap code vals vcap varr);
      idtac "M1c";
      sep_apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr) (node gv U1 f 3 (next_of f U1)));
      idtac "M1d";
      sep_apply (up_close gv U1 js1 t1 stk1 cl (if pos <? Zlength bs then pos + 1 else pos) f n ups us os Hp1);
      idtac "M2";
      forward_if; [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ] ];
  let Enn := fresh "Enn" in let Eb := fresh "Eb" in let Ei := fresh "Ei" in
  apply andb_prop in Erb as [Erb Enn]; apply andb_prop in Erb as [Eb Ei];
  idtac "M3";
  eapply semax_dw;
  [ forward_call (fptr gv js1, vb, cl, f, code, pos, cap, bs, Ews, Tsh, n, ups, us, gv, U1,
                  f :: cl :: map fst os, os, head_ptr os);
    [ ru_side | ];
    rewrite Eb, Ei, Enn; cbn [andb];
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]
  | ];
  idtac "M4";
  apply Z.ltb_lt in Eb; apply Z.ltb_lt in Ei;
  let Hsl := fresh "Hsl" in
  assert (Hsl := byte_range bs pos ltac:(assumption) ltac:(lia));
  let Hun := fresh "Hun" in
  assert (Hun : Znth (Znth pos bs) us <> nullval)
    by (let EE := fresh "EE" in intro EE; rewrite EE in Enn;
        destruct (Val.eq nullval nullval); [discriminate | contradiction]);
  assert (Hu : In (Znth (Znth pos bs) us, 7) U1) by (apply up_in; auto; lia);
  set (u := Znth (Znth pos bs) us) in *;
  idtac "M5";
  let Hp1 := fresh "Hp1" in
  assert (Hp1 : 0 <= pos + 1 <= Int.max_signed) by rep_lia;
  sep_apply (fc_unfold (fptr gv js1) cl f (pos + 1) bs cap code Ews);
  sep_apply (fn_code_in f bs cap code vals vcap varr);
  sep_apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr) (node gv U1 f 3 (next_of f U1)));
  sep_apply (up_close gv U1 js1 t1 stk1 cl (pos + 1) f n ups us os Hp1).

(* OP_GET_UPVALUE *)
Lemma case_10 : run_case 10.
Proof.
  case_start.
  apply -> seq_assoc.
  ru_prefix gv U1 js1 t1 stk1 Hne v_upvalue v_value u Hu.
  assert_PROP (field_compatible tVM [] (gv _vm)) as Hfcv.
  { sep_apply (vmw_fc gv U1 [] js1 t1 stk1). entailer!. }
  forward.
  all: try solve [entailer!; apply isptr_is_pointer_or_null; eapply vh_U_ptr; eauto].
  sep_apply (up_loc gv U1 js1 t1 stk1 u Hu). Intros loc b.
  destruct b; unfold up_w.
  - match goal with H : exists i, _ |- _ => destruct H as [i [Hi ->]] end.
    forward.
    all: try solve [entailer!; apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto].
    sep_apply (modus_ponens_wand (field_at Ews tUpvalue (DOT _location) (stack_slot gv i) u)
                 (vmw gv U1 [] js1 t1 stk1)).
    assert (Hk : value_in U1 (Znth i stk1))
      by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
    ni_pre.
    forward_call (gv, U1, @nil val, js1, t1, stk1, stack_slot gv i, Ews,
                  Znth i stk1, Some i, @None (val * Z), @nil val, false).
    { unfold push_res. cancel. }
    { repeat match goal with |- _ /\ _ => split end;
      try apply push_src_slot; try apply push_frame_same; try (right; reflexivity);
      try (let Hni := fresh in intro Hni; discriminate Hni);
      auto with share; try lia. }
    Intros. ni_post.
    forward.
    fin_inv U1 js1 (t1 + 1) (upd_Znth t1 stk1 (Znth i stk1)).
    all: try (apply Forall_upd_Znth; auto).
  - forward.
    all: try solve [entailer!; try subst;
                    first [apply fc_closed; auto | apply closed_isptr; auto | simpl; apply closed_isptr; auto]].
    match goal with |- context [field_at Ews tUpvalue (DOT _location) loc u -* ?Q] =>
      sep_apply (modus_ponens_wand (field_at Ews tUpvalue (DOT _location) loc u) Q) end.
    Intros c.
    sep_apply (up_cellw_inst gv U1 u loc c); auto.
    ni_pre.
    forward_call (gv, U1, [u], js1, t1, stk1, loc, Ews, c, @None Z, Some (u, 7), @nil val, false).
    { unfold push_res. cancel. }
    { repeat match goal with |- _ /\ _ => split end;
      try apply push_src_lent; try apply push_frame_lent; try (right; reflexivity);
      try (let Hni := fresh in intro Hni; discriminate Hni);
      auto with share. }
    Intros. ni_post.
    unfold push_post.
    sep_apply (vmw_unlend gv U1 [] js1 (t1 + 1) (upd_Znth t1 stk1 c) u 7); auto.
    forward.
    fin_inv U1 js1 (t1 + 1) (upd_Znth t1 stk1 c).
    all: try (apply Forall_upd_Znth; auto).
Qed.

(* OP_SET_UPVALUE *)
Lemma case_11 : run_case 11.
Proof.
  case_start.
  apply -> seq_assoc.
  ru_prefix gv U1 js1 t1 stk1 Hne v_upvalue__1 v_value u Hu.
  destruct (Z.leb 1 (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  need_ok gv U1 js1 t1 stk1 Hne.
  assert (Hv : value_in U1 (Znth (t1 - 1) stk1))
    by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  assert (Hok : value_ok (Znth (t1 - 1) stk1)) by (apply vh_value_in_ok with U1; auto).
  peek_tac gv U1 js1 t1 stk1 0. replace (t1 - 1 - 0) with (t1 - 1) by lia.
  forward.
  all: try solve [entailer!; apply isptr_is_pointer_or_null; eapply vh_U_ptr; eauto].
  sep_apply (up_loc gv U1 js1 t1 stk1 u Hu). Intros loc b.
  destruct b; unfold up_w.
  - match goal with H : exists i, _ |- _ => destruct H as [i [Hi ->]] end.
    forward.
    all: try solve [entailer!; apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto].
    sep_apply (modus_ponens_wand (field_at Ews tUpvalue (DOT _location) (stack_slot gv i) u)
                 (vmw gv U1 [] js1 t1 stk1)).
    destruct (Z.eq_dec i (t1 - 1)) as [-> | Hne'].
    + cell_out gv U1 js1 t1 stk1 (t1 - 1).
      forward_call (Ews, stack_slot gv (t1 - 1), stack_slot gv (t1 - 1), Znth (t1 - 1) stk1, true).
      all: try solve [cancel].
      all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share;
                      intros _; split; reflexivity].
      cbv iota.
      cell_in.
      forward.
      fin_inv U1 js1 t1 stk1.
    + sep_apply (vmw_cell2 gv U1 [] js1 t1 stk1 i (t1 - 1) (Znth (t1 - 1) stk1)); try lia; auto.
      sep_apply (data_at_data_at_ Ews tValue (Znth i stk1) (stack_slot gv i)).
      forward_call (Ews, stack_slot gv i, stack_slot gv (t1 - 1), Znth (t1 - 1) stk1, false).
      all: try solve [cancel].
      all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; intro Hx; discriminate Hx].
      cbv iota.
      match goal with |- context [?A -* vmw ?a ?b ?c ?d ?e ?f] =>
        sep_apply (modus_ponens_wand A (vmw a b c d e f)) end.
      forward.
      fin_inv U1 js1 t1 (upd_Znth i stk1 (Znth (t1 - 1) stk1)).
  - forward.
    all: try solve [entailer!; try subst;
                    first [apply fc_closed; auto | apply closed_isptr; auto | simpl; apply closed_isptr; auto]].
    match goal with |- context [field_at Ews tUpvalue (DOT _location) loc u -* ?Q] =>
      sep_apply (modus_ponens_wand (field_at Ews tUpvalue (DOT _location) loc u) Q) end.
    Intros c.
    sep_apply (vmw_cell gv U1 [u] js1 t1 stk1 (t1 - 1)); try lia. Intros.
    sep_apply (data_at_data_at_ Ews tValue c loc).
    forward_call (Ews, loc, stack_slot gv (t1 - 1), Znth (t1 - 1) stk1, false).
    all: try solve [cancel].
    all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; intro Hx; discriminate Hx].
    cbv iota.
    cell_in.
    sep_apply (up_cellw_inst gv U1 u loc (Znth (t1 - 1) stk1)); auto.
    sep_apply (modus_ponens_wand (data_at Ews tValue (Znth (t1 - 1) stk1) loc) (node gv U1 u 7 (next_of u U1))).
    sep_apply (vmw_unlend gv U1 [] js1 t1 stk1 u 7); auto.
    forward.
    fin_inv U1 js1 t1 stk1.
Qed.
