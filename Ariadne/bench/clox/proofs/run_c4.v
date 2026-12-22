(* body_run, the cases of constants and locals *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* OP_CONSTANT: push(constant) of a constant of the frame's function needs
   push_src None for R = node f (push_res lq = Some (f, 3)), an entailment
   node f |-- cell * (cell -* node f) with the cell's value fixed, which
   does not hold (node f hides the constants); open. *)
Lemma case_0 : run_case 0.
Proof.
  case_start.
Admitted.

(* OP_GET_LOCAL *)
Lemma case_5 : run_case 5.
Proof.
  case_start.
  apply -> seq_assoc.
  rb_open gv U1 js1 t1 stk1 Hne cl pos f bs cap code vals vcap varr.
  destruct (pos <? Zlength bs) eqn:Eb.
  2: { rb_fail gv U1 js1 t1 stk1 v_slot v_value cl pos f bs cap code vals vcap varr. }
  apply Z.ltb_lt in Eb.
  assert (Hsl := byte_range bs pos ltac:(assumption) ltac:(lia)).
  rb_ok gv U1 js1 t1 stk1 v_slot cl pos f bs cap code vals vcap varr.
  remember (Znth pos bs) as sl eqn:Esl.
  destruct (Z.leb (sl + 1) (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  need_ok gv U1 js1 t1 stk1 Hne.
  clear_isptr0. sep_apply (vw_fr0 gv U1 [] js1 t1 stk1 Hne). Intros cl' pos'.
  unfold fr_fields. repeat flatten_sepcon_in_SEP.
  forward.
  sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' t1); auto; try lia.
  forward.
  assert (Hk : value_in U1 (Znth (jtop js1 + sl) stk1))
    by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  assert (Hpk : isptr (stack_slot gv (jtop js1))) by (apply stack_slot_isptr; auto).
  ni_pre.
  forward_call (gv, U1, @nil val, js1, t1, stk1, stack_slot gv (jtop js1 + sl), Ews,
                Znth (jtop js1 + sl) stk1, Some (jtop js1 + sl), @None (val * Z), @nil val, false).
  { entailer!. cbn [firstn Datatypes.length typeof]. f_equal.
    rewrite vh_slot_shift.
    match goal with |- eval_cast _ _ ?p = _ =>
      assert (Hpp : isptr p) by (apply stack_slot_isptr; auto);
      destruct p; try contradiction; reflexivity end. }
  { unfold push_res. cancel. }
  { repeat match goal with |- _ /\ _ => split end;
    try apply push_src_slot; try apply push_frame_same; try (right; reflexivity);
    try (let Hni := fresh in intro Hni; discriminate Hni);
    auto with share; try lia. }
  Intros. ni_post.
  forward.
  fin_inv U1 js1 (t1 + 1) (upd_Znth t1 stk1 (Znth (jtop js1 + sl) stk1)).
Qed.

(* OP_CLOSE_UPVALUE *)
Lemma case_32 : run_case 32.
Proof.
  case_start.
  apply -> seq_assoc.
  destruct (Z.leb 1 (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  need_ok gv U1 js1 t1 stk1 Hne.
  top_out gv U1 js1 t1 stk1. forward. top_in.
  forward_call (gv, U1, @nil val, js1, t1, stk1, t1 - 1).
  { arg_slot. }
  pop_tac gv U1 js1 t1 stk1.
  forward.
  fin_inv U1 js1 (t1 - 1) stk1.
Qed.
