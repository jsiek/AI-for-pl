(* body_run, OP_SET_LOCAL *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* OP_SET_LOCAL: copyValue(&frame->slots[slot], peek(0)); the two cells
   are one (al = true) or two distinct stack cells *)
Lemma case_6 : run_case 6.
Proof.
  case_start.
  apply -> seq_assoc.
  rb_open gv U1 js1 t1 stk1 Hne cl pos f bs cap code vals vcap varr.
  destruct (pos <? Zlength bs) eqn:Eb.
  2: { rb_fail gv U1 js1 t1 stk1 v_slot__1 v_value cl pos f bs cap code vals vcap varr. }
  apply Z.ltb_lt in Eb.
  assert (Hsl := byte_range bs pos ltac:(assumption) ltac:(lia)).
  rb_ok gv U1 js1 t1 stk1 v_slot__1 cl pos f bs cap code vals vcap varr.
  remember (Znth pos bs) as sl eqn:Esl.
  destruct (Z.leb (sl + 1) (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  need_ok gv U1 js1 t1 stk1 Hne.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  peek_tac gv U1 js1 t1 stk1 0. replace (t1 - 1 - 0) with (t1 - 1) by lia.
  clear_isptr0. sep_apply (vw_fr0 gv U1 [] js1 t1 stk1 Hne). Intros cl' pos'.
  unfold fr_fields. repeat flatten_sepcon_in_SEP.
  forward.
  sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' t1); auto; try lia.
  assert (Hk : value_in U1 (Znth (t1 - 1) stk1))
    by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  assert (Hok : value_ok (Znth (t1 - 1) stk1)) by (apply vh_value_in_ok with U1; auto).
  forward.
  destruct (Z.eq_dec (jtop js1 + sl) (t1 - 1)) as [Eq | Neq].
  - cell_out gv U1 js1 t1 stk1 (t1 - 1).
    forward_call (Ews, stack_slot gv (t1 - 1), stack_slot gv (t1 - 1), Znth (t1 - 1) stk1, true).
    all: try (apply stack_slot_isptr; auto).
    { entailer!. cbn [firstn Datatypes.length typeof]. repeat f_equal.
      all: try rewrite <- Eq; try apply arg_add_u; auto; try rep_lia.
      all: try ecast. all: try (apply stack_slot_isptr; auto). }
    all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; intros; split; auto].
    simpl. cell_in. forward.
    fin_inv U1 js1 t1 stk1.
  - sep_apply (vmw_cell2 gv U1 [] js1 t1 stk1 (jtop js1 + sl) (t1 - 1) (Znth (t1 - 1) stk1)
                 ltac:(rep_lia) ltac:(rep_lia) Neq Hk).
    sep_apply (data_at_data_at_ Ews tValue (Znth (jtop js1 + sl) stk1) (stack_slot gv (jtop js1 + sl))).
    forward_call (Ews, stack_slot gv (jtop js1 + sl), stack_slot gv (t1 - 1), Znth (t1 - 1) stk1, false).
    all: try (apply stack_slot_isptr; auto).
    { entailer!. cbn [firstn Datatypes.length typeof]. repeat f_equal.
      all: try apply arg_add_u; auto; try rep_lia.
      all: try ecast. all: try (apply stack_slot_isptr; auto). }
    all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; intro Hx; discriminate Hx].
    all: try solve [cancel].
    cbv iota.
    match goal with |- context [?A -* vmw ?a ?b ?c ?d ?e ?f] =>
      sep_apply (modus_ponens_wand A (vmw a b c d e f)) end.
    forward.
    fin_inv U1 js1 t1 (upd_Znth (jtop js1 + sl) stk1 (Znth (t1 - 1) stk1)).
Qed.
