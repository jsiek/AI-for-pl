(* body_run, the cases of calls and returns *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* OP_CALL *)
Lemma case_28 : run_case 28.
Proof.
  case_start.
  apply -> seq_assoc.
  rb_open gv U1 js1 t1 stk1 Hne cl pos f bs cap code vals vcap varr.
  destruct (pos <? Zlength bs) eqn:Eb.
  2: { rb_fail gv U1 js1 t1 stk1 v_argCount v_value cl pos f bs cap code vals vcap varr. }
  apply Z.ltb_lt in Eb.
  assert (Hsl := byte_range bs pos ltac:(assumption) ltac:(lia)).
  rb_ok gv U1 js1 t1 stk1 v_argCount cl pos f bs cap code vals vcap varr.
  remember (Znth pos bs) as a eqn:Ea.
  destruct (Z.leb (a + 1) (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  need_ok gv U1 js1 t1 stk1 Hne.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  assert_PROP (Forall (fun j => 0 <= j <= jtop js1) js1) as Hjj.
  { sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl' pos' f'. entailer!. }
  forward.
  peek_tac gv U1 js1 t1 stk1 a.
  forward.
  forward_call (gv, U1, js1, t1, stk1, a, stack_slot gv (t1 - 1 - a), Ews, Some (t1 - a - 1)).
  { unfold val_arg. replace (t1 - 1 - a) with (t1 - a - 1) by lia. entailer!. }
  { repeat match goal with |- _ /\ _ => split end; try lia; auto with share.
    eapply Forall_impl; [| exact Hjj]. intros j Hj'. simpl in Hj'. lia. }
  Intros b. unfold call_post. Intros U' js' t' stk'.
  forward_if.
  - destruct b; [discriminate|].
    match goal with H : js' = [] |- _ => subst js' end.
    unfold val_arg. Intros.
    sep_apply (data_at__Tsh_join tValue v_value).
    forward.
    Exists 2 U' t' stk'. entailer!. eapply grows_trans; eauto.
  - destruct b; [|discriminate].
    match goal with H : exists l, js' = js1 ++ l |- _ => destruct H as [l ->] end.
    unfold val_arg. Intros.
    assert (Hn1 : 1 <= Zlength (js1 ++ l)).
    { destruct js1; [congruence|]. simpl. rewrite Zlength_cons. pose proof (Zlength_nonneg (js1 ++ l)). lia. }
    sep_apply (vw_fc gv U' [] (js1 ++ l) t' stk'). Intros.
    forward. forward.
    rewrite fptr_eq by (auto; lia).
    match goal with |- context [?A -* vmw ?a ?b ?c ?d ?e ?f] =>
      sep_apply (modus_ponens_wand A (vmw a b c d e f)) end.
    forward.
    Exists U' (js1 ++ l) t' stk'. to_blank_all. entailer!.
    all: repeat match goal with |- _ /\ _ => split end.
    all: try (eapply grows_trans; eassumption).
    all: try (let H := fresh in intro H; apply app_eq_nil in H; destruct H; contradiction).
    all: try apply derives_refl.
Qed.

Lemma case_29 : run_case 29.
Proof.
  case_start.
Admitted.

Lemma case_30 : run_case 30.
Proof.
  case_start.
Admitted.

(* OP_RETURN: run_c8b.v *)
