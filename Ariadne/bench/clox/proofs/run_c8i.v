(* body_run, OP_INVOKE and OP_SUPER_INVOKE: as OP_CALL, after the method
   name (readString) *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
Require Import Clox.run_c3b Clox.run_c3e Clox.run_up Clox.run_name.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* after the call: the run continues in the frame on top, or the error *)
Ltac call_tail gv U1 js1 v_value :=
  let b := fresh "b" in
  Intros b; unfold call_post;
  let U' := fresh "U'" in let js' := fresh "js'" in let t' := fresh "t'" in let stk' := fresh "stk'" in
  Intros U' js' t' stk';
  forward_if;
  [ destruct b; [discriminate|];
    match goal with H : js' = [] |- _ => subst js' end;
    try (unfold val_arg; Intros);
    sep_apply (data_at__Tsh_join tValue v_value);
    forward;
    Exists 2 U' t' stk'; entailer!; eapply grows_trans; eauto
  | destruct b; [|discriminate];
    match goal with H : exists l, js' = js1 ++ l |- _ =>
      let l := fresh "l" in destruct H as [l ->] end;
    try (unfold val_arg; Intros);
    let Hn1 := fresh "Hn1" in
    match goal with |- context [vmw _ U' [] (js1 ++ ?l) _ _] =>
    assert (Hn1 : 1 <= Zlength (js1 ++ l)) by
      (destruct js1; [congruence|]; simpl; rewrite Zlength_cons;
       match goal with |- 1 <= Z.succ (Zlength ?x) => pose proof (Zlength_nonneg x) end; lia);
    sep_apply (vw_fc gv U' [] (js1 ++ l) t' stk'); Intros;
    forward; forward;
    rewrite fptr_eq by (auto; lia);
    match goal with |- context [?A -* vmw ?a ?b ?c ?d ?e ?f] =>
      sep_apply (modus_ponens_wand A (vmw a b c d e f)) end;
    forward;
    Exists U' (js1 ++ l) t' stk'; to_blank_all; entailer!;
    repeat match goal with |- _ /\ _ => split end;
    try (eapply grows_trans; eassumption);
    try (let H := fresh in intro H; apply app_eq_nil in H; destruct H; contradiction);
    try apply derives_refl end ].

(* OP_INVOKE *)
Lemma case_29 : run_case 29.
Proof.
  case_start.
  apply -> seq_assoc.
  rs_prefix gv U1 js1 t1 stk1 Hne v_method__1 v_value ov Hov.
  apply -> seq_assoc.
  rb_open gv U1 js1 t1 stk1 Hne cl2 pos2 f2 bs2 cap2 code2 vals2 vcap2 varr2.
  destruct (pos2 <? Zlength bs2) eqn:Eb2.
  2: { rb_fail gv U1 js1 t1 stk1 v_argCount__1 v_value cl2 pos2 f2 bs2 cap2 code2 vals2 vcap2 varr2. }
  apply Z.ltb_lt in Eb2.
  assert (Hsl2 :=byte_range bs2 pos2 ltac:(assumption) ltac:(lia)).
  rb_ok gv U1 js1 t1 stk1 v_argCount__1 cl2 pos2 f2 bs2 cap2 code2 vals2 vcap2 varr2.
  remember (Znth pos2 bs2) as a eqn:Ea.
  destruct (Z.leb (a + 1) (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  need_ok gv U1 js1 t1 stk1 Hne.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  assert_PROP (Forall (fun j => 0 <= j <= jtop js1) js1) as Hjj.
  { sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl' pos' f'. entailer!. }
  forward. forward.
  forward_call (gv, U1, js1, t1, stk1, ov, a).
  { repeat split; try lia; auto.
    eapply Forall_impl; [| exact Hjj]. intros j Hj'. simpl in Hj'. lia. }
  call_tail gv U1 js1 v_value.
Qed.

(* OP_SUPER_INVOKE *)
Lemma case_30 : run_case 30.
Proof.
  case_start.
  apply -> seq_assoc.
  rs_prefix gv U1 js1 t1 stk1 Hne v_method__2 v_value ov Hov.
  apply -> seq_assoc.
  rb_open gv U1 js1 t1 stk1 Hne cl2 pos2 f2 bs2 cap2 code2 vals2 vcap2 varr2.
  destruct (pos2 <? Zlength bs2) eqn:Eb2.
  2: { rb_fail gv U1 js1 t1 stk1 v_argCount__2 v_value cl2 pos2 f2 bs2 cap2 code2 vals2 vcap2 varr2. }
  apply Z.ltb_lt in Eb2.
  assert (Hsl2 :=byte_range bs2 pos2 ltac:(assumption) ltac:(lia)).
  rb_ok gv U1 js1 t1 stk1 v_argCount__2 cl2 pos2 f2 bs2 cap2 code2 vals2 vcap2 varr2.
  remember (Znth pos2 bs2) as a eqn:Ea.
  destruct (Z.leb (a + 2) (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  need_ok gv U1 js1 t1 stk1 Hne.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  assert_PROP (Forall (fun j => 0 <= j <= jtop js1) js1) as Hjj.
  { sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl' pos' f'. entailer!. }
  assert (Hv0 : value_in U1 (Znth (t1 - 1) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  destruct (Znth (t1 - 1) stk1) as [ty0 [b0 [n0 o0]]] eqn:E0.
  destruct Hv0 as [[z0 [-> Hz0]] [Hb0 [Hn0 [Ho0 Hk0]]]].
  destruct (kind_of U1 z0 o0 HU1 Hz0 Hk0) as [k0 [Hk0r Hk0']].
  clear Hk0.
  destruct n0 as [| | | f0 | |]; try contradiction.
  repeat match goal with |- semax _ _ (Ssequence (Ssequence (Sloop _ _) _) _) _ => apply -> seq_assoc end.
  destruct (proj_sumbool (zeq z0 3) && proj_sumbool (zeq k0 1))%bool eqn:S0.
  2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
       peek_tac gv U1 js1 t1 stk1 0. replace (t1 - 1 - 0) with (t1 - 1) by lia.
       sep_apply (vmw_slot_hdr gv U1 js1 t1 stk1 (t1 - 1) o0 k0 ltac:(lia)
                    ltac:(rewrite E0; exact Hk0')).
       Intros nx0. rewrite E0. cbn [fst]. rewrite (if_veq_zeq z0) by lia.
       forward_call (Ews, Ews, stack_slot gv (t1 - 1), z0, b0, Vfloat f0, o0, k0, nx0, 1).
       all: try solve [cancel].
       all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; rep_lia].
       restore_w.
       rewrite S0.
       forward_if; [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ]. }
  eapply semax_dw.
  { peek_tac gv U1 js1 t1 stk1 0. replace (t1 - 1 - 0) with (t1 - 1) by lia.
    sep_apply (vmw_slot_hdr gv U1 js1 t1 stk1 (t1 - 1) o0 k0 ltac:(lia)
                 ltac:(rewrite E0; exact Hk0')).
    Intros nx0. rewrite E0. cbn [fst]. rewrite (if_veq_zeq z0) by lia.
    forward_call (Ews, Ews, stack_slot gv (t1 - 1), z0, b0, Vfloat f0, o0, k0, nx0, 1).
    all: try solve [cancel].
    all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; rep_lia].
    restore_w.
    rewrite S0.
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]. }
  destruct (zeq z0 3) as [Ez0 | ]; [ | simpl in S0; discriminate].
  destruct (zeq k0 1) as [Ek0 | ]; [ | simpl in S0; discriminate].
  subst z0 k0.
  assert (Ho1 : In (o0, 1) U1) by (apply Hk0'; reflexivity).
  assert (Hp0 : isptr o0) by (eapply vh_U_ptr; eauto).
  pop_tac gv U1 js1 t1 stk1.
  cell_out gv U1 js1 (t1 - 1) stk1 (t1 - 1). rewrite E0. forward.
  all: try solve [entailer!; first [apply isptr_is_pointer_or_null; eapply vh_U_ptr; eauto | auto]].
  cell_in.
  forward.
  all: try solve [entailer!; first [apply isptr_is_pointer_or_null; eapply vh_U_ptr; eauto | auto]].
  forward.
  all: try solve [entailer!; first [apply isptr_is_pointer_or_null; eapply vh_U_ptr; eauto | auto]].
  forward.
  all: try solve [entailer!; first [apply isptr_is_pointer_or_null; eapply vh_U_ptr; eauto | auto]].
  forward_call (gv, U1, js1, t1 - 1, stk1, o0, ov, a).
  { repeat split; try lia; auto.
    eapply Forall_impl; [| exact Hjj]. intros j Hj'. simpl in Hj'. lia. }
  call_tail gv U1 js1 v_value.
Qed.
