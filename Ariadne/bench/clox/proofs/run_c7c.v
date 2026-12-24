(* body_run, OP_CLASS and OP_METHOD *)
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

Lemma U_ok_cons : forall U q k, U_ok U -> isptr q -> ~ In q (map fst U) -> 0 <= k <= 7 ->
  U_ok ((q, k) :: U).
Proof.
  intros U q k [Hnd Hf] Hq Hn Hk. split.
  - simpl. constructor; auto.
  - constructor; auto.
Qed.

Lemma Forall_vin_cons : forall U q k stk, Forall (value_in U) stk ->
  Forall (value_in ((q, k) :: U)) stk.
Proof.
  intros. eapply Forall_impl; [| eassumption]. intros v Hv.
  eapply value_in_mono; [| exact Hv]. apply grows_incl, grows_cons.
Qed.

(* OP_CLASS *)
Lemma case_34 : run_case 34.
Proof.
  case_start.
  apply -> seq_assoc.
  rs_prefix gv U1 js1 t1 stk1 Hne v_name__6 v_value ov Hov.
  forward.
  forward_call (gv, U1, @nil val, js1, t1, stk1, ov).
  Intros q. unfold new_post. Intros.
  forward_call (v_value, 3, false, Float.of_int (Int.repr 0), q).
  all: try solve [entailer!].
  assert (Hvq : value_in ((q, 1) :: U1)
                  ((vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q))) : reptype tValue))
    by (apply value_in_obj with 1; [left; reflexivity | auto]).
  assert (HU' : U_ok ((q, 1) :: U1)) by (apply U_ok_cons; auto; lia).
  assert (Hvals' : Forall (value_in ((q, 1) :: U1)) stk1) by (apply Forall_vin_cons; auto).
  push_value gv ((q, 1) :: U1) js1 t1 stk1 v_value
    ((vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q))) : reptype tValue).
  forward.
  fin_inv ((q, 1) :: U1) js1 (t1 + 1)
    (upd_Znth t1 stk1 ((vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q))) : reptype tValue)).
  all: try (apply Forall_upd_Znth; auto).
  all: try (eapply grows_trans; [eassumption | apply grows_cons]).
Qed.

(* isObjType(peek(d), ty), the cell and header out of vmw and back *)
Ltac iot gv U1 js1 t1 stk1 d j E o k Hk z b f ty :=
  peek_tac gv U1 js1 t1 stk1 d; replace (t1 - 1 - d) with j by lia;
  sep_apply (vmw_slot_hdr gv U1 js1 t1 stk1 j o k ltac:(lia) ltac:(rewrite E; exact Hk));
  let nx := fresh "nx" in
  Intros nx; rewrite E; cbn [fst]; rewrite (if_veq_zeq z) by lia;
  forward_call (Ews, Ews, stack_slot gv j, z, b, Vfloat f, o, k, nx, ty);
  [ try solve [cancel] .. | ];
  [ try solve [repeat match goal with |- _ /\ _ => split end; auto with share; rep_lia] .. | ];
  restore_w.

(* OP_METHOD *)
Lemma case_36 : run_case 36.
Proof.
  case_start.
  apply -> seq_assoc.
  rs_prefix gv U1 js1 t1 stk1 Hne v_name__7 v_value ov Hov.
  destruct (Z.leb 2 (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  need_ok gv U1 js1 t1 stk1 Hne.
  assert_PROP (Forall (fun j => 0 <= j <= jtop js1) js1) as Hjj.
  { sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl' pos' f'. entailer!. }
  assert (Hv0 : value_in U1 (Znth (t1 - 1) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  assert (Hv1 : value_in U1 (Znth (t1 - 2) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  destruct (Znth (t1 - 1) stk1) as [ty0 [b0 [n0 o0]]] eqn:E0.
  destruct (Znth (t1 - 2) stk1) as [ty1 [b1 [n1 o1]]] eqn:E1.
  destruct Hv0 as [[z0 [-> Hz0]] [Hb0 [Hn0 [Ho0 Hk0]]]].
  destruct Hv1 as [[z1 [-> Hz1]] [Hb1 [Hn1 [Ho1 Hk1]]]].
  destruct (kind_of U1 z0 o0 HU1 Hz0 Hk0) as [k0 [Hk0r Hk0']].
  destruct (kind_of U1 z1 o1 HU1 Hz1 Hk1) as [k1 [Hk1r Hk1']].
  clear Hk0 Hk1.
  destruct n0 as [| | | f0 | |]; try contradiction.
  destruct n1 as [| | | f1 | |]; try contradiction.
  repeat match goal with |- semax _ _ (Ssequence (Ssequence (Sloop _ _) _) _) _ => apply -> seq_assoc end.
  destruct (proj_sumbool (zeq z0 3) && proj_sumbool (zeq k0 2))%bool eqn:S0.
  2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
       iot gv U1 js1 t1 stk1 0 (t1 - 1) E0 o0 k0 Hk0' z0 b0 f0 2.
       rewrite S0.
       fif; [ bad_br | ].
       forward.
       forward_if; [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ]. }
  destruct (proj_sumbool (zeq z1 3) && proj_sumbool (zeq k1 1))%bool eqn:S1.
  2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
       iot gv U1 js1 t1 stk1 0 (t1 - 1) E0 o0 k0 Hk0' z0 b0 f0 2.
       rewrite S0.
       fif; [ | bad_br ].
       iot gv U1 js1 t1 stk1 1 (t1 - 2) E1 o1 k1 Hk1' z1 b1 f1 1.
       rewrite S1.
       forward.
       forward_if; [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ]. }
  eapply semax_dw.
  { iot gv U1 js1 t1 stk1 0 (t1 - 1) E0 o0 k0 Hk0' z0 b0 f0 2.
    rewrite S0.
    fif; [ | bad_br ].
    iot gv U1 js1 t1 stk1 1 (t1 - 2) E1 o1 k1 Hk1' z1 b1 f1 1.
    rewrite S1.
    forward.
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]. }
  destruct (zeq z0 3) as [Ez0 | ]; [ | simpl in S0; discriminate].
  destruct (zeq k0 2) as [Ek0 | ]; [ | simpl in S0; discriminate].
  destruct (zeq z1 3) as [Ez1 | ]; [ | simpl in S1; discriminate].
  destruct (zeq k1 1) as [Ek1 | ]; [ | simpl in S1; discriminate].
  subst z0 k0 z1 k1.
  forward.
  forward_call (gv, U1, js1, t1, stk1, ov).
  { repeat split; auto; try lia.
    - eapply Forall_impl; [| exact Hjj]. intros j Hj'. simpl in Hj'. lia.
    - exists b0, (Vfloat f0), o0. split; auto.
    - exists b1, (Vfloat f1), o1. split; auto. }
  forward.
  fin_inv U1 js1 (t1 - 1) stk1.
Qed.
