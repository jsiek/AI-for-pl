(* body_run, OP_ADD *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma vint3 : forall z, 0 <= z <= 3 -> vint z = vint 3 -> z = 3.
Proof.
  intros z Hz X. apply Vint_inj in X. apply (f_equal Int.unsigned) in X.
  rewrite !Int.unsigned_repr in X by rep_lia. lia.
Qed.

(* the kind of a value's object (any kind in 0..7 if it is no object) *)
Lemma kind_of : forall U z o, U_ok U -> 0 <= z <= 3 ->
  (vint z = vint 3 -> exists k, In (o, k) U) ->
  exists k, 0 <= k <= 7 /\ (vint z = vint 3 -> In (o, k) U).
Proof.
  intros U z o [_ HU] Hz H.
  destruct (zeq z 3) as [-> | N].
  - destruct (H eq_refl) as [k Hk]. exists k. split; auto.
    rewrite Forall_forall in HU. apply (HU _ Hk).
  - exists 0. split; [lia|]. intro X. apply vint3 in X; auto. lia.
Qed.

(* the number part of OP_ADD: both numbers, else "Operands must be two
   numbers or two strings." *)
Ltac add_num gv U1 js1 t1 stk1 v_value E0 E1 z0 z1 Hz0 Hz1 f0 f1 :=
  peek_tac gv U1 js1 t1 stk1 0; replace (t1 - 1 - 0) with (t1 - 1) by lia;
  cell_out gv U1 js1 t1 stk1 (t1 - 1); rewrite E0; forward; cell_in;
  let Hz0' := fresh "Hz0'" in let Hz1' := fresh "Hz1'" in
  destruct (Z.eq_dec z0 2) as [ -> | Hz0' ];
  [ fif;
    [ peek_tac gv U1 js1 t1 stk1 1; replace (t1 - 1 - 1) with (t1 - 2) by lia;
      cell_out gv U1 js1 t1 stk1 (t1 - 2); rewrite E1; forward; cell_in;
      forward;
      destruct (Z.eq_dec z1 2) as [ -> | Hz1' ];
      [ fif;
        [ pop_tac gv U1 js1 t1 stk1;
          cell_out gv U1 js1 (t1 - 1) stk1 (t1 - 1); rewrite E0; forward; cell_in;
          pop_tac gv U1 js1 (t1 - 1) stk1; replace (t1 - 1 - 1) with (t1 - 2) by lia;
          cell_out gv U1 js1 (t1 - 2) stk1 (t1 - 2); rewrite E1; forward; cell_in;
          forward_call (v_value, 2, false, Float.add f1 f0, nullval);
          [ try solve [entailer!] .. | ];
          push_value gv U1 js1 (t1 - 2) stk1 v_value
            ((vint 2, (Val.of_bool false, (Vfloat (Float.add f1 f0), nullval))) : reptype tValue);
          forward;
          fin_inv U1 js1 (t1 - 2 + 1) (upd_Znth (t1 - 2) stk1
            ((vint 2, (Val.of_bool false, (Vfloat (Float.add f1 f0), nullval))) : reptype tValue))
        | bad_br ]
      | fif;
        [ destruct (Hty4' z1 Hz1) as [ -> | [ -> | [ -> | -> ]]]; try lia; bad_br
        | rt_lit gv U1 js1 t1 stk1 ___stringlit_98 v_value ] ]
    | bad_br ]
  | fif;
    [ destruct (Hty4' z0 Hz0) as [ -> | [ -> | [ -> | -> ]]]; try lia; bad_br
    | forward; fif; [ bad_br | rt_lit gv U1 js1 t1 stk1 ___stringlit_98 v_value ] ] ].

(* OP_ADD: two strings (isObjType on both, from the slot and the header
   out of vmw) are concatenated; else two numbers are added *)
Lemma case_18 : run_case 18.
Proof.
  case_start.
  apply -> seq_assoc.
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
  (* isObjType(peek(0), OBJ_STRING) *)
  peek_tac gv U1 js1 t1 stk1 0. replace (t1 - 1 - 0) with (t1 - 1) by lia.
  sep_apply (vmw_slot_hdr gv U1 js1 t1 stk1 (t1 - 1) o0 k0 ltac:(lia)
               ltac:(rewrite E0; exact Hk0')).
  Intros nx0. rewrite E0. cbn [fst]. rewrite (if_veq_zeq z0) by lia.
  forward_call (Ews, Ews, stack_slot gv (t1 - 1), z0, b0, Vfloat f0, o0, k0, nx0, 6).
  all: try solve [cancel].
  all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; rep_lia].
  restore_w.
  destruct (proj_sumbool (zeq z0 3) && proj_sumbool (zeq k0 6))%bool eqn:S0.
  - fif; [ | bad_br ].
    (* isObjType(peek(1), OBJ_STRING) *)
    peek_tac gv U1 js1 t1 stk1 1. replace (t1 - 1 - 1) with (t1 - 2) by lia.
    sep_apply (vmw_slot_hdr gv U1 js1 t1 stk1 (t1 - 2) o1 k1 ltac:(lia)
                 ltac:(rewrite E1; exact Hk1')).
    Intros nx1. rewrite E1. cbn [fst]. rewrite (if_veq_zeq z1) by lia.
    forward_call (Ews, Ews, stack_slot gv (t1 - 2), z1, b1, Vfloat f1, o1, k1, nx1, 6).
    all: try solve [cancel].
    all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; rep_lia].
    restore_w.
    forward.
    destruct (proj_sumbool (zeq z1 3) && proj_sumbool (zeq k1 6))%bool eqn:S1.
    + fif; [ | bad_br ].
      destruct (zeq z0 3) as [Ez0 | ]; [ | simpl in S0; discriminate].
      destruct (zeq k0 6) as [Ek0 | ]; [ | simpl in S0; discriminate].
      destruct (zeq z1 3) as [Ez1 | ]; [ | simpl in S1; discriminate].
      destruct (zeq k1 6) as [Ek1 | ]; [ | simpl in S1; discriminate].
      subst z0 k0 z1 k1.
      forward_call (gv, U1, js1, t1, stk1).
      { repeat split; try lia.
        - eapply Forall_impl; [| exact Hjj]. intros j Hj'. simpl in Hj'. lia.
        - exists b0, (Vfloat f0), o0. split; auto.
        - exists b1, (Vfloat f1), o1. split; auto. }
      Intros vret. destruct vret as [[r U'] stk']. cbn [fst snd] in *.
      destruct r.
      * forward_if; [ bad_br | ].
        forward.
        Exists U' js1 (t1 - 1) stk'. to_blank_all. entailer!.
        eapply grows_trans; eauto.
      * forward_if; [ | bad_br ].
        sep_apply (data_at__Tsh_join tValue v_value).
        forward.
        Exists 2 U' 0 stk'. entailer!. eapply grows_trans; eauto.
    + fif; [ bad_br | ].
      add_num gv U1 js1 t1 stk1 v_value E0 E1 z0 z1 Hz0 Hz1 f0 f1.
  - fif; [ bad_br | ].
    forward.
    fif; [ bad_br | ].
    add_num gv U1 js1 t1 stk1 v_value E0 E1 z0 z1 Hz0 Hz1 f0 f1.
Qed.
