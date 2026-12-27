(* readString and readUpvalue (vm.c), against their local specs. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.


Local Ltac bad :=
  first [ congruence
        | exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end
        | match goal with H : _ = Int.zero |- _ =>
            apply (f_equal Int.unsigned) in H; vm_compute in H; discriminate H end ].

Local Open Scope logic.
Local Ltac fw := forward; try solve [entailer! | entailer!; simpl; rep_lia].

Ltac vp_find tac :=
  first [ tac
        | apply sepcon_valid_pointer1; vp_find tac
        | apply sepcon_valid_pointer2; vp_find tac ].

Definition objs_oc gv U LL os p := objlist_l gv U LL U * open_chain gv U os p.
Lemma objs_fold : forall gv U LL os p,
  objlist_l gv U LL U * open_chain gv U os p |-- objs_oc gv U LL os p.
Proof. intros. apply derives_refl. Qed.

Lemma body_readUpvalue : semax_body Vprog Gprog f_readUpvalue readUpvalue_spec.
Proof.
  start_function.
  match goal with H : code_ok _ _ _ |- _ => pose proof H as Hok; destruct H as [Hpos [Hcap Hb]] end.
  match goal with H : forall i, 0 <= i < n -> _ |- _ => rename H into HR end.
  sep_apply (objs_fold gv U LL os p).
  forward_call (f, v_slot, cl, fn, code, pos, cap, bs, sh, Tsh).
  destruct (pos <? Zlength bs) eqn:E1.
  - apply Z.ltb_lt in E1.
    pose proof (proj1 (Forall_Znth bs _) Hb pos ltac:(lia)) as B. simpl in B.
    apply semax_if_seq. forward_if; [bad |].
    forward.
    { entailer!. simpl. try rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    unfold frame_code. Intros.
    forward. forward. forward.
    destruct (Znth pos bs <? n) eqn:E2.
    + apply Z.ltb_lt in E2.
      apply semax_if_seq. forward_if.
      { exfalso. destruct (zlt (Znth pos bs) n); [discriminate | lia]. }
      rewrite if_false by lia.
      forward. forward. forward.
      forward.
      all: try solve [entailer!; match goal with Hf : Forall is_pointer_or_null _ |- _ =>
        apply (proj1 (Forall_Znth _ _) Hf); lia end].
      match goal with |- semax _ (PROPx _ (LOCALx (temp _t'11 ?x :: _) _)) _ _ =>
        remember x as u eqn:Eu end.
      assert (Hu : u = nullval \/ (u <> nullval /\ (objs_oc gv U LL os p |-- valid_pointer u))).
      { destruct (Val.eq u nullval) as [En|En]; [left; auto | right; split; auto].
        unfold objs_oc. subst u. apply HR; [lia | auto]. }
      forward.
      { entailer!.
        destruct Hu as [Hn | [_ Hv]].
        - rewrite Hn. apply denote_tc_test_eq_split; apply valid_pointer_null.
        - apply denote_tc_test_eq_split; [| apply valid_pointer_null].
          vp_find ltac:(apply Hv). }
      destruct Hu as [Hn | [Hn Hv]].
      * rewrite Hn. forward_if; [| bad].
        forward. unfold frame_code, objs_oc. simpl andb.
        match goal with |- context [Val.eq ?y nullval] =>
          replace y with nullval by (rewrite <- Hn; reflexivity) end.
        entailer!. rewrite if_false by lia. cancel.
      * forward_if.
        { exfalso.
          assert (Hp : is_pointer_or_null u).
          { rewrite Eu. match goal with Hf : Forall is_pointer_or_null _ |- _ =>
              apply (proj1 (Forall_Znth _ _) Hf); lia end. }
          match goal with H6 : typed_true _ _ |- _ => revert H6 end.
          clear Eu Hv.
          destruct u; try contradiction; simpl in Hp |- *.
          - subst. exfalso. apply Hn. reflexivity.
          - unfold typed_true. simpl. discriminate. }
        forward. forward. forward. forward. forward. forward.
        unfold frame_code, objs_oc. simpl andb.
        match goal with |- context [Val.eq ?y nullval] =>
          destruct (Val.eq y nullval) as [Ey|Ey];
          [exfalso; apply Hn; rewrite <- Ey; reflexivity |] end.
        entailer!. rewrite if_false by lia. entailer!.
    + apply Z.ltb_ge in E2.
      apply semax_if_seq. forward_if;
        [ | exfalso; destruct (zlt (Znth pos bs) n); [lia | discriminate] ].
      forward. forward_if; [| bad].
      forward. unfold frame_code, objs_oc. simpl andb. entailer!.
  - apply semax_if_seq. forward_if; [| bad].
    forward. apply semax_if_seq. forward_if; [| bad].
    forward. forward_if; [| bad].
    forward. unfold objs_oc. simpl andb. entailer!.
Qed.
