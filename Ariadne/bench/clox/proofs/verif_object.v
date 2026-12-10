Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.

Lemma body_isObjType : semax_body Vprog Gprog f_isObjType isObjType_spec.
Proof.
  start_function.
  forward.
  forward_if (PROP () LOCAL (temp _t'1 (Val.of_bool (zeq t 3 && zeq k ty)))
    SEP (data_at sh tValue (vint t, (b, (f, o))) vp;
         if zeq t 3 then data_at sho tObj (vint k, nx) o else emp)).
  - subst t. simpl.
    forward. forward. forward.
    entailer!.
    simpl.
    destruct (zeq k ty); simpl.
    + subst. rewrite Int.eq_true. reflexivity.
    + rewrite Int.eq_false. reflexivity.
      intro Hc. apply repr_inj_signed in Hc; auto.
  - forward.
    entailer!.
  - forward.
    entailer!.
    destruct (zeq t 3), (zeq k ty); reflexivity.
Qed.
Lemma body_addConstant : semax_body Vprog Gprog f_addConstant addConstant_spec. Proof. Admitted.
Lemma body_allocateString : semax_body Vprog Gprog f_allocateString allocateString_spec. Proof. Admitted.
Lemma body_takeString : semax_body Vprog Gprog f_takeString takeString_spec. Proof. Admitted.
Lemma body_copyString : semax_body Vprog Gprog f_copyString copyString_spec. Proof. Admitted.
Lemma body_printObject : semax_body Vprog Gprog f_printObject printObject_spec. Proof. Admitted.
Lemma body_tableAddAll : semax_body Vprog Gprog f_tableAddAll tableAddAll_spec. Proof. Admitted.
Lemma pv_cstringn_split : forall sh s n p,
  cstringn sh s n p |--
  !! (Zlength s + 1 <= n) &&
  (cstring sh s p *
   data_at sh (tarray tschar (n - (Zlength s + 1))) (Zrepeat Vundef (n - (Zlength s + 1)))
     (field_address0 (tarray tschar n) (SUB (Zlength s + 1)) p)).
Proof.
  intros.
  assert_PROP (Zlength s + 1 <= n).
  { eapply derives_trans; [apply cstringn_local_facts |]. apply prop_derives. lia. }
  unfold cstringn, cstring. Intros.
  rewrite (split2_data_at_Tarray_app (Zlength s + 1) n sh tschar
             (map Vbyte (s ++ [Byte.zero])) (Zrepeat Vundef (n - (Zlength s + 1))))
    by list_solve.
  entailer!.
Qed.

Lemma pv_cstringn_join : forall sh s n p,
  Zlength s + 1 <= n ->
  cstring sh s p *
  data_at sh (tarray tschar (n - (Zlength s + 1))) (Zrepeat Vundef (n - (Zlength s + 1)))
     (field_address0 (tarray tschar n) (SUB (Zlength s + 1)) p)
  |-- data_at_ sh (tarray tschar n) p.
Proof.
  intros. unfold cstring. Intros.
  rewrite <- (split2_data_at_Tarray_app (Zlength s + 1) n sh tschar
             (map Vbyte (s ++ [Byte.zero])) (Zrepeat Vundef (n - (Zlength s + 1))))
    by list_solve.
  apply data_at_data_at_.
Qed.

Lemma pv_tsh_split : forall t p,
  data_at_ Tsh t p = (data_at_ Ews t p * data_at_ (Share.comp Ews) t p)%logic.
Proof.
  intros. unfold data_at_.
  symmetry. apply data_at_share_join.
  apply comp_join_top.
Qed.

Lemma body_printValue : semax_body Vprog Gprog f_printValue printValue_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
