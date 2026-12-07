Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.

Lemma char_at_zero : forall s j, ~ In Byte.zero s -> 0 <= j <= Zlength s ->
  (char_at s j = Byte.zero <-> j = Zlength s).
Proof.
  intros s j Hn Hj. unfold char_at. split; intro E.
  - destruct (zlt j (Zlength s)); [|lia].
    rewrite app_Znth1 in E by lia. exfalso. apply Hn. rewrite <- E. apply Znth_In. lia.
  - subst. rewrite app_Znth2 by lia. rewrite Z.sub_diag. reflexivity.
Qed.

Lemma byte_signed_inj_zero : forall b : byte,
  Int.repr (Byte.signed b) = Int.zero -> b = Byte.zero.
Proof.
  intros b E.
  pose proof (Byte.signed_range b).
  apply (f_equal Int.signed) in E.
  rewrite Int.signed_repr in E by (unfold Byte.min_signed, Byte.max_signed in *; simpl in *; rep_lia).
  rewrite <- (Byte.repr_signed b), E. reflexivity.
Qed.

Lemma body_initScanner : semax_body Vprog Gprog f_initScanner initScanner_spec.
Proof.
  start_function.
  forward. forward. forward.
  unfold scanner_at. destruct src; try contradiction.
  rewrite !offset_val_zero_Vptr. entailer!.
Qed.

Lemma body_isAtEnd : semax_body Vprog Gprog f_isAtEnd isAtEnd_spec.
Proof.
  start_function.
  unfold scanner_at, cstring, scanner_ok in *. Intros.
  forward.
  assert_PROP (offset_val j base = field_address (tarray tschar (Zlength s + 1)) [ArraySubsc j] base).
  { entailer!. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
  forward.
  forward.
  apply prop_right.
  assert (Hj : 0 <= j <= Zlength s) by lia.
  change (Znth j (s ++ [Byte.zero])) with (char_at s j).
  remember (char_at s j) as c eqn:Hc.
  destruct (Z.eqb_spec j (Zlength s)) as [E|E].
  + assert (C : c = Byte.zero) by (subst c; apply char_at_zero; auto).
    rewrite C. reflexivity.
  + assert (C : c <> Byte.zero) by (subst c; rewrite char_at_zero; auto).
    unfold Vbyte. simpl.
    destruct (Int.eq (Int.repr (Byte.signed c)) (Int.repr 0)) eqn:EQ; [exfalso|reflexivity].
    apply int_eq_e in EQ. apply C. apply byte_signed_inj_zero. exact EQ.
Qed.

Lemma body_scanAdvance : semax_body Vprog Gprog f_scanAdvance scanAdvance_spec.
Proof.
  start_function.
  unfold scanner_at, cstring, scanner_ok in *. Intros.
  forward. forward. forward.
  assert_PROP (isptr base) by entailer!.
  assert (Hp : forall k, isptr (offset_val k base)) by (intros; destruct base; try contradiction; simpl; auto).
  rewrite (sem_add_pi_ptr_special tschar (offset_val j base) 1 Signed);
    [ | reflexivity | auto | rep_lia ].
  simpl force_val. rewrite offset_offset_val.
  replace (j + sizeof tschar * 1) with (j + 1) by (simpl; lia).
  assert_PROP (force_val (sem_add_ptr_int tschar Signed (offset_val (j+1) base)
                 (Vint (Int.neg (Int.repr 1)))) =
               field_address (tarray tschar (Zlength s + 1)) [ArraySubsc j] base).
  { entailer!.
    rewrite field_address_offset by auto with field_compatible.
    destruct base; try contradiction. simpl.
    unfold sem_add_ptr_int. simpl. f_equal.
    do 2 f_equal. lia. }
  forward.
  forward.
  rewrite app_Znth1 by lia.
  entailer!.
Qed.

Lemma char_addr : forall n k base,
  field_compatible (tarray tschar (n+1)) [] base -> 0 <= k <= n ->
  offset_val k base = field_address (tarray tschar (n+1)) [ArraySubsc k] base.
Proof.
  intros. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia.
Qed.

Lemma body_scanPeek : semax_body Vprog Gprog f_scanPeek scanPeek_spec.
Proof.
  start_function.
  unfold scanner_at, cstring, scanner_ok in *. Intros.
  forward.
  assert_PROP (offset_val j base = field_address (tarray tschar (Zlength s + 1)) [ArraySubsc j] base).
  { entailer!. apply char_addr; auto; lia. }
  forward.
  forward.
Qed.

Ltac dead_br := exfalso; first
  [ congruence
  | match goal with H : typed_true _ _ |- _ =>
      unfold typed_true in H; simpl in H; solve [inv H | discriminate H] end
  | match goal with H : typed_false _ _ |- _ =>
      unfold typed_false in H; simpl in H; solve [inv H | discriminate H] end
  | match goal with H : _ |- _ => solve [inv H | discriminate H] end ].

Lemma body_peekNext : semax_body Vprog Gprog f_peekNext peekNext_spec.
Proof.
  start_function.
  forward_call (gv, sh, s, base, i, j, line).
  unfold scanner_ok in *.
  destruct (Z.eqb_spec j (Zlength s)) as [E|E].
  - forward_if. { forward. } { dead_br. }
  - forward_if. { dead_br. }
    unfold scanner_at, cstring in *. Intros.
    forward.
    assert_PROP (isptr base) by entailer!.
    assert_PROP (force_val (sem_add_ptr_int tschar Signed (offset_val j base) (vint 1)) =
               field_address (tarray tschar (Zlength s + 1)) [ArraySubsc (j+1)] base).
    { entailer!.
      rewrite field_address_offset by auto with field_compatible.
      destruct base; try contradiction. simpl.
      unfold sem_add_ptr_int. simpl. f_equal.
      do 2 f_equal. lia. }
    forward.
    forward.
Qed.

Lemma body_scanMatch : semax_body Vprog Gprog f_scanMatch scanMatch_spec.
Proof.
  start_function.
  forward_call (gv, sh, s, base, i, j, line).
  unfold scanner_ok in *.
  destruct (Z.eqb_spec j (Zlength s)) as [E|E].
  - forward_if. { forward. Exists false. entailer!. } { dead_br. }
  - forward_if. { dead_br. }
    unfold scanner_at, cstring in *. Intros.
    forward.
    assert_PROP (offset_val j base = field_address (tarray tschar (Zlength s + 1)) [ArraySubsc j] base).
    { entailer!. apply char_addr; auto; lia. }
    forward.
    forward_if.
    + forward. Exists false. entailer!.
    + forward. forward.
      assert_PROP (isptr base) by entailer!.
      assert (Hp : forall k, isptr (offset_val k base)) by (intros; destruct base; try contradiction; simpl; auto).
      rewrite (sem_add_pi_ptr_special tschar (offset_val j base) 1 Signed);
        [ | reflexivity | auto | rep_lia ].
      simpl force_val. rewrite offset_offset_val.
      replace (j + sizeof tschar * 1) with (j + 1) by (simpl; lia).
      forward. Exists true. entailer!.
Qed.

Lemma sub_pp_char : forall base i j, isptr base -> 0 <= i <= j -> j - i <= Int.max_signed ->
  force_val (sem_cast_i2i I32 Signed (force_val (sem_cast_l2i I32 Signed
    (force_val (sem_sub_pp tschar (offset_val j base) (offset_val i base)))))) = vint (j - i).
Proof.
  intros base i j Hb Hij Hm. destruct base; try contradiction.
  unfold sem_sub_pp. simpl. rewrite if_true by auto. simpl.
  rewrite (Ptrofs.add_commut i0), (Ptrofs.add_commut i0), Ptrofs.sub_shifted, ptrofs_sub_repr.
  assert (D : forall x, Ptrofs.divs x (Ptrofs.repr 1) = x).
  { intros x. unfold Ptrofs.divs. rewrite (Ptrofs.signed_repr 1) by rep_lia.
    rewrite Z.quot_1_r. apply Ptrofs.repr_signed. }
  rewrite D. rewrite Ptrofs.unsigned_repr by rep_lia.
  rewrite Int64.Z_mod_modulus_eq, Z.mod_small by rep_lia. reflexivity.
Qed.

Lemma body_makeToken : semax_body Vprog Gprog f_makeToken makeToken_spec.
Proof.
  start_function.
  unfold scanner_at, scanner_ok in *. Intros.
  forward. forward. forward. forward. forward.
  unfold cstring. Intros.
  assert_PROP (isptr base) by entailer!.
  forward.
  { entailer!. destruct base; try contradiction. simpl. apply prop_right.
    destruct (peq b b); [reflexivity | congruence]. }
  rewrite sub_pp_char by (auto; lia).
  forward. forward.
  entailer!.
  unfold cstring. entailer!.
Qed.

Lemma body_errorToken : semax_body Vprog Gprog f_errorToken errorToken_spec.
Proof.
  start_function.
  unfold scanner_at in *.
  forward.
  forward.
  forward_call (shm, m, mp).
  forward. forward. forward.
  entailer!.
  rewrite Int64.Z_mod_modulus_eq, Z.mod_small by (pose proof (Zlength_nonneg m); rep_lia).
  auto.
Qed.

Lemma body_copyToken : semax_body Vprog Gprog f_copyToken copyToken_spec.
Proof.
  start_function.
  destruct t as [ty [st [len ln]]]. destruct H as [? [? [? ?]]].
  forward. forward. forward. forward. forward. forward. forward. forward.
  entailer!.
Qed.

Ltac bsolve := entailer!; repeat match goal with
  | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
  | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  | |- context [zlt ?a ?b] => destruct (zlt a b)
  | |- context [zeq ?a ?b] => destruct (zeq a b)
  end; simpl; auto; try lia.

Lemma body_isDigit : semax_body Vprog Gprog f_isDigit isDigit_spec.
Proof.
  start_function.
  forward_if (PROP () LOCAL (temp _t'1 (Val.of_bool (digitb c)); temp _c (Vbyte c)) SEP ()).
  - forward. unfold digitb. bsolve.
  - forward. unfold digitb. bsolve.
  - forward. entailer!. destruct (digitb c); reflexivity.
Qed.

Lemma body_isAlpha : semax_body Vprog Gprog f_isAlpha isAlpha_spec.
Proof.
  start_function.
  forward_if (PROP () LOCAL (temp _t'1 (Val.of_bool (andb (97 <=? Byte.signed c) (Byte.signed c <=? 122)));
                             temp _c (Vbyte c)) SEP ()).
  - forward. bsolve.
  - forward. bsolve.
  - destruct (andb (97 <=? Byte.signed c) (Byte.signed c <=? 122)) eqn:B1.
    + forward_if (PROP () LOCAL (temp _t'2 (Val.of_bool true); temp _c (Vbyte c)) SEP ()).
      * forward. entailer!.
      * dead_br.
      * forward_if (PROP () LOCAL (temp _t'3 (Val.of_bool true); temp _c (Vbyte c)) SEP ()).
        -- forward. entailer!.
        -- dead_br.
        -- forward. entailer!. unfold alphab. rewrite B1. reflexivity.
    + forward_if (PROP () LOCAL (temp _t'2 (Val.of_bool (andb (65 <=? Byte.signed c) (Byte.signed c <=? 90)));
                                 temp _c (Vbyte c)) SEP ()).
      * dead_br.
      * forward_if.
        -- forward. forward. bsolve.
        -- forward. bsolve.
      * destruct (andb (65 <=? Byte.signed c) (Byte.signed c <=? 90)) eqn:B2.
        -- forward_if (PROP () LOCAL (temp _t'3 (Val.of_bool true); temp _c (Vbyte c)) SEP ()).
           ++ forward. entailer!.
           ++ dead_br.
           ++ forward. entailer!. unfold alphab. rewrite B1, B2. reflexivity.
        -- forward_if (PROP () LOCAL (temp _t'3 (Val.of_bool (Byte.signed c =? 95)); temp _c (Vbyte c)) SEP ()).
           ++ dead_br.
           ++ forward. bsolve.
              ** rewrite e. reflexivity.
              ** rewrite Int.eq_false; [reflexivity|]. intro E'. apply n.
                 pose proof (Byte.signed_range c).
                 apply repr_inj_signed in E'; auto;
                 unfold repable_signed, Byte.min_signed, Byte.max_signed in *; simpl in *; rep_lia.
           ++ forward. entailer!. unfold alphab. rewrite B1, B2. simpl.
              destruct (Byte.signed c =? 95); reflexivity.
Qed.

Lemma nz_lt : forall s j k, ~ In Byte.zero s -> 0 <= j <= Zlength s ->
  Byte.signed (char_at s j) = k -> k <> 0 -> j < Zlength s.
Proof.
  intros s j k Hn Hj E K.
  destruct (zeq j (Zlength s)) as [Z|Z]; [|lia].
  exfalso. assert (C : char_at s j = Byte.zero) by (apply char_at_zero; auto).
  rewrite C in E. apply K. rewrite <- E. reflexivity.
Qed.

Lemma body_skipWhitespace : semax_body Vprog Gprog f_skipWhitespace skipWhitespace_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  forward_loop (EX j1 : Z, EX l1 : Z,
    PROP (scanner_ok s i j1 l1; j <= j1) LOCAL (gvars gv)
    SEP (scanner_at gv base i j1 l1; cstring sh s base)).
  { Exists j line. entailer!. }
  Intros j1 l1.
  forward_call (gv, sh, s, base, i, j1, l1).
  forward_if (EX j1 : Z, EX l1 : Z,
    PROP (scanner_ok s i j1 l1; j <= j1) LOCAL (gvars gv)
    SEP (scanner_at gv base i j1 l1; cstring sh s base)).
  - assert (Hlt : j1 < Zlength s) by (eapply nz_lt; [eauto | unfold scanner_ok in *; lia | exact E | lia]).
    forward_call (gv, sh, s, base, i, j1, l1).
    { unfold scanner_ok in *. repeat split; auto; lia. }
    forward.
    Exists (j1 + 1) l1. unfold scanner_ok in *. entailer!.
  - assert (Hlt : j1 < Zlength s) by (eapply nz_lt; [eauto | unfold scanner_ok in *; lia | exact E | lia]).
    forward_call (gv, sh, s, base, i, j1, l1).
    { unfold scanner_ok in *. repeat split; auto; lia. }
    forward.
    Exists (j1 + 1) l1. unfold scanner_ok in *. entailer!.
  - assert (Hlt : j1 < Zlength s) by (eapply nz_lt; [eauto | unfold scanner_ok in *; lia | exact E | lia]).
    forward_call (gv, sh, s, base, i, j1, l1).
    { unfold scanner_ok in *. repeat split; auto; lia. }
    forward.
    Exists (j1 + 1) l1. unfold scanner_ok in *. entailer!.
  - assert (Hlt : j1 < Zlength s) by (eapply nz_lt; [eauto | unfold scanner_ok in *; lia | exact E | lia]).
    repeat match goal with H : scanner_ok _ _ _ _ |- _ => unfold scanner_ok in H end.
    unfold scanner_at.
    forward. forward.
    replace_SEP 0 (scanner_at gv base i j1 (l1 + 1)).
    { unfold scanner_at. entailer!. }
    forward_call (gv, sh, s, base, i, j1, l1 + 1).
    forward.
    Exists (j1 + 1) (l1 + 1). unfold scanner_ok in *. entailer!.
  - forward_call (gv, sh, s, base, i, j1, l1).
    forward_if (EX j2 : Z,
      PROP (scanner_ok s i j2 l1; j <= j2) LOCAL (gvars gv)
      SEP (scanner_at gv base i j2 l1; cstring sh s base)).
    + forward_loop (EX j2 : Z,
        PROP (scanner_ok s i j2 l1; j <= j2) LOCAL (gvars gv)
        SEP (scanner_at gv base i j2 l1; cstring sh s base))
       break: (EX j2 : Z,
        PROP (scanner_ok s i j2 l1; j <= j2) LOCAL (gvars gv)
        SEP (scanner_at gv base i j2 l1; cstring sh s base)).
      { Exists j1. entailer!. }
      Intros j2.
      forward_call (gv, sh, s, base, i, j2, l1).
      forward_if (EX b : bool,
        PROP (b = true -> j2 < Zlength s) LOCAL (temp _t'3 (Val.of_bool b); gvars gv)
        SEP (scanner_at gv base i j2 l1; cstring sh s base)).
      * forward_call (gv, sh, s, base, i, j2, l1).
        forward.
        Exists (negb (j2 =? Zlength s)). entailer!.
        destruct (Z.eqb_spec j2 (Zlength s)); simpl.
        -- split; [discriminate | reflexivity].
        -- unfold scanner_ok in *. split; [intros; lia | reflexivity].
      * forward. Exists false. entailer!.
      * Intros b.
        forward_if (PROP (j2 < Zlength s) LOCAL (gvars gv)
          SEP (scanner_at gv base i j2 l1; cstring sh s base)).
        -- forward. entailer!. destruct b; [auto | dead_br].
        -- forward. Exists j2. entailer!.
        -- Intros.
           forward_call (gv, sh, s, base, i, j2, l1).
           { unfold scanner_ok in *. repeat split; auto; lia. }
           Exists (j2 + 1). unfold scanner_ok in *. entailer!.
    + forward. Exists j1 l1. entailer!.
    + Intros j2. forward. Exists j2 l1. entailer!.
  - forward. Exists j1 l1. entailer!.
Qed.

Lemma sub_pp_long : forall base i j, isptr base -> 0 <= i <= j -> j - i <= Int.max_signed ->
  force_val (sem_sub_pp tschar (offset_val j base) (offset_val i base)) = Vlong (Int64.repr (j - i)).
Proof.
  intros base i j Hb Hij Hm. destruct base; try contradiction.
  unfold sem_sub_pp. simpl. rewrite if_true by auto. simpl.
  rewrite (Ptrofs.add_commut i0), (Ptrofs.add_commut i0), Ptrofs.sub_shifted, ptrofs_sub_repr.
  assert (D : forall x, Ptrofs.divs x (Ptrofs.repr 1) = x).
  { intros x. unfold Ptrofs.divs. rewrite (Ptrofs.signed_repr 1) by rep_lia.
    rewrite Z.quot_1_r. apply Ptrofs.repr_signed. }
  rewrite D. unfold Vptrofs, Ptrofs.to_int64. simpl.
  rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma eq_long_tt : forall a b c,
  0 <= a <= Int.max_signed -> 0 <= b <= 8 -> 0 <= c <= 8 ->
  typed_true tint
      match
        both_long (fun n1 n2 : int64 => Some (bool2val (Int64.eq n1 n2)))
          sem_cast_pointer (sem_cast_i2l Signed) (Vlong (Int64.repr a))
          (Vint (Int.add (Int.repr b) (Int.repr c)))
      with
      | Some v' => v'
      | None => Vundef
      end -> a = b + c.
Proof.
  intros a b c Ha Hb Hc HT.
  rewrite add_repr in HT.
  unfold both_long, sem_cast_pointer, sem_cast_i2l, cast_int_long in HT.
  cbv iota beta in HT.
  rewrite Int.signed_repr in HT by rep_lia.
  unfold typed_true, strict_bool_val, bool2val in HT.
  destruct (Int64.eq (Int64.repr a) (Int64.repr (b + c))) eqn:EQ; [|discriminate HT].
  apply Int64.same_if_eq in EQ. apply (f_equal Int64.signed) in EQ.
  rewrite !Int64.signed_repr in EQ by rep_lia. exact EQ.
Qed.

Ltac tc_peq := try apply prop_right;
  match goal with |- context [peq ?b ?b] => destruct (peq b b); simpl; auto; congruence end.

Lemma body_checkKeyword : semax_body Vprog Gprog f_checkKeyword checkKeyword_spec.
Proof.
  start_function.
  unfold scanner_at, scanner_ok in *.
  forward. forward.
  unfold cstring. Intros.
  assert_PROP (isptr base) by entailer!.
  forward_if (EX b : bool, PROP () LOCAL (temp _t'1 (Val.of_bool b); temp _type (vint ty); gvars gv)
    SEP (data_at Ews tScanner (offset_val i base, (offset_val j base, vint line)) (gv _scanner);
         data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) base;
         data_at shk (tarray tschar (Zlength kw + 1)) (map Vbyte (kw ++ [Byte.zero])) rp))%assert.
  { entailer!. destruct base; try contradiction. simpl. tc_peq. }
  - match goal with H : typed_true _ _ |- _ => rewrite sub_pp_long in H by (auto; lia); rename H into HT end.
    assert (Hj : j - i = st + len).
    { apply eq_long_tt in HT; lia. }
    subst len. clear HT. 
    forward.
    unfold tarray.
    assert_PROP (field_address0 (Tarray tschar (Zlength s + 1) noattr) [ArraySubsc (i+st)] base = offset_val (i+st) base) as FA.
    { entailer!. rewrite field_address0_offset by auto with field_compatible. simpl. f_equal. lia. }
    assert_PROP (field_address0 (Tarray tschar (Zlength s + 1) noattr) [ArraySubsc j] base = offset_val j base) as FB.
    { entailer!. rewrite field_address0_offset by auto with field_compatible. simpl. f_equal. lia. }
    rewrite (split3_data_at_Tarray_tschar sh (Zlength s + 1) (i+st) j) by (autorewrite with sublist; lia).
    rewrite (split2_data_at_Tarray_tschar shk (Zlength kw + 1) (Zlength kw)) by (autorewrite with sublist; lia).
    assert (E1 : sublist (i+st) j (map Vbyte (s ++ [Byte.zero])) = map Vbyte (sublist (i+st) j s))
      by (rewrite sublist_map, sublist_app1 by lia; reflexivity).
    assert (E2 : sublist 0 (Zlength kw) (map Vbyte (kw ++ [Byte.zero])) = map Vbyte kw)
      by (rewrite sublist_map, sublist_app1 by lia; rewrite sublist_same by lia; reflexivity).
    rewrite E1, E2, FA. replace (j - (i + st)) with (Zlength kw) by lia.
    forward_call (sh, shk, offset_val (i+st) base, rp, Zlength kw, sublist (i+st) j s, kw).
    { unfold tarray. cancel. }
    { autorewrite with sublist; lia. }
    Intros r.
    forward.
    Exists (Int.eq r Int.zero). entailer!.
    1: change (Int.repr 0) with Int.zero; destruct (Int.eq r Int.zero); reflexivity.
    unfold tarray.
    rewrite (split3_data_at_Tarray_tschar sh (Zlength s + 1) (i+st) j (map Vbyte (s ++ [Byte.zero])) base) by (autorewrite with sublist; lia).
    rewrite (split2_data_at_Tarray_tschar shk (Zlength kw + 1) (Zlength kw) (map Vbyte (kw ++ [Byte.zero])) rp) by (autorewrite with sublist; lia).
    rewrite E1, E2, FA. replace (j - (i + st)) with (Zlength kw) by lia. cancel.
  - forward. Exists false. entailer!.
  - Intros b. forward_if.
    + forward. Exists ty. unfold scanner_at, cstring. entailer!.
    + forward. Exists 19. unfold scanner_at, cstring. entailer!.
Qed.

Ltac kwcase gv sh s base i j line :=
  match goal with |- context [Scall _ _ (Econst_int (Int.repr ?st) _ :: Econst_int (Int.repr ?len) _ ::
                                         Evar ?lit _ :: Econst_int (Int.repr ?ty) _ :: nil)] =>
    unfold kw_lits; Intros;
    match goal with |- context [cstring Ers ?kw (gv lit)] =>
      forward_call (gv, sh, s, base, i, j, line, st, len, Ers, kw, gv lit, ty);
      [ .. | let r := fresh "r" in Intros r; forward; Exists r; unfold kw_lits; entailer! ]
    end
  end.

Lemma body_identifierType : semax_body Vprog Gprog f_identifierType identifierType_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  unfold scanner_ok in *.
  replace_SEP 1 (data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) base).
  { unfold cstring. entailer!. }
  unfold scanner_at.
  forward.
  assert_PROP (isptr base) by entailer!.
  assert_PROP (force_val (sem_add_ptr_int tschar Signed (offset_val i base) (vint 0)) =
               field_address (tarray tschar (Zlength s + 1)) [ArraySubsc i] base).
  { entailer!. rewrite field_address_offset by auto with field_compatible.
    destruct base; try contradiction. simpl. unfold sem_add_ptr_int. simpl. f_equal.
    do 2 f_equal. lia. }
  forward.
  replace_SEP 0 (scanner_at gv base i j line). { unfold scanner_at. entailer!. }
  replace_SEP 1 (cstring sh s base). { unfold cstring. entailer!. }
  forward_if (PROP () LOCAL (gvars gv)
    SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv)).
  1-3: kwcase gv sh s base i j line.
  { replace_SEP 0 (data_at Ews tScanner (offset_val i base, (offset_val j base, vint line)) (gv _scanner)).
    { unfold scanner_at. entailer!. }
    forward. forward.
    forward_if (PROP () LOCAL (gvars gv)
      SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv)).
    { entailer!. destruct base; try contradiction. simpl. tc_peq. }
    - forward.
      replace_SEP 1 (data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) base).
      { unfold cstring. entailer!. }
      assert_PROP (force_val (sem_add_ptr_int tschar Signed (offset_val i base) (vint 1)) =
                 field_address (tarray tschar (Zlength s + 1)) [ArraySubsc (i + 1)] base).
      { entailer!. rewrite field_address_offset by auto with field_compatible.
        destruct base; try contradiction. simpl. unfold sem_add_ptr_int. simpl. f_equal.
        do 2 f_equal. lia. }
      forward.
      replace_SEP 1 (cstring sh s base).
      { unfold cstring. entailer!. }
      replace_SEP 0 (scanner_at gv base i j line). { unfold scanner_at. entailer!. }
      forward_if (PROP () LOCAL (gvars gv)
        SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv)).
      all: try kwcase gv sh s base i j line.
      forward. entailer!.
    - forward. unfold scanner_at. entailer!.
    - forward. entailer!. }
  1-6: kwcase gv sh s base i j line.
  { replace_SEP 0 (data_at Ews tScanner (offset_val i base, (offset_val j base, vint line)) (gv _scanner)).
    { unfold scanner_at. entailer!. }
    forward. forward.
    forward_if (PROP () LOCAL (gvars gv)
      SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv)).
    { entailer!. destruct base; try contradiction. simpl. tc_peq. }
    - forward.
      replace_SEP 1 (data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) base).
      { unfold cstring. entailer!. }
      assert_PROP (force_val (sem_add_ptr_int tschar Signed (offset_val i base) (vint 1)) =
                 field_address (tarray tschar (Zlength s + 1)) [ArraySubsc (i + 1)] base).
      { entailer!. rewrite field_address_offset by auto with field_compatible.
        destruct base; try contradiction. simpl. unfold sem_add_ptr_int. simpl. f_equal.
        do 2 f_equal. lia. }
      forward.
      replace_SEP 1 (cstring sh s base).
      { unfold cstring. entailer!. }
      replace_SEP 0 (scanner_at gv base i j line). { unfold scanner_at. entailer!. }
      forward_if (PROP () LOCAL (gvars gv)
        SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv)).
      all: try kwcase gv sh s base i j line.
      forward. entailer!.
    - forward. unfold scanner_at. entailer!.
    - forward. entailer!. }
  1-2: kwcase gv sh s base i j line.
  - forward. entailer!.
  - forward. Exists 19. unfold kw_lits. entailer!.
Qed.

Lemma alpha_nz : forall c, alphab c = true -> c <> Byte.zero.
Proof. intros c H E. subst c. vm_compute in H. discriminate. Qed.
Lemma digit_nz : forall c, digitb c = true -> c <> Byte.zero.
Proof. intros c H E. subst c. vm_compute in H. discriminate. Qed.
Lemma char_lt : forall s j, ~ In Byte.zero s -> 0 <= j <= Zlength s ->
  char_at s j <> Byte.zero -> j < Zlength s.
Proof.
  intros s j Hn Hj C. destruct (zeq j (Zlength s)); [|lia].
  exfalso. apply C. apply char_at_zero; auto.
Qed.

Lemma body_identifier : semax_body Vprog Gprog f_identifier identifier_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  forward_loop (EX j1 : Z,
    PROP (scanner_ok s i j1 line; j <= j1) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t))
  break: (EX j1 : Z,
    PROP (scanner_ok s i j1 line; j <= j1) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  { Exists j. entailer!. }
  { Intros j1.
    forward_call (gv, sh, s, base, i, j1, line).
    forward_call (char_at s j1).
    destruct (alphab (char_at s j1)) eqn:A.
    - forward_if (PROP () LOCAL (temp _t'3 (Val.of_bool true); temp _token t; gvars gv)
        SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
             cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
             data_at_ Ews tToken t)).
      + forward. entailer!.
      + dead_br.
      + forward_if.
        * assert (Hlt : j1 < Zlength s)
            by (unfold scanner_ok in *; apply char_lt; auto; [lia | apply alpha_nz; auto]).
          forward_call (gv, sh, s, base, i, j1, line).
          { unfold scanner_ok in *. repeat split; auto; lia. }
          Exists (j1 + 1). unfold scanner_ok in *. entailer!.
        * dead_br.
    - forward_if (PROP () LOCAL (temp _t'3 (Val.of_bool (digitb (char_at s j1))); temp _token t; gvars gv)
        SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
             cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
             data_at_ Ews tToken t)).
      + dead_br.
      + forward_call (gv, sh, s, base, i, j1, line).
        forward_call (char_at s j1).
        forward. entailer!. destruct (digitb (char_at s j1)); reflexivity.
      + destruct (digitb (char_at s j1)) eqn:D.
        * forward_if.
          -- assert (Hlt : j1 < Zlength s)
               by (unfold scanner_ok in *; apply char_lt; auto; [lia | apply digit_nz; auto]).
             forward_call (gv, sh, s, base, i, j1, line).
             { unfold scanner_ok in *. repeat split; auto; lia. }
             Exists (j1 + 1). unfold scanner_ok in *. entailer!.
          -- dead_br.
        * forward_if.
          -- dead_br.
          -- forward. Exists j1. entailer!. }
  Intros j1.
  forward_call (gv, sh, s, base, i, j1, line).
  Intros r.
  forward_call (gv, sh, s, base, i, j1, line, t, r).
  Exists j1 line (vint r, (offset_val i base, (vint (j1 - i), vint line))).
  entailer!.
Qed.

Ltac digit_loop gv sh s base i line LO :=
  let j1 := fresh "j1" in Intros j1;
  forward_call (gv, sh, s, base, i, j1, line);
  forward_call (char_at s j1);
  let D := fresh "D" in
  destruct (digitb (char_at s j1)) eqn:D;
  [ forward_if;
    [ assert (j1 < Zlength s)
        by (unfold scanner_ok in *; apply char_lt; auto; [lia | apply digit_nz; auto]);
      forward_call (gv, sh, s, base, i, j1, line);
      [ unfold scanner_ok in *; repeat split; auto; lia | ];
      Exists (j1 + 1); unfold scanner_ok in *; entailer!
    | dead_br ]
  | forward_if; [ dead_br | forward; Exists j1; entailer! ] ].

Lemma body_scanNumber : semax_body Vprog Gprog f_scanNumber scanNumber_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  forward_loop (EX J : Z,
    PROP (scanner_ok s i J line; j <= J) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i J line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t))
  break: (EX J : Z,
    PROP (scanner_ok s i J line; j <= J) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i J line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  { Exists j. entailer!. }
  { digit_loop gv sh s base i line j. }
  Intros j1.
  forward_call (gv, sh, s, base, i, j1, line).
  forward_if (EX b : bool,
    PROP (b = true -> j1 < Zlength s) LOCAL (temp _t'6 (Val.of_bool b); temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  - assert (j1 < Zlength s)
      by (unfold scanner_ok in *; eapply nz_lt; [eauto | lia | eassumption | lia]).
    forward_call (gv, sh, s, base, i, j1, line).
    forward_call (if j1 =? Zlength s then Byte.zero else char_at s (j1 + 1)).
    forward.
    Exists (digitb (if j1 =? Zlength s then Byte.zero else char_at s (j1 + 1))).
    entailer!. destruct (digitb _); reflexivity.
  - forward. Exists false. entailer!.
  - Intros b.
    forward_if (EX J : Z,
    PROP (scanner_ok s i J line; j <= J) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i J line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
    + assert (Hlt : j1 < Zlength s) by (destruct b; [auto | dead_br]).
      forward_call (gv, sh, s, base, i, j1, line).
      { unfold scanner_ok in *. repeat split; auto; lia. }
      forward_loop (EX J : Z,
    PROP (scanner_ok s i J line; j1+1 <= J) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i J line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t))
      break: (EX J : Z,
    PROP (scanner_ok s i J line; j <= J) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i J line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
      { Exists (j1 + 1). unfold scanner_ok in *. entailer!. }
      { digit_loop gv sh s base i line (j1 + 1). }

    + forward. Exists j1. entailer!.
    + Intros j2.
      forward_call (gv, sh, s, base, i, j2, line, t, 21).
      Exists j2 line (vint 21, (offset_val i base, (vint (j2 - i), vint line))).
      entailer!.
Qed.

Lemma body_scanString : semax_body Vprog Gprog f_scanString scanString_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  forward_loop (EX J : Z, EX L : Z,
    PROP (scanner_ok s i J L; j <= J) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i J L; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t))
  break: (EX J : Z, EX L : Z,
    PROP (scanner_ok s i J L; j <= J) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i J L; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  { Exists j line. entailer!. }
  { Intros j1 l1.
    forward_call (gv, sh, s, base, i, j1, l1).
    forward_if (EX b : bool,
      PROP (b = true -> j1 < Zlength s) LOCAL (temp _t'2 (Val.of_bool b); temp _token t; gvars gv)
      SEP (scanner_at gv base i j1 l1; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
    - forward_call (gv, sh, s, base, i, j1, l1).
      forward.
      Exists (negb (j1 =? Zlength s)). entailer!.
      destruct (Z.eqb_spec j1 (Zlength s)); simpl.
      + split; [discriminate | reflexivity].
      + unfold scanner_ok in *. split; [intros; lia | reflexivity].
    - forward. Exists false. entailer!.
    - Intros b. destruct b.
      + forward_if; [ | dead_br].
        assert (Hlt : j1 < Zlength s) by auto.
        forward_call (gv, sh, s, base, i, j1, l1).
        forward_if (EX L : Z, PROP (1 <= L <= j1 + 2) LOCAL (temp _token t; gvars gv)
          SEP (scanner_at gv base i j1 L; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
        * unfold scanner_at, scanner_ok in *. forward. forward.
          Exists (l1 + 1). unfold scanner_at. entailer!.
        * forward. Exists l1. unfold scanner_ok in *. entailer!.
        * Intros l2.
          forward_call (gv, sh, s, base, i, j1, l2).
          { unfold scanner_ok in *. repeat split; auto; lia. }
          Exists (j1 + 1) l2. unfold scanner_ok in *. entailer!.
      + forward_if; [dead_br | ].
        forward. Exists j1 l1. entailer!. }
  Intros j1 l1.
  forward_call (gv, sh, s, base, i, j1, l1).
  destruct (Z.eqb_spec j1 (Zlength s)) as [E|E].
  - subst j1. forward_if; [ | dead_br].
    forward_call (gv, base, i, Zlength s, l1, t, sh76, m76, gv ___stringlit_76).
    forward.
    Exists (Zlength s) l1 (vint 38, (gv ___stringlit_76, (vint (Zlength m76), vint l1))).
    entailer!.
  - forward_if; [dead_br | ].
    forward_call (gv, sh, s, base, i, j1, l1).
    { unfold scanner_ok in *. repeat split; auto; lia. }
    forward_call (gv, sh, s, base, i, j1 + 1, l1, t, 20).
    { unfold scanner_ok in *. repeat split; auto; lia. }
    Exists (j1 + 1) l1 (vint 20, (offset_val i base, (vint (j1 + 1 - i), vint l1))).
    unfold scanner_ok in *. entailer!.
Qed.

Ltac fsts := repeat match goal with
  | H : context [fst (_, _)] |- _ => cbn [fst snd] in H
  | H : context [snd (_, _)] |- _ => cbn [fst snd] in H end; cbn [fst snd].

Ltac mk_case gv sh s base j1 l1 t :=
  match goal with |- context [Scall None (Evar _makeToken _) (_ :: Econst_int (Int.repr ?K) _ :: nil)] =>
    forward_call (gv, sh, s, base, j1, j1 + 1, l1, t, K);
    [ unfold scanner_ok in *; repeat split; auto; rep_lia | ];
    forward;
    Exists j1 (j1 + 1) l1 (vint K, (offset_val j1 base, (vint (j1 + 1 - j1), vint l1)));
    unfold scanner_ok in *; entailer!
  end.

Ltac match_case gv sh s base j1 l1 t sh76 m76 sh77 m77 :=
  match goal with |- context [Scall (Some _) (Evar _scanMatch _) (Econst_int (Int.repr ?C) _ :: nil)] =>
  match goal with |- context [Sifthenelse (Etempvar _ tbool)
                   (Sset ?tY (Ecast (Econst_int (Int.repr ?A) _) _))
                   (Sset ?tY (Ecast (Econst_int (Int.repr ?B) _) _))] =>
    forward_call (gv, sh, s, base, j1, j1 + 1, l1, Byte.repr C);
    [ unfold scanner_ok in *; repeat split; auto; rep_lia | ];
    let b := fresh "b" in Intros b;
    forward_if (PROP () LOCAL (temp tY (vint (if b then A else B)); temp _token t; gvars gv)
      SEP (scanner_at gv base j1 (if b then j1 + 1 + 1 else j1 + 1) l1; cstring sh s base; kw_lits gv;
           cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
           data_at_ Ews tToken t));
    [ destruct b; [forward; entailer! | dead_br]
    | destruct b; [dead_br | forward; entailer!]
    | forward_call (gv, sh, s, base, j1, if b then j1 + 1 + 1 else j1 + 1, l1, t, if b then A else B);
      [ unfold scanner_ok in *; destruct b; repeat split; auto; try rep_lia;
        match goal with H : true = true -> _ |- _ => specialize (H eq_refl); lia end
      | ];
      forward;
      Exists j1 (if b then j1 + 1 + 1 else j1 + 1) l1
        (vint (if b then A else B), (offset_val j1 base,
          (vint ((if b then j1 + 1 + 1 else j1 + 1) - j1), vint l1)));
      unfold scanner_ok in *; destruct b; entailer!;
      match goal with H : true = true -> _ |- _ => specialize (H eq_refl); lia end ]
  end end.

Lemma body_scanToken : semax_body Vprog Gprog f_scanToken scanToken_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  forward_call (gv, sh, s, base, i, j, line).
  Intros vret. destruct vret as [j1 l1]. fsts.
  unfold scanner_at.
  forward. forward.
  replace_SEP 0 (scanner_at gv base j1 j1 l1). { unfold scanner_at. entailer!. }
  forward_call (gv, sh, s, base, j1, j1, l1).
  { unfold scanner_ok in *. repeat split; auto; lia. }
  destruct (Z.eqb_spec j1 (Zlength s)) as [E|E].
  { forward_if; [ | dead_br].
    forward_call (gv, sh, s, base, j1, j1, l1, t, 39).
    { unfold scanner_ok in *. repeat split; auto; rep_lia. }
    forward.
    Exists (Zlength s) (Zlength s) l1 (vint 39, (offset_val (Zlength s) base, (vint (Zlength s - Zlength s), vint l1))).
    unfold scanner_ok in *. entailer!. }
  forward_if; [dead_br | ].
  forward_call (gv, sh, s, base, j1, j1, l1).
  { unfold scanner_ok in *. repeat split; auto; lia. }
  forward_call (Znth j1 s).
  destruct (alphab (Znth j1 s)) eqn:A.
  { forward_if; [ | dead_br].
    forward_call (gv, sh, s, base, j1, j1 + 1, l1, t, sh76, m76, sh77, m77).
    { unfold scanner_ok in *. repeat split; auto; lia. }
    Intros vret. destruct vret as [[jj ll] tv]. fsts.
    forward.
    Exists j1 jj ll tv. unfold scanner_ok in *. entailer!. }
  forward_if; [dead_br | ].
  forward_call (Znth j1 s).
  destruct (digitb (Znth j1 s)) eqn:D.
  { forward_if; [ | dead_br].
    forward_call (gv, sh, s, base, j1, j1 + 1, l1, t, sh76, m76, sh77, m77).
    { unfold scanner_ok in *. repeat split; auto; lia. }
    Intros vret. destruct vret as [[jj ll] tv]. fsts.
    forward.
    Exists j1 jj ll tv. unfold scanner_ok in *. entailer!. }
  forward_if; [dead_br | ].
  forward_if (PROP () LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base j1 (j1 + 1) l1; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  all: try mk_case gv sh s base j1 l1 t.
  all: try match_case gv sh s base j1 l1 t sh76 m76 sh77 m77.
  - assert (Hlt : j1 < Zlength s) by (unfold scanner_ok in *; lia).
    forward_call (gv, sh, s, base, j1, j1 + 1, l1, t, sh76, m76, sh77, m77).
    { unfold scanner_ok in *. repeat split; auto; lia. }
    Intros vret. destruct vret as [[jj ll] tv]. fsts.
    forward.
    Exists j1 jj ll tv. unfold scanner_ok in *. entailer!.
  - forward. entailer!.
  - assert (Hlt : j1 < Zlength s) by (unfold scanner_ok in *; lia).
    forward_call (gv, base, j1, j1 + 1, l1, t, sh77, m77, gv ___stringlit_77).
    Exists j1 (j1 + 1) l1 (vint 38, (gv ___stringlit_77, (vint (Zlength m77), vint l1))).
    unfold scanner_ok in *. entailer!.
Qed.
