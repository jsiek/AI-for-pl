Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs.
Require Import Clox.ariadne_tactics.

Lemma body_memcpy : semax_body Vprog Gprog f_memcpy memcpy_spec.
Proof.
  start_function.
  rewrite data_at_tarray_tschar_tuchar.
  assert_PROP (field_compatible (tarray tschar n) [] dest) by entailer!.
  rewrite <- memory_block_data_at__tarray_tschar_eq by (rep_lia).
  rewrite memory_block_data_at__tarray_tuchar_eq by (rep_lia).
  forward.
  forward.
  forward_loop
    (EX i : Z,
     PROP (0 <= i <= n)
     LOCAL (temp _d (offset_val i dest); temp _s (offset_val i src);
            temp _dest dest; temp _n (Vlong (Int64.repr (n - i))))
     SEP (data_at shd (tarray tuchar n)
            (map Vubyte (sublist 0 i bytes) ++ Zrepeat Vundef (n - i)) dest;
          data_at shs (tarray tuchar n) (map Vubyte bytes) src))
  continue:
    (EX i : Z,
     PROP (0 <= i < n)
     LOCAL (temp _d (offset_val (i+1) dest); temp _s (offset_val (i+1) src);
            temp _dest dest; temp _n (Vlong (Int64.repr (n - i))))
     SEP (data_at shd (tarray tuchar n)
            (map Vubyte (sublist 0 (i+1) bytes) ++ Zrepeat Vundef (n - (i+1))) dest;
          data_at shs (tarray tuchar n) (map Vubyte bytes) src))
  break:
    (PROP ()
     LOCAL (temp _dest dest)
     SEP (data_at shd (tarray tuchar n) (map Vubyte bytes) dest;
          data_at shs (tarray tuchar n) (map Vubyte bytes) src)).
  - Exists 0. entailer!. rewrite app_nil_l. unfold data_at_, field_at_, data_at. apply derives_refl.
  - Intros i.
    forward_if.
    + assert_PROP (isptr dest /\ isptr src) as Pds by entailer!.
      destruct Pds as [Pd Ps].
      assert (i < n) by lia.
      assert_PROP (offset_val i src = field_address (tarray tuchar n) [ArraySubsc i] src) as Hs.
      { entailer!. rewrite field_address_offset by auto with field_compatible. simpl. f_equal; lia. }
      assert_PROP (offset_val i dest = field_address (tarray tuchar n) [ArraySubsc i] dest) as Hd.
      { entailer!. rewrite field_address_offset by auto with field_compatible. simpl. f_equal; lia. }
      forward. forward. forward. forward.
      forward.
      { entailer!. exact (tc_val_Vubyte _). }
      forward.
      Exists i. entailer!.
      unfold data_at. apply derives_refl'. f_equal.
      rewrite (sublist_split 0 i (i+1)) by lia.
      rewrite sublist_len_1 by lia.
      list_solve.
    + forward. entailer!.
      apply (f_equal Int64.unsigned) in H3.
      rewrite Int64.unsigned_repr in H3 by rep_lia.
      rewrite Int64.unsigned_zero in H3.
      assert (i = Zlength bytes) by lia. subst i.
      rewrite sublist_same by lia. rewrite Z.sub_diag, Zrepeat_0, app_nil_r.
      apply derives_refl.
  - Intros i. forward. Exists (i+1). entailer!. f_equal. f_equal. lia.
  - forward. rewrite !data_at_tarray_tschar_tuchar. cancel.
Qed.

Lemma Vubyte_eq_inj : forall a b : byte,
  Int.repr (Byte.unsigned a) = Int.repr (Byte.unsigned b) -> a = b.
Proof.
  intros.
  assert (Byte.unsigned a = Byte.unsigned b).
  { apply (f_equal Int.unsigned) in H.
    pose proof (Byte.unsigned_range_2 a). pose proof (Byte.unsigned_range_2 b).
    rewrite !Int.unsigned_repr in H by rep_lia. auto. }
  rewrite <- (Byte.repr_unsigned a), <- (Byte.repr_unsigned b). congruence.
Qed.

Lemma is_int_Vubyte' : forall b : byte, is_int I8 Unsigned (Vubyte b).
Proof.
  intros. unfold Vubyte; simpl. pose proof (Byte.unsigned_range_2 b).
  rewrite Int.unsigned_repr by rep_lia. rep_lia.
Qed.

Lemma sublist_eq_extend : forall (b1 b2 : list byte) i n,
  0 <= i < n -> Zlength b1 = n -> Zlength b2 = n ->
  sublist 0 i b1 = sublist 0 i b2 -> Znth i b1 = Znth i b2 ->
  sublist 0 (i+1) b1 = sublist 0 (i+1) b2.
Proof.
  intros.
  rewrite !(sublist_split 0 i (i+1)) by lia.
  rewrite !sublist_len_1 by lia. congruence.
Qed.

Lemma body_memcmp : semax_body Vprog Gprog f_memcmp memcmp_spec.
Proof.
  start_function.
  rewrite !data_at_tarray_tschar_tuchar.
  forward. forward.
  forward_loop
    (EX i : Z,
      PROP (0 <= i <= n; sublist 0 i b1 = sublist 0 i b2)
      LOCAL (temp _l (offset_val i p1); temp _r (offset_val i p2);
             temp _n (Vptrofs (Ptrofs.repr (n - i))))
      SEP (data_at sh1 (tarray tuchar n) (map Vubyte b1) p1;
           data_at sh2 (tarray tuchar n) (map Vubyte b2) p2))
  continue:
    (EX i : Z,
      PROP (0 <= i < n; sublist 0 (i+1) b1 = sublist 0 (i+1) b2)
      LOCAL (temp _l (offset_val i p1); temp _r (offset_val i p2);
             temp _n (Vptrofs (Ptrofs.repr (n - i))))
      SEP (data_at sh1 (tarray tuchar n) (map Vubyte b1) p1;
           data_at sh2 (tarray tuchar n) (map Vubyte b2) p2))
  break:
    (EX i : Z,
      PROP (0 <= i <= n; sublist 0 i b1 = sublist 0 i b2;
            i < n -> Znth i b1 <> Znth i b2)
      LOCAL (temp _l (offset_val i p1); temp _r (offset_val i p2);
             temp _n (Vptrofs (Ptrofs.repr (n - i))))
      SEP (data_at sh1 (tarray tuchar n) (map Vubyte b1) p1;
           data_at sh2 (tarray tuchar n) (map Vubyte b2) p2)).
  - Exists 0. entailer!.
  - Intros i.
    destruct (zeq i n).
    + subst i.
      forward_if (PROP () LOCAL (temp _t'1 (Vint Int.zero);
             temp _l (offset_val n p1); temp _r (offset_val n p2);
             temp _n (Vptrofs (Ptrofs.repr (n - n))))
      SEP (data_at sh1 (tarray tuchar n) (map Vubyte b1) p1;
           data_at sh2 (tarray tuchar n) (map Vubyte b2) p2)).
      * lia.
      * forward. entailer!.
      * forward_if.
        { contradiction. }
        { forward. Exists n. entailer!. }
    + assert_PROP (offset_val i p1 = field_address (tarray tuchar n) [ArraySubsc i] p1) as A1.
      { entailer!. assert (0 <= i < Zlength b1) by lia. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
      assert_PROP (offset_val i p2 = field_address (tarray tuchar n) [ArraySubsc i] p2) as A2.
      { entailer!. assert (0 <= i < Zlength b1) by lia. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
      forward_if (PROP () LOCAL (temp _t'1 (Vint (if Byte.eq_dec (Znth i b1) (Znth i b2) then Int.one else Int.zero));
             temp _l (offset_val i p1); temp _r (offset_val i p2);
             temp _n (Vptrofs (Ptrofs.repr (n - i))))
      SEP (data_at sh1 (tarray tuchar n) (map Vubyte b1) p1;
           data_at sh2 (tarray tuchar n) (map Vubyte b2) p2)).
      * forward.
        { entailer!. apply is_int_Vubyte'. }
        forward.
        { entailer!. apply is_int_Vubyte'. }
        forward. entailer!.
        destruct (Byte.eq_dec (Znth i b1) (Znth i b2)) as [E|E];
          [rewrite E|]; unfold Vubyte; simpl;
          [rewrite Int.eq_true; reflexivity
          | rewrite (Int.eq_false (Int.repr (Byte.unsigned (Znth i b1))));
            [reflexivity | intro X; apply E; apply Vubyte_eq_inj; exact X]].
      * exfalso. apply (f_equal Int64.unsigned) in H4.
        rewrite Int64.unsigned_repr in H4 by rep_lia. rewrite Int64.unsigned_zero in H4. lia.
      * destruct (Byte.eq_dec (Znth i b1) (Znth i b2)) as [E|E].
        { forward_if.
          - forward. Exists i. entailer!. apply (sublist_eq_extend _ _ i (Zlength b1)); auto; lia.
          - exfalso. apply Int.one_not_zero. assumption. }
        { forward_if.
          - contradiction.
          - forward. Exists i. entailer!. }
  - Intros i.
    forward. forward. forward. Exists (i+1). entailer!. f_equal. f_equal. lia.
  - Intros i.
    destruct (zeq i n).
    + subst i.
      forward_if (PROP () LOCAL (temp _t'2 (Vint Int.zero))
      SEP (data_at sh1 (tarray tuchar n) (map Vubyte b1) p1;
           data_at sh2 (tarray tuchar n) (map Vubyte b2) p2)).
      * lia.
      * forward. entailer!.
      * forward. Exists Int.zero. rewrite !data_at_tarray_tschar_tuchar. entailer!.
        rewrite !sublist_same in H3 by lia. auto.
    + assert_PROP (offset_val i p1 = field_address (tarray tuchar n) [ArraySubsc i] p1) as A1.
      { entailer!. assert (0 <= i < Zlength b1) by lia. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
      assert_PROP (offset_val i p2 = field_address (tarray tuchar n) [ArraySubsc i] p2) as A2.
      { entailer!. assert (0 <= i < Zlength b1) by lia. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
      forward_if (PROP () LOCAL (temp _t'2 (Vint (Int.sub (Int.repr (Byte.unsigned (Znth i b1))) (Int.repr (Byte.unsigned (Znth i b2))))))
      SEP (data_at sh1 (tarray tuchar n) (map Vubyte b1) p1;
           data_at sh2 (tarray tuchar n) (map Vubyte b2) p2)).
      * forward.
        { entailer!. apply is_int_Vubyte'. }
        forward.
        { entailer!. apply is_int_Vubyte'. }
        forward. entailer!.
        pose proof (Byte.unsigned_range_2 (Znth i b1)).
        pose proof (Byte.unsigned_range_2 (Znth i b2)).
        unfold Vubyte; simpl. unfold Int.sub. rewrite !Int.unsigned_repr by rep_lia. reflexivity.
      * exfalso. apply (f_equal Int64.unsigned) in H5.
        rewrite Int64.unsigned_repr in H5 by rep_lia. rewrite Int64.unsigned_zero in H5. lia.
      * forward. Exists (Int.sub (Int.repr (Byte.unsigned (Znth i b1))) (Int.repr (Byte.unsigned (Znth i b2)))).
        rewrite !data_at_tarray_tschar_tuchar. entailer!.
        pose proof (Byte.unsigned_range_2 (Znth i b1)).
        pose proof (Byte.unsigned_range_2 (Znth i b2)).
        destruct (Int.eq_dec _ _) as [Z|Z].
        { exfalso. apply H4; [lia|].
          apply (f_equal Int.signed) in Z.
          rewrite Int.signed_repr in Z by rep_lia. rewrite Int.signed_zero in Z.
          rewrite <- (Byte.repr_unsigned (Znth i b1)), <- (Byte.repr_unsigned (Znth i b2)).
          f_equal. lia. }
        { intro E. subst b2. rewrite Z.sub_diag in Z. contradiction. }
Qed.
Lemma byte_signed_zero : forall b,
  typed_false tschar (Vint (Int.repr (Byte.signed b))) -> b = Byte.zero.
Proof.
  intros b H. hnf in H. simpl in H.
  destruct (Int.eq (Int.repr (Byte.signed b)) Int.zero) eqn:E; inv H.
  apply Int.same_if_eq in E.
  assert (Byte.signed b = 0).
  { pose proof (Byte.signed_range b).
    apply (f_equal Int.signed) in E.
    rewrite Int.signed_repr in E by (unfold Byte.min_signed, Byte.max_signed in *; simpl in *; rep_lia).
    rewrite E. reflexivity. }
  rewrite <- (Byte.repr_signed b), H. reflexivity.
Qed.

Lemma body_strlen: semax_body Vprog Gprog f_strlen strlen_spec.
Proof.
start_function.
unfold cstring in *.
rename s into ls.
Intros.
forward.
assert_PROP (isptr str) by entailer!.
forward_loop (EX i : Z,
  PROP (0 <= i < Zlength ls + 1)
  LOCAL (temp _a str; temp _s (offset_val i str))
  SEP (data_at sh (tarray tschar (Zlength ls + 1))
          (map Vbyte (ls ++ [Byte.zero])) str))
  break: (PROP ()
  LOCAL (temp _a str; temp _s (offset_val (Zlength ls) str))
  SEP (data_at sh (tarray tschar (Zlength ls + 1))
          (map Vbyte (ls ++ [Byte.zero])) str)).
- Exists 0. entailer!!.
- Intros i.
  assert_PROP (offset_val i str =
     field_address (tarray tschar (Zlength ls + 1)) [ArraySubsc i] str).
  { entailer!. rewrite field_address_offset by auto with field_compatible.
    simpl. f_equal. lia. }
  forward.
  forward_if.
  + forward.
    assert (Znth i (ls ++ [Byte.zero]) <> Byte.zero).
    { match goal with T : typed_true _ _ |- _ =>
        intro E; rewrite E in T; inv T end. }
    assert (Hi : i < Zlength ls) by cstring.
    Exists (i+1). entailer!!.
  + forward. entailer!!.
    assert (Znth i (ls ++ [Byte.zero]) = Byte.zero).
    { apply byte_signed_zero; auto. }
    assert (i = Zlength ls) by cstring. subst. auto.
- forward.
  entailer!!.
  + destruct str; try contradiction. simpl. unfold sameblock.
    destruct (peq b b); auto. contradiction.
  + apply prop_right. destruct str; try contradiction.
    unfold sem_sub_pp. simpl. rewrite peq_true. simpl.
    rewrite Ptrofs.sub_add_l, Ptrofs.sub_idem, Ptrofs.add_zero_l.
    replace (Ptrofs.divs (Ptrofs.repr (Zlength ls)) (Ptrofs.repr 1))
      with (Ptrofs.repr (Zlength ls)).
    2:{ unfold Ptrofs.divs. rewrite (Ptrofs.signed_repr 1) by rep_lia.
        rewrite Z.quot_1_r, Ptrofs.repr_signed. auto. }
    destruct H2 as (_ & _ & Hsz & _). simpl in Hsz.
    pose proof (Ptrofs.unsigned_range i).
    unfold Vptrofs; simpl. f_equal.
    unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. auto.
Qed.
