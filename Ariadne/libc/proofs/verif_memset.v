Require Import VST.floyd.proofauto. Require Import
   VST.floyd.library. Require Import Libc.memset Libc.spec_memset.

Definition Gprog : funspecs := [ memset_spec ].

Lemma uchar_cast_eq : forall c,
  Vint (Int.zero_ext 8 (Int.repr c)) = Vubyte (Byte.repr c).
Proof.
  intros. unfold Vubyte. f_equal.
  rewrite <- (Int.repr_unsigned (Int.zero_ext 8 (Int.repr c))). f_equal.
  rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia).
  rewrite Byte.unsigned_repr_eq.
  rewrite Int.unsigned_repr_eq.
  change Byte.modulus with (2^8).
  change Int.modulus with (2^32).
  change (two_p 8) with (2^8).
  symmetry. apply Znumtheory.Zmod_div_mod; try lia.
  exists (2^24). reflexivity.
Qed.

Lemma upd_step {A} (v u : A) i n : 0 <= i < n ->
  upd_Znth i (Zrepeat v i ++ Zrepeat u (n - i)) v =
  Zrepeat v (i + 1) ++ Zrepeat u (n - (i + 1)).
Proof. intros.
  rewrite upd_Znth_app2 by (rewrite !Zlength_Zrepeat; lia).
  rewrite Zlength_Zrepeat by lia. rewrite Z.sub_diag.
  replace (n-i) with (1 + (n-(i+1))) by lia.
  rewrite <- Zrepeat_app by lia.
  rewrite upd_Znth_app1 by (rewrite Zlength_Zrepeat; lia).
  rewrite <- (Zrepeat_app i 1 v) by lia.
  rewrite <- app_assoc. f_equal.
Qed.

Lemma body_memset : semax_body Vprog Gprog f_memset memset_spec.
Proof.
  start_function.
  forward.
  forward_for_simple_bound n
    (EX i : Z,
      PROP ()
      LOCAL (temp _s dest; temp _dest dest;
             temp _c (Vint (Int.repr c));
             temp _n (Vptrofs (Ptrofs.repr n)))
      SEP (data_at sh (tarray tuchar n)
             (Zrepeat (Vubyte (Byte.repr c)) i ++ Zrepeat Vundef (n - i)) dest)).
  - entailer!.
    rewrite data_at__eq. simpl app. unfold default_val. simpl.
    apply derives_refl.
  - forward.
    entailer!.
    rewrite Int.zero_ext_idem by lia.
    rewrite uchar_cast_eq.
    rewrite upd_step by lia.
    apply derives_refl.
  - forward.
    entailer!.
    rewrite Z.sub_diag, Zrepeat_0, app_nil_r. apply derives_refl.
Qed.
