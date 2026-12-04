Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.

(* ---------------- memcpy ---------------- *)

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

(* ---------------- memset ---------------- *)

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

(* ---------------- qsort ---------------- *)

Lemma iter_sepcon_two : forall (f : val -> mpred) (l al : list val) i j,
  Permutation l al -> 0 <= i < Zlength al -> 0 <= j < Zlength al -> i <> j ->
  exists rest, iter_sepcon f l =
    sepcon (sepcon (f (Znth i al)) (f (Znth j al))) (iter_sepcon f rest).
Proof.
  intros.
  rewrite (iter_sepcon_permutation f H).
  rewrite (iter_sepcon_Znth f al i) by auto.
  rewrite (iter_sepcon_Znth_remove (i:=j) (j:=i) f al) by auto.
  eexists. rewrite sepcon_assoc. reflexivity.
Qed.

Lemma Forall_perm_Znth : forall (ok : val -> Prop) l al i,
  Forall ok l -> Permutation l al -> 0 <= i < Zlength al -> ok (Znth i al).
Proof.
  intros. apply Forall_Znth; auto. eapply Permutation_Forall; eauto.
Qed.

Lemma split_cells : forall sh n (v : list val) a i j,
  0 <= i < j -> j < n -> Zlength v = n ->
  data_at sh (tarray (tptr tvoid) n) v a = (
  array_at sh (tarray (tptr tvoid) n) nil 0 i (sublist 0 i v) a *
  data_at sh (tptr tvoid) (Znth i v) (field_address (tarray (tptr tvoid) n) (ArraySubsc i :: nil) a) *
  array_at sh (tarray (tptr tvoid) n) nil (i+1) j (sublist (i+1) j v) a *
  data_at sh (tptr tvoid) (Znth j v) (field_address (tarray (tptr tvoid) n) (ArraySubsc j :: nil) a) *
  array_at sh (tarray (tptr tvoid) n) nil (j+1) n (sublist (j+1) n v) a)%logic.
Proof.
  intros.
  unfold data_at at 1.
  erewrite field_at_Tarray; [ | reflexivity | reflexivity | lia | apply JMeq_refl].
  erewrite (split3_array_at sh (tarray (tptr tvoid) n) nil 0 i n v); [ | lia | | apply JMeq_refl].
  2: { change (@Zlength val v = n - 0). lia. }
  rewrite !Z.sub_0_r.
  erewrite (split3_array_at sh (tarray (tptr tvoid) n) nil (i+1) j n); [ | lia | | apply JMeq_refl].
  2: { change (@Zlength val (sublist (i + 1) n v) = n - (i+1)). list_solve. }
  rewrite !field_at_data_at.
  replace (Znth (j - (i + 1)) (sublist (i + 1) n v)) with (Znth j v) by list_solve.
  rewrite !sepcon_assoc. f_equal. f_equal. f_equal.
  { f_equal. change (@sublist val 0 (j - (i + 1)) (sublist (i + 1) n v) = sublist (i+1) j v).
    list_solve. }
  f_equal. f_equal.
  change (@sublist val (j + 1 - (i + 1)) (n - (i + 1)) (sublist (i + 1) n v) = sublist (j+1) n v).
  list_solve.
Qed.

Lemma join_cells : forall sh n (v : list val) a i j,
  0 <= i < j -> j < n -> Zlength v = n ->
  (array_at sh (tarray (tptr tvoid) n) nil 0 i (sublist 0 i v) a *
  data_at sh (tptr tvoid) (Znth i v) (field_address (tarray (tptr tvoid) n) (ArraySubsc i :: nil) a) *
  array_at sh (tarray (tptr tvoid) n) nil (i+1) j (sublist (i+1) j v) a *
  data_at sh (tptr tvoid) (Znth j v) (field_address (tarray (tptr tvoid) n) (ArraySubsc j :: nil) a) *
  array_at sh (tarray (tptr tvoid) n) nil (j+1) n (sublist (j+1) n v) a)%logic
  |-- data_at sh (tarray (tptr tvoid) n) v a.
Proof.
  intros. rewrite (split_cells sh n v a i j) by auto. apply derives_refl.
Qed.

Lemma swap_perm : forall (l : list val) j,
  0 < j < Zlength l ->
  Permutation l (upd_Znth j (upd_Znth (j-1) l (Znth j l)) (Znth (j-1) l)).
Proof.
  intros.
  replace (upd_Znth j (upd_Znth (j-1) l (Znth j l)) (Znth (j-1) l))
    with (sublist 0 (j-1) l ++ Znth j l :: Znth (j-1) l :: sublist (j+1) (Zlength l) l)
    by list_solve.
  assert (l = sublist 0 (j-1) l ++ Znth (j-1) l :: Znth j l :: sublist (j+1) (Zlength l) l)
    by list_solve.
  rewrite H0 at 1.
  apply Permutation_app_head. apply perm_swap.
Qed.

Lemma Vptrofs_repr_long : forall z, Vptrofs (Ptrofs.repr z) = Vlong (Int64.repr z).
Proof.
  intros. unfold Vptrofs. simpl. rewrite ptrofs_to_int64_repr; auto.
Qed.

Lemma ltu64_true : forall a b,
  0 <= a <= Int64.max_unsigned -> 0 <= b <= Int64.max_unsigned ->
  Int64.ltu (Int64.repr a) (Int64.repr b) = true -> a < b.
Proof.
  intros. unfold Int64.ltu in H1.
  rewrite !Int64.unsigned_repr in H1 by lia.
  destruct (zlt a b); try discriminate; auto.
Qed.

Lemma ltu64_false : forall a b,
  0 <= a <= Int64.max_unsigned -> 0 <= b <= Int64.max_unsigned ->
  Int64.ltu (Int64.repr a) (Int64.repr b) = false -> b <= a.
Proof.
  intros. unfold Int64.ltu in H1.
  rewrite !Int64.unsigned_repr in H1 by lia.
  destruct (zlt a b); try discriminate; lia.
Qed.

Ltac ltu_tac :=
  repeat match goal with
  | H : Int64.ltu (Int64.repr ?a) (Int64.repr ?b) = true |- _ =>
      apply ltu64_true in H; [ | rep_lia | rep_lia ]
  | H : Int64.ltu (Int64.repr ?a) (Int64.repr ?b) = false |- _ =>
      apply ltu64_false in H; [ | rep_lia | rep_lia ]
  | H : context [Int64.unsigned (Int64.repr ?a)] |- _ =>
      rewrite (Int64.unsigned_repr a) in H by rep_lia
  end.

Lemma fold_ret_void : forall (Delta : tycontext) (P : environ -> mpred)
  {A : Type} (Q : A -> environ -> mpred) (S : environ -> mpred),
  ENTAIL Delta, P |-- sepcon (exp Q) S ->
  ENTAIL Delta, P |-- (fun rho => sepcon (exp (fun x => Q x rho)) (S rho)).
Proof. intros. exact H. Qed.

Lemma eta_ret_void : forall (Delta : tycontext) (P R S : environ -> mpred),
  ENTAIL Delta, P |-- sepcon R S ->
  ENTAIL Delta, P |-- sepcon (fun rho => R rho) S.
Proof. intros. exact H. Qed.

Lemma eta_exp_void : forall (Delta : tycontext) (P S : environ -> mpred)
  {A : Type} (Q : A -> environ -> mpred),
  ENTAIL Delta, P |-- sepcon (exp Q) S ->
  ENTAIL Delta, P |-- sepcon (fun rho => exp (fun x => Q x rho)) S.
Proof. intros. exact H. Qed.

Ltac finish_void x :=
  try match goal with Post := _ : ret_assert |- _ =>
        subst Post; unfold abbreviate end;
  simpl RA_normal;
  apply fold_ret_void; Exists x; apply eta_ret_void; entailer!.

Ltac finish_void2 x y :=
  try match goal with Post := _ : ret_assert |- _ =>
        subst Post; unfold abbreviate end;
  simpl RA_normal;
  apply fold_ret_void; Exists x; apply eta_exp_void; Exists y;
  try apply eta_ret_void; entailer!.

Lemma merge_perm_tail : forall (A T al : list val) lo k mid j,
  0 <= lo <= k -> k < Zlength T -> mid <= j < Zlength al -> 0 <= mid ->
  Permutation (sublist lo k T) (A ++ sublist mid j al) ->
  Permutation (sublist lo (k+1) (upd_Znth k T (Znth j al)))
              (A ++ sublist mid (j+1) al).
Proof.
  intros.
  replace (sublist lo (k+1) (upd_Znth k T (Znth j al)))
    with (sublist lo k T ++ [Znth j al]) by list_solve.
  replace (sublist mid (j+1) al) with (sublist mid j al ++ [Znth j al])
    by list_solve.
  rewrite app_assoc. apply Permutation_app_tail. auto.
Qed.

Lemma merge_perm_y : forall lo i mid j (T al : list val),
  0 <= lo <= i -> mid <= j < Zlength al -> 0 <= mid ->
  lo <= i + j - mid < Zlength T ->
  Permutation (sublist lo (i + j - mid) T) (sublist lo i al ++ sublist mid j al) ->
  Permutation (sublist lo (i + (j + 1) - mid) (upd_Znth (i + j - mid) T (Znth j al)))
              (sublist lo i al ++ sublist mid (j + 1) al).
Proof.
  intros.
  replace (i + (j + 1) - mid) with (i + j - mid + 1) by lia.
  apply merge_perm_tail; auto; lia.
Qed.

Lemma merge_perm_x : forall lo i mid j (T al : list val),
  0 <= lo <= i -> i < mid -> mid <= j <= Zlength al ->
  lo <= i + j - mid < Zlength T ->
  Permutation (sublist lo (i + j - mid) T) (sublist lo i al ++ sublist mid j al) ->
  Permutation (sublist lo (i + 1 + j - mid) (upd_Znth (i + j - mid) T (Znth i al)))
              (sublist lo (i + 1) al ++ sublist mid j al).
Proof.
  intros.
  replace (sublist lo (i + 1 + j - mid) (upd_Znth (i + j - mid) T (Znth i al)))
    with (sublist lo (i + j - mid) T ++ [Znth i al]) by list_solve.
  replace (sublist lo (i + 1) al) with (sublist lo i al ++ [Znth i al])
    by list_solve.
  apply Permutation_trans with
    ((sublist lo i al ++ sublist mid j al) ++ [Znth i al]).
  { apply Permutation_app_tail; auto. }
  rewrite <- !app_assoc. apply Permutation_app_head.
  simpl. symmetry. apply Permutation_cons_append.
Qed.

Lemma merge_ptr_T : forall lo mid hi k (T al : list val),
  Forall is_pointer_or_null al ->
  Permutation (sublist lo hi T) (sublist lo mid al ++ sublist mid hi al) ->
  0 <= lo <= k -> k < hi -> hi <= Zlength T -> lo <= mid <= hi ->
  hi <= Zlength al ->
  is_pointer_or_null (Znth k T).
Proof.
  intros.
  replace (Znth k T) with (Znth (k - lo) (sublist lo hi T)) by list_solve.
  assert (HF : Forall is_pointer_or_null (sublist lo hi T)).
  { eapply Permutation_Forall; [symmetry; eassumption|].
    apply Forall_app; split; apply Forall_sublist; auto. }
  rewrite Forall_forall in HF. apply HF. apply Znth_In.
  rewrite Zlength_sublist; lia.
Qed.

Lemma merge_final_perm : forall lo mid hi (T al : list val),
  0 <= lo <= mid -> mid <= hi <= Zlength al -> Zlength T = Zlength al ->
  Permutation (sublist lo hi T) (sublist lo mid al ++ sublist mid hi al) ->
  Permutation al (sublist 0 lo al ++ sublist lo hi T ++
                  sublist hi (Zlength al) al).
Proof.
  intros.
  assert (al = sublist 0 lo al ++ (sublist lo mid al ++ sublist mid hi al) ++
               sublist hi (Zlength al) al) by list_solve.
  rewrite H3 at 1.
  apply Permutation_app_head. apply Permutation_app_tail.
  symmetry; auto.
Qed.

Ltac fwd_ptr :=
  forward;
  try solve [ entailer!;
              first [ apply Forall_Znth; auto; lia
                    | eapply merge_ptr_T; eauto; lia
                    | eapply Forall_perm_Znth; eauto; lia ] ].

Lemma body_qsort_bytes : semax_body Vprog Gprog f_qsort_bytes qsort_bytes_spec.
Proof.
  start_function. contradiction.
Qed.

Lemma body_qsort_insertion :
  semax_body Vprog Gprog f_qsort_insertion qsort_insertion_spec.
Proof.
  start_function.
  assert_PROP (field_compatible (tarray (tptr tvoid) (Zlength l)) nil a) as FC
    by entailer!.
  forward_loop (EX i : Z, EX al : list val,
    PROP (1 <= i <= Z.max 1 (Zlength l); Permutation l al;
          Zlength al = Zlength l)
    LOCAL (temp _i (Vlong (Int64.repr i)); temp _a a;
           temp _n (Vlong (Int64.repr (Zlength l))); temp _cmp cmp)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at sh (tarray (tptr tvoid) (Zlength l)) al a;
         iter_sepcon (qsort_elem she E) l))
  continue: (EX i : Z, EX al : list val,
    PROP (1 <= i < Zlength l; Permutation l al;
          Zlength al = Zlength l)
    LOCAL (temp _i (Vlong (Int64.repr i)); temp _a a;
           temp _n (Vlong (Int64.repr (Zlength l))); temp _cmp cmp)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at sh (tarray (tptr tvoid) (Zlength l)) al a;
         iter_sepcon (qsort_elem she E) l))
  break: (EX al : list val,
    PROP (Permutation l al)
    LOCAL ()
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at sh (tarray (tptr tvoid) (Zlength l)) al a;
         iter_sepcon (qsort_elem she E) l)).
  { forward. Exists 1 l. entailer!. }
  { Intros i al.
    forward_if.
    2: { forward. Exists al. entailer!. }
    ltu_tac.
    forward_loop (EX j : Z, EX cur : list val,
      PROP (0 <= j <= i; Permutation l cur; Zlength cur = Zlength l)
      LOCAL (temp _j (Vlong (Int64.repr j)); temp _i (Vlong (Int64.repr i));
             temp _a a; temp _n (Vlong (Int64.repr (Zlength l)));
             temp _cmp cmp)
      SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
           data_at sh (tarray (tptr tvoid) (Zlength l)) cur a;
           iter_sepcon (qsort_elem she E) l))
    break: (EX cur : list val,
      PROP (Permutation l cur; Zlength cur = Zlength l)
      LOCAL (temp _i (Vlong (Int64.repr i));
             temp _a a; temp _n (Vlong (Int64.repr (Zlength l)));
             temp _cmp cmp)
      SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
           data_at sh (tarray (tptr tvoid) (Zlength l)) cur a;
           iter_sepcon (qsort_elem she E) l)).
    { forward. Exists i al. entailer!. }
    { Intros j cur.
      forward_if.
      2: { forward. Exists cur. entailer!. }
      ltu_tac.
      rewrite (split_cells sh (Zlength l) cur a (j-1) j) by lia.
      destruct (iter_sepcon_two (qsort_elem she E) l cur (j-1) j)
        as [rest Hr]; auto; try lia.
      rewrite Hr. Intros.
      forward_call (sh,
        field_address (tarray (tptr tvoid) (Zlength l)) (ArraySubsc (j-1) :: nil) a,
        field_address (tarray (tptr tvoid) (Zlength l)) (ArraySubsc j :: nil) a,
        Znth (j-1) cur, Znth j cur).
      { repeat split; auto; try (apply writable_readable_share; auto);
          eapply Forall_perm_Znth; eauto; lia. }
      Intros r.
      assert (HJ := join_cells sh (Zlength l) cur a (j-1) j
                      ltac:(lia) ltac:(lia) ltac:(lia)).
      sep_apply HJ. clear HJ.
      forward_if.
      { forward. Exists cur. entailer!. rewrite Hr. cancel. }
      forward.
      { entailer!. eapply Forall_perm_Znth; eauto; lia. }
      forward.
      { entailer!. eapply Forall_perm_Znth; eauto; lia. }
      forward. forward. forward.
      Exists (j-1) (upd_Znth j (upd_Znth (j-1) cur (Znth j cur)) (Znth (j-1) cur)).
      entailer!.
      { eapply Permutation_trans; [eassumption|].
        apply swap_perm; lia. }
      rewrite Hr. cancel. }
    Intros cur.
    Exists i cur. entailer!. }
  { Intros i al. forward. Exists (i+1) al. entailer!. }
  Intros al. finish_void al.
Qed.

Lemma body_qsort_merge : semax_body Vprog Gprog f_qsort_merge qsort_merge_spec.
Proof.
  start_function.
  assert_PROP (field_compatible (tarray (tptr tvoid) (Zlength al)) nil a) as FC
    by entailer!.
  forward. forward. forward.
  forward_loop (EX i : Z, EX j : Z, EX T : list val,
    PROP (lo <= i <= mid; mid <= j <= hi; Zlength T = Zlength al;
          Permutation (sublist lo (i + j - mid) T)
                      (sublist lo i al ++ sublist mid j al))
    LOCAL (temp _i (Vlong (Int64.repr i)); temp _j (Vlong (Int64.repr j));
           temp _k (Vlong (Int64.repr (i + j - mid)));
           temp _a a; temp _tmp tmp; temp _lo (Vlong (Int64.repr lo));
           temp _mid (Vlong (Int64.repr mid)); temp _hi (Vlong (Int64.repr hi));
           temp _cmp cmp)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
                  data_at sh (tarray (tptr tvoid) (Zlength al)) al a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) T tmp;
         iter_sepcon (qsort_elem she E) al))
  break: (EX i : Z, EX j : Z, EX T : list val,
    PROP (lo <= i <= mid; mid <= j <= hi; Zlength T = Zlength al;
          Permutation (sublist lo (i + j - mid) T)
                      (sublist lo i al ++ sublist mid j al);
          i = mid \/ j = hi)
    LOCAL (temp _i (Vlong (Int64.repr i)); temp _j (Vlong (Int64.repr j));
           temp _k (Vlong (Int64.repr (i + j - mid)));
           temp _a a; temp _tmp tmp; temp _lo (Vlong (Int64.repr lo));
           temp _mid (Vlong (Int64.repr mid)); temp _hi (Vlong (Int64.repr hi));
           temp _cmp cmp)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
                  data_at sh (tarray (tptr tvoid) (Zlength al)) al a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) T tmp;
         iter_sepcon (qsort_elem she E) al)).
  { Exists lo mid tl. entailer!.
    autorewrite with sublist. split; auto. }
  { Intros i j T.
    forward_if (temp _t'1 (Val.of_bool (andb (i <? mid) (j <? hi)))).
    - ltu_tac. forward. entailer!.
      replace (i <? mid) with true by (symmetry; apply Z.ltb_lt; lia).
      destruct (zlt j hi).
      + rewrite (proj2 (Z.ltb_lt j hi)) by lia. reflexivity.
      + rewrite (proj2 (Z.ltb_ge j hi)) by lia. reflexivity.
    - ltu_tac. forward. entailer!.
      replace (i <? mid) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
    - destruct (andb (i <? mid) (j <? hi)) eqn:Hb.
      2: { forward_if.
           { contradiction. }
           apply andb_false_iff in Hb.
           assert (i = mid \/ j = hi) by
             (destruct Hb as [Hb|Hb]; [apply Z.ltb_ge in Hb | apply Z.ltb_ge in Hb]; lia).
           forward.
           Exists i j T. entailer!. }
      apply andb_true_iff in Hb. destruct Hb as [Hi Hj].
      apply Z.ltb_lt in Hi. apply Z.ltb_lt in Hj.
      forward_if.
      2: { first [ contradiction | discriminate
                 | (exfalso; apply Int.one_not_zero; auto) ]. }
      rewrite (split_cells sh (Zlength al) al a i j) by lia.
      destruct (iter_sepcon_two (qsort_elem she E) al al i j)
        as [rest Hr]; auto; try lia.
      rewrite Hr. Intros.
      forward_call (sh,
        field_address (tarray (tptr tvoid) (Zlength al)) (ArraySubsc i :: nil) a,
        field_address (tarray (tptr tvoid) (Zlength al)) (ArraySubsc j :: nil) a,
        Znth i al, Znth j al).
      { repeat split; auto; try (apply writable_readable_share; auto);
          apply Forall_Znth; auto; lia. }
      Intros r.
      assert (HJ := join_cells sh (Zlength al) al a i j
                      ltac:(lia) ltac:(lia) ltac:(lia)).
      sep_apply HJ. clear HJ.
      forward_if (EX i' : Z, EX j' : Z, EX T' : list val,
        PROP (lo <= i' <= mid; mid <= j' <= hi; Zlength T' = Zlength al;
              Permutation (sublist lo (i' + j' - mid) T')
                          (sublist lo i' al ++ sublist mid j' al);
              (i' + j' = i + j + 1)%Z)
        LOCAL (temp _i (Vlong (Int64.repr i')); temp _j (Vlong (Int64.repr j'));
               temp _k (Vlong (Int64.repr (i + j - mid)));
               temp _a a; temp _tmp tmp; temp _lo (Vlong (Int64.repr lo));
               temp _mid (Vlong (Int64.repr mid)); temp _hi (Vlong (Int64.repr hi));
               temp _cmp cmp)
        SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
                          data_at sh (tarray (tptr tvoid) (Zlength al)) al a;
             data_at sht (tarray (tptr tvoid) (Zlength al)) T' tmp;
             iter_sepcon (qsort_elem she E) al)).
      + fwd_ptr.
        forward. forward.
        Exists i (j+1) (upd_Znth (i + j - mid) T (Znth j al)).
        entailer!.
        { apply merge_perm_y; auto; lia. }
        rewrite Hr. cancel.
      + fwd_ptr.
        forward. forward.
        Exists (i+1) j (upd_Znth (i + j - mid) T (Znth i al)).
        entailer!.
        { apply merge_perm_x; auto; lia. }
        rewrite Hr. cancel.
      + Intros i' j' T'. forward.
        Exists i' j' T'. entailer!.
        { f_equal. f_equal. lia. }
        rewrite (split_cells sh (Zlength al) al a i j) by lia.
        rewrite Hr. cancel. }
  Intros i j T.
  forward_while (EX i : Z, EX j : Z, EX T : list val,
    PROP (lo <= i <= mid; mid <= j <= hi; Zlength T = Zlength al;
          Permutation (sublist lo (i + j - mid) T)
                      (sublist lo i al ++ sublist mid j al);
          i = mid \/ j = hi)
    LOCAL (temp _i (Vlong (Int64.repr i)); temp _j (Vlong (Int64.repr j));
           temp _k (Vlong (Int64.repr (i + j - mid)));
           temp _a a; temp _tmp tmp; temp _lo (Vlong (Int64.repr lo));
           temp _mid (Vlong (Int64.repr mid)); temp _hi (Vlong (Int64.repr hi));
           temp _cmp cmp)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
                  data_at sh (tarray (tptr tvoid) (Zlength al)) al a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) T tmp;
         iter_sepcon (qsort_elem she E) al)).
  { Exists i j T. entailer!. }
  { entailer!. }
  { ltu_tac.
    fwd_ptr.
    forward. forward. forward.
    Exists (i0+1, j0, upd_Znth (i0 + j0 - mid) T0 (Znth i0 al)).
    entailer!.
    split; [lia|]. split; [apply merge_perm_x; auto; lia|].
    split; [lia|]. f_equal; f_equal; lia. }
  ltu_tac.
  forward_while (EX j : Z, EX T : list val,
    PROP (mid <= j <= hi; Zlength T = Zlength al;
          Permutation (sublist lo j T)
                      (sublist lo mid al ++ sublist mid j al))
    LOCAL (temp _i (Vlong (Int64.repr mid)); temp _j (Vlong (Int64.repr j));
           temp _k (Vlong (Int64.repr j));
           temp _a a; temp _tmp tmp; temp _lo (Vlong (Int64.repr lo));
           temp _mid (Vlong (Int64.repr mid)); temp _hi (Vlong (Int64.repr hi));
           temp _cmp cmp)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
                  data_at sh (tarray (tptr tvoid) (Zlength al)) al a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) T tmp;
         iter_sepcon (qsort_elem she E) al)).
  { assert (i0 = mid) by lia. subst i0.
    Exists j0 T0. entailer!.
    replace (mid + j0 - mid) with j0 in * by lia. auto. }
  { entailer!. }
  { ltu_tac.
    fwd_ptr.
    forward. forward. forward.
    Exists (j1+1, upd_Znth j1 T1 (Znth j1 al)).
    entailer!.
    repeat split; try lia; try (f_equal; f_equal; lia);
      try (apply merge_perm_tail; auto; lia). }
  ltu_tac.
  assert (j1 = hi) by lia. subst j1.
  forward_loop (EX k : Z,
    PROP (lo <= k <= hi)
    LOCAL (temp _k (Vlong (Int64.repr k)); temp _a a; temp _tmp tmp;
           temp _hi (Vlong (Int64.repr hi)))
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
                  data_at sh (tarray (tptr tvoid) (Zlength al))
           (sublist 0 lo al ++ sublist lo k T1 ++ sublist k (Zlength al) al) a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) T1 tmp;
         iter_sepcon (qsort_elem she E) al))
  continue: (EX k : Z,
    PROP (lo <= k < hi)
    LOCAL (temp _k (Vlong (Int64.repr k)); temp _a a; temp _tmp tmp;
           temp _hi (Vlong (Int64.repr hi)))
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
                  data_at sh (tarray (tptr tvoid) (Zlength al))
           (sublist 0 lo al ++ sublist lo (k+1) T1 ++
            sublist (k+1) (Zlength al) al) a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) T1 tmp;
         iter_sepcon (qsort_elem she E) al))
  break: (PROP ()
    LOCAL ()
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
                  data_at sh (tarray (tptr tvoid) (Zlength al))
           (sublist 0 lo al ++ sublist lo hi T1 ++
            sublist hi (Zlength al) al) a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) T1 tmp;
         iter_sepcon (qsort_elem she E) al)).
  { forward. Exists lo. entailer!.
    apply derives_refl'. f_equal. list_solve. }
  { Intros k.
    forward_if.
    2: { forward. entailer!. assert (k = hi) by lia. subst k. cancel. }
    ltu_tac.
    fwd_ptr.
    forward.
    Exists k. entailer!.
    apply derives_refl'. f_equal. list_solve. }
  { Intros k. forward. Exists (k+1). entailer!. }
  finish_void2 (sublist 0 lo al ++ sublist lo hi T1 ++ sublist hi (Zlength al) al) T1.
  apply merge_final_perm with (mid := mid); auto; lia.
Qed.

Lemma body_qsort_merge_sort :
  semax_body Vprog Gprog f_qsort_merge_sort qsort_merge_sort_spec.
Proof.
  start_function.
  forward_loop (EX w : Z, EX al' : list val, EX tl' : list val,
    PROP (1 <= w <= Int64.max_unsigned; Permutation al al';
          Zlength al' = Zlength al; Zlength tl' = Zlength al)
    LOCAL (temp _w (Vlong (Int64.repr w)); temp _a a; temp _tmp tmp;
           temp _n (Vlong (Int64.repr (Zlength al))); temp _cmp cmp)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at sh (tarray (tptr tvoid) (Zlength al)) al' a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) tl' tmp;
         iter_sepcon (qsort_elem she E) al))
  continue: (EX w : Z, EX al' : list val, EX tl' : list val,
    PROP (1 <= w < Zlength al; Permutation al al';
          Zlength al' = Zlength al; Zlength tl' = Zlength al)
    LOCAL (temp _w (Vlong (Int64.repr w)); temp _a a; temp _tmp tmp;
           temp _n (Vlong (Int64.repr (Zlength al))); temp _cmp cmp)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at sh (tarray (tptr tvoid) (Zlength al)) al' a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) tl' tmp;
         iter_sepcon (qsort_elem she E) al))
  break: (EX al' : list val, EX tl' : list val,
    PROP (Permutation al al'; Zlength tl' = Zlength al)
    LOCAL ()
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at sh (tarray (tptr tvoid) (Zlength al)) al' a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) tl' tmp;
         iter_sepcon (qsort_elem she E) al)).
  { forward. Exists 1 al tl. entailer!. }
  { Intros w al' tl'.
    forward_if.
    2: { forward. Exists al' tl'. entailer!. }
    ltu_tac.
    forward.
    forward_while (EX lo : Z, EX al2 : list val, EX tl2 : list val,
      PROP (0 <= lo <= Zlength al; Permutation al al2;
            Zlength al2 = Zlength al; Zlength tl2 = Zlength al)
      LOCAL (temp _lo (Vlong (Int64.repr lo));
             temp _w (Vlong (Int64.repr w)); temp _a a; temp _tmp tmp;
             temp _n (Vlong (Int64.repr (Zlength al))); temp _cmp cmp)
      SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
           data_at sh (tarray (tptr tvoid) (Zlength al)) al2 a;
           data_at sht (tarray (tptr tvoid) (Zlength al)) tl2 tmp;
           iter_sepcon (qsort_elem she E) al)).
    { Exists 0 al' tl'. entailer!. }
    { entailer!. }
    { ltu_tac.
      forward.
      forward_if (EX hi : Z,
        PROP (lo + w < hi <= Zlength al)
        LOCAL (temp _hi (Vlong (Int64.repr hi));
               temp _mid (Vlong (Int64.repr (lo + w)));
               temp _lo (Vlong (Int64.repr lo));
               temp _w (Vlong (Int64.repr w)); temp _a a; temp _tmp tmp;
               temp _n (Vlong (Int64.repr (Zlength al))); temp _cmp cmp)
        SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
             data_at sh (tarray (tptr tvoid) (Zlength al)) al2 a;
             data_at sht (tarray (tptr tvoid) (Zlength al)) tl2 tmp;
             iter_sepcon (qsort_elem she E) al)).
      { ltu_tac. forward. Exists (Zlength al). entailer!. }
      { ltu_tac. forward. Exists (lo + w + w). entailer!. ltu_tac. lia. }
      Intros hi.
      assert (HI : iter_sepcon (qsort_elem she E) al =
                   iter_sepcon (qsort_elem she E) al2)
        by (apply iter_sepcon_permutation; auto).
      assert (HL : Zlength al = Zlength al2) by lia.
      rewrite HI, HL.
      forward_call (sh, a, sht, tmp, al2, tl2, lo, lo + w, hi, she, E, ok, cmp).
      { repeat split; auto; try lia;
          eapply Permutation_Forall; eauto. }
      Intros r. destruct r as [al3 tl3]. simpl fst in *. simpl snd in *.
      forward.
      Exists (hi, al3, tl3).
      rewrite <- HI, <- HL.
      entailer!.
      repeat split; try lia; eapply Permutation_trans; eauto. }
    ltu_tac.
    forward.
    Exists w al2 tl2. entailer!. }
  { Intros w al' tl'. forward. Exists (2 * w) al' tl'. entailer!. }
  Intros al' tl'.
  finish_void2 al' tl'.
Qed.

Lemma body_qsort : semax_body Vprog Gprog f_qsort qsort_spec.
Proof.
  start_function.
  rewrite !Vptrofs_repr_long. simpl sizeof.
  assert_PROP (8 * Zlength l <= Int64.max_unsigned).
  { entailer!.
    match goal with Hf : field_compatible (Tarray _ _ _) _ base |- _ =>
      destruct Hf as (Hp & _ & Hsz & _ & _) end.
    destruct base; try contradiction. simpl in Hsz.
    pose proof (Ptrofs.unsigned_range i).
    assert (Ptrofs.modulus = Int64.max_unsigned + 1) by reflexivity.
    pose proof (Zlength_nonneg l).
    rewrite Z.max_r in Hsz by lia. lia. }
  forward_if.
  { discriminate. }
  forward_if.
  { forward. Exists l. entailer!. }
  ltu_tac.
  forward.
  forward_if.
  { match goal with H: context [Int64.divu ?x ?y] |- _ =>
      replace (Int64.divu x y) with (Int64.repr 2305843009213693951) in H
        by reflexivity end.
    ltu_tac. rep_lia. }
  forward_call (tarray (tptr tvoid) (Zlength l), gv).
  { entailer!. simpl. rewrite Z.max_r by rep_lia.
    replace (Zlength l * 8) with (8 * Zlength l) by lia; reflexivity. }
  { simpl. rewrite Z.max_r by rep_lia.
    repeat split; try reflexivity; rep_lia. }
  Intros p.
  forward_if (PROP ()
    LOCAL (temp _tmp p; temp _a base; temp _n (Vlong (Int64.repr (Zlength l)));
           temp _cmp cmp; gvars gv)
    SEP (mem_mgr gv; malloc_token Ews (tarray (tptr tvoid) (Zlength l)) p;
         data_at_ Ews (tarray (tptr tvoid) (Zlength l)) p;
         func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at sh (tarray (tptr tvoid) (Zlength l)) l base;
         iter_sepcon (qsort_elem she E) l)).
  - if_tac; entailer!.
  - rewrite if_true by auto.
    forward_call (sh, base, l, she, E, ok, cmp).
    Intros l'. forward. Exists l'. entailer!.
  - rewrite if_false by auto.
    forward. entailer!.
  - forward_call (sh, base, Ews, p, l, Zrepeat Vundef (Zlength l), she, E, ok, cmp).
    { repeat match goal with |- _ /\ _ => split end; auto; try list_solve. }
    Intros vret. destruct vret as [l' tl']. simpl fst in *. simpl snd in *.
    forward_call (tarray (tptr tvoid) (Zlength l), p, gv).
    { assert_PROP (isptr p) by entailer!.
      rewrite if_false by (intro; subst; contradiction). cancel. }
    finish_void l'.
Qed.
