Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Libc.qsort Libc.spec_qsort.
Require Import VST.msl.iter_sepcon.

Definition qsort_fptr_t :=
  tptr (Tfunction (tptr tvoid :: tptr tvoid :: nil) tint cc_default).

Definition qsort_insertion_spec :=
 DECLARE _qsort_insertion
 WITH sh : share, a : val, l : list val, she : share,
      E : val -> list qsort_cell, ok : val -> Prop, cmp : val
 PRE [ tptr (tptr tvoid), size_t, qsort_fptr_t ]
   PROP (writable_share sh; Forall ok l; Forall is_pointer_or_null l;
         8 * Zlength l <= Int64.max_unsigned)
   PARAMS (a; Vlong (Int64.repr (Zlength l)); cmp)
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength l)) l a;
        iter_sepcon (qsort_elem she E) l)
 POST [ tvoid ] EX l' : list val,
   PROP (Permutation l l')
   RETURN ()
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength l)) l' a;
        iter_sepcon (qsort_elem she E) l).

Definition qsort_merge_spec :=
 DECLARE _qsort_merge
 WITH sh : share, a : val, sht : share, tmp : val, al : list val,
      tl : list val, lo : Z, mid : Z, hi : Z, she : share,
      E : val -> list qsort_cell, ok : val -> Prop, cmp : val
 PRE [ tptr (tptr tvoid), tptr (tptr tvoid), size_t, size_t, size_t,
       qsort_fptr_t ]
   PROP (writable_share sh; writable_share sht; Forall ok al;
         Forall is_pointer_or_null al;
         0 <= lo <= mid; mid <= hi <= Zlength al;
         Zlength tl = Zlength al;
         8 * Zlength al <= Int64.max_unsigned)
   PARAMS (a; tmp; Vlong (Int64.repr lo); Vlong (Int64.repr mid);
           Vlong (Int64.repr hi); cmp)
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength al)) al a;
        data_at sht (tarray (tptr tvoid) (Zlength al)) tl tmp;
        iter_sepcon (qsort_elem she E) al)
 POST [ tvoid ] EX al' : list val, EX tl' : list val,
   PROP (Permutation al al'; Zlength tl' = Zlength al)
   RETURN ()
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength al)) al' a;
        data_at sht (tarray (tptr tvoid) (Zlength al)) tl' tmp;
        iter_sepcon (qsort_elem she E) al).

Definition qsort_merge_sort_spec :=
 DECLARE _qsort_merge_sort
 WITH sh : share, a : val, sht : share, tmp : val, al : list val,
      tl : list val, she : share,
      E : val -> list qsort_cell, ok : val -> Prop, cmp : val
 PRE [ tptr (tptr tvoid), tptr (tptr tvoid), size_t, qsort_fptr_t ]
   PROP (writable_share sh; writable_share sht; Forall ok al;
         Forall is_pointer_or_null al;
         Zlength tl = Zlength al;
         8 * Zlength al <= Int64.max_unsigned)
   PARAMS (a; tmp; Vlong (Int64.repr (Zlength al)); cmp)
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength al)) al a;
        data_at sht (tarray (tptr tvoid) (Zlength al)) tl tmp;
        iter_sepcon (qsort_elem she E) al)
 POST [ tvoid ] EX al' : list val, EX tl' : list val,
   PROP (Permutation al al'; Zlength tl' = Zlength al)
   RETURN ()
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength al)) al' a;
        data_at sht (tarray (tptr tvoid) (Zlength al)) tl' tmp;
        iter_sepcon (qsort_elem she E) al).

(* qsort_bytes is only reached when width <> sizeof(void * ), which
   qsort_spec excludes: its precondition is False. *)
Definition qsort_bytes_spec :=
 DECLARE _qsort_bytes
 WITH base : val, n : val, width : val, cmp : val
 PRE [ tptr tvoid, size_t, size_t, qsort_fptr_t ]
   PROP (False)
   PARAMS (base; n; width; cmp)
   SEP ()
 POST [ tvoid ]
   PROP () RETURN () SEP ().

Definition Gprog : funspecs :=
  ltac:(with_library prog [qsort_insertion_spec; qsort_merge_spec;
                           qsort_merge_sort_spec; qsort_bytes_spec;
                           qsort_spec]).

(* ---------- helper lemmas ---------- *)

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

(* ---------- bodies ---------- *)

Lemma body_qsort_bytes : semax_body Vprog Gprog f_qsort_bytes qsort_bytes_spec.
Proof.
  start_function. contradiction.
Qed.

Lemma ins_perm : forall (al : list val) i j,
  0 <= j <= i -> i < Zlength al ->
  Permutation al
    (upd_Znth j (sublist 0 (j+1) al ++ sublist j i al ++
                 sublist (i+1) (Zlength al) al) (Znth i al)).
Proof.
  intros.
  replace (upd_Znth j _ _) with
     (sublist 0 j al ++ Znth i al :: sublist j i al ++
      sublist (i+1) (Zlength al) al) by list_solve.
  assert (al = sublist 0 j al ++ sublist j i al ++ Znth i al ::
               sublist (i+1) (Zlength al) al) by list_solve.
  rewrite H1 at 1.
  apply Permutation_app_head.
  symmetry. apply Permutation_middle.
Qed.

Lemma body_qsort_insertion :
  semax_body Vprog Gprog f_qsort_insertion qsort_insertion_spec.
Proof.
  start_function.
  forward_loop (EX i : Z, EX al : list val,
    PROP (1 <= i <= Z.max 1 (Zlength l); Permutation l al;
          Zlength al = Zlength l)
    LOCAL (temp _i (Vlong (Int64.repr i)); temp _a a;
           temp _n (Vlong (Int64.repr (Zlength l))); temp _cmp cmp;
           lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
         data_at sh (tarray (tptr tvoid) (Zlength l)) al a;
         iter_sepcon (qsort_elem she E) l))
  continue: (EX i : Z, EX al : list val,
    PROP (1 <= i < Zlength l; Permutation l al;
          Zlength al = Zlength l)
    LOCAL (temp _i (Vlong (Int64.repr i)); temp _a a;
           temp _n (Vlong (Int64.repr (Zlength l))); temp _cmp cmp;
           lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
         data_at sh (tarray (tptr tvoid) (Zlength l)) al a;
         iter_sepcon (qsort_elem she E) l))
  break: (EX al : list val,
    PROP (Permutation l al)
    LOCAL (lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
         data_at sh (tarray (tptr tvoid) (Zlength l)) al a;
         iter_sepcon (qsort_elem she E) l)).
  { forward. Exists 1 l. entailer!. }
  { Intros i al.
    forward_if.
    2: { forward. Exists al. entailer!. }
    ltu_tac.
    forward.
    { entailer!. eapply Forall_perm_Znth; eauto; lia. }
    forward. forward.
    forward_loop (EX j : Z,
      PROP (0 <= j <= i)
      LOCAL (temp _j (Vlong (Int64.repr j)); temp _i (Vlong (Int64.repr i));
             temp _a a; temp _n (Vlong (Int64.repr (Zlength l)));
             temp _cmp cmp;
             lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
      SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
           data_at Tsh (tptr tvoid) (Znth i al) v_x;
           data_at_ Tsh (tptr tvoid) v_y;
           data_at sh (tarray (tptr tvoid) (Zlength l))
             (sublist 0 (j+1) al ++ sublist j i al ++
              sublist (i+1) (Zlength l) al) a;
           iter_sepcon (qsort_elem she E) l))
    break: (EX j : Z,
      PROP (0 <= j <= i)
      LOCAL (temp _j (Vlong (Int64.repr j)); temp _i (Vlong (Int64.repr i));
             temp _a a; temp _n (Vlong (Int64.repr (Zlength l)));
             temp _cmp cmp;
             lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
      SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
           data_at Tsh (tptr tvoid) (Znth i al) v_x;
           data_at_ Tsh (tptr tvoid) v_y;
           data_at sh (tarray (tptr tvoid) (Zlength l))
             (sublist 0 (j+1) al ++ sublist j i al ++
              sublist (i+1) (Zlength l) al) a;
           iter_sepcon (qsort_elem she E) l)).
    { Exists i. entailer!.
      apply derives_refl'. f_equal. list_solve. }
    { Intros j.
      forward_if.
      2: { forward. Exists j. entailer!. }
      ltu_tac.
      assert (Hz : Znth (j-1) (sublist 0 (j+1) al ++ sublist j i al ++
                 sublist (i+1) (Zlength l) al) = Znth (j-1) al) by list_solve.
      forward.
      { entailer!.
        match goal with |- is_pointer_or_null ?v =>
          replace v with (Znth (j-1) al) by list_solve end.
        eapply Forall_perm_Znth; eauto; lia. }
      match goal with |- context [temp _t'4 ?v] =>
        replace v with (Znth (j-1) al) by list_solve end.
      forward.
      destruct (iter_sepcon_two (qsort_elem she E) l al (j-1) i)
        as [rest Hr]; auto; try lia.
      rewrite Hr. Intros.
      forward_call (v_y, v_x, Znth (j-1) al, Znth i al).
      { split; eapply Forall_perm_Znth; eauto; lia. }
      Intros r.
      forward_if.
      { forward. Exists j. entailer!. rewrite Hr. cancel. }
      forward. forward. forward.
      Exists (j-1). entailer!.
      rewrite Hr. cancel.
      apply derives_refl'. f_equal. list_solve. }
    Intros j.
    forward.
    { entailer!. eapply Forall_perm_Znth; eauto; lia. }
    forward.
    Exists i (upd_Znth j (sublist 0 (j+1) al ++ sublist j i al ++
                 sublist (i+1) (Zlength l) al) (Znth i al)).
    entailer!.
    eapply Permutation_trans; [eassumption|].
    replace (Zlength l) with (Zlength al) by lia.
    apply ins_perm; lia. }
  { Intros i al. forward. Exists (i+1) al. entailer!. }
  Intros al. finish_void al.
Qed.

Lemma body_qsort_merge : semax_body Vprog Gprog f_qsort_merge qsort_merge_spec.
Proof.
  start_function.
  forward. forward. forward.
  forward_loop (EX i : Z, EX j : Z, EX T : list val,
    PROP (lo <= i <= mid; mid <= j <= hi; Zlength T = Zlength al;
          Permutation (sublist lo (i + j - mid) T)
                      (sublist lo i al ++ sublist mid j al))
    LOCAL (temp _i (Vlong (Int64.repr i)); temp _j (Vlong (Int64.repr j));
           temp _k (Vlong (Int64.repr (i + j - mid)));
           temp _a a; temp _tmp tmp; temp _lo (Vlong (Int64.repr lo));
           temp _mid (Vlong (Int64.repr mid)); temp _hi (Vlong (Int64.repr hi));
           temp _cmp cmp; lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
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
           temp _cmp cmp; lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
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
      forward.
      { entailer!. apply Forall_Znth; auto; lia. }
      forward.
      forward.
      { entailer!. apply Forall_Znth; auto; lia. }
      forward.
      destruct (iter_sepcon_two (qsort_elem she E) al al i j)
        as [rest Hr]; auto; try lia.
      rewrite Hr. Intros.
      forward_call (v_x, v_y, Znth i al, Znth j al).
      { split; apply Forall_Znth; auto; lia. }
      Intros r.
      forward_if (EX i' : Z, EX j' : Z, EX T' : list val,
        PROP (lo <= i' <= mid; mid <= j' <= hi; Zlength T' = Zlength al;
              Permutation (sublist lo (i' + j' - mid) T')
                          (sublist lo i' al ++ sublist mid j' al);
              (i' + j' = i + j + 1)%Z)
        LOCAL (temp _i (Vlong (Int64.repr i')); temp _j (Vlong (Int64.repr j'));
               temp _k (Vlong (Int64.repr (i + j - mid)));
               temp _a a; temp _tmp tmp; temp _lo (Vlong (Int64.repr lo));
               temp _mid (Vlong (Int64.repr mid)); temp _hi (Vlong (Int64.repr hi));
               temp _cmp cmp; lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
        SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
             data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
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
        f_equal. f_equal. lia. }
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
           temp _cmp cmp; lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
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
           temp _cmp cmp; lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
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
           temp _hi (Vlong (Int64.repr hi));
           lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
         data_at sh (tarray (tptr tvoid) (Zlength al))
           (sublist 0 lo al ++ sublist lo k T1 ++ sublist k (Zlength al) al) a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) T1 tmp;
         iter_sepcon (qsort_elem she E) al))
  continue: (EX k : Z,
    PROP (lo <= k < hi)
    LOCAL (temp _k (Vlong (Int64.repr k)); temp _a a; temp _tmp tmp;
           temp _hi (Vlong (Int64.repr hi));
           lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
         data_at sh (tarray (tptr tvoid) (Zlength al))
           (sublist 0 lo al ++ sublist lo (k+1) T1 ++
            sublist (k+1) (Zlength al) al) a;
         data_at sht (tarray (tptr tvoid) (Zlength al)) T1 tmp;
         iter_sepcon (qsort_elem she E) al))
  break: (PROP ()
    LOCAL (lvar _x (tptr tvoid) v_x; lvar _y (tptr tvoid) v_y)
    SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
         data_at_ Tsh (tptr tvoid) v_x; data_at_ Tsh (tptr tvoid) v_y;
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
