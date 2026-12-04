(* huffcode_main, memory_encode_file, memory_decode_file. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

(* ---------- argv ---------- *)

Lemma args_pred_app : forall a1 p1 a2 p2, Zlength a1 = Zlength p1 ->
  args_pred (a1 ++ a2) (p1 ++ p2) = args_pred a1 p1 * args_pred a2 p2.
Proof.
  induction a1; destruct p1; intros; rewrite ?Zlength_cons, ?Zlength_nil in H.
  - simpl. rewrite emp_sepcon; auto.
  - pose proof (Zlength_nonneg p1); lia.
  - pose proof (Zlength_nonneg a1); lia.
  - simpl. rewrite IHa1 by lia. rewrite sepcon_assoc; auto.
Qed.

Definition arest (args : list (list byte)) (ptrs : list val) (j : Z) : mpred :=
  args_pred (sublist 0 j args) (sublist 0 j ptrs) *
  args_pred (sublist (j+1) (Zlength args) args) (sublist (j+1) (Zlength ptrs) ptrs).

Lemma args_pred_open : forall args ptrs j,
  Zlength args = Zlength ptrs -> 0 <= j < Zlength args ->
  args_pred args ptrs =
  !! (~ In Byte.zero (Znth j args)) &&
  (data_at Ews (tarray tschar (Zlength (Znth j args) + 1))
     (map Vbyte (Znth j args ++ [Byte.zero])) (Znth j ptrs) *
   arest args ptrs j).
Proof.
  intros.
  assert (E1 : args = sublist 0 j args ++ Znth j args :: sublist (j+1) (Zlength args) args)
    by list_solve.
  assert (E2 : ptrs = sublist 0 j ptrs ++ Znth j ptrs :: sublist (j+1) (Zlength ptrs) ptrs)
    by list_solve.
  rewrite E1 at 1. rewrite E2 at 1.
  rewrite args_pred_app by list_solve.
  cbn [args_pred]. unfold arest, cstring.
  apply pred_ext; entailer!.
Qed.

Lemma args_pred_close : forall args ptrs j,
  Zlength args = Zlength ptrs -> 0 <= j < Zlength args -> ~ In Byte.zero (Znth j args) ->
  data_at Ews (tarray tschar (Zlength (Znth j args) + 1))
     (map Vbyte (Znth j args ++ [Byte.zero])) (Znth j ptrs) *
  arest args ptrs j |-- args_pred args ptrs.
Proof.
  intros. rewrite (args_pred_open args ptrs j) by auto. entailer!.
Qed.

Lemma args_pred_open_c : forall args ptrs j,
  Zlength args = Zlength ptrs -> 0 <= j < Zlength args ->
  args_pred args ptrs = cstring Ews (Znth j args) (Znth j ptrs) * arest args ptrs j.
Proof.
  intros. rewrite (args_pred_open args ptrs j) by auto. unfold cstring.
  apply pred_ext; entailer!.
Qed.

Lemma args_pred_close_c : forall args ptrs j,
  Zlength args = Zlength ptrs -> 0 <= j < Zlength args ->
  cstring Ews (Znth j args) (Znth j ptrs) * arest args ptrs j |-- args_pred args ptrs.
Proof. intros. rewrite (args_pred_open_c args ptrs j) by auto. auto. Qed.

Lemma args_pred_isptr :forall args ptrs, Zlength args = Zlength ptrs ->
  args_pred args ptrs |-- !! Forall isptr ptrs.
Proof.
  induction args; destruct ptrs; intros; rewrite ?Zlength_cons, ?Zlength_nil in H.
  - entailer!.
  - pose proof (Zlength_nonneg ptrs); lia.
  - pose proof (Zlength_nonneg args); lia.
  - simpl. sep_apply (IHargs ptrs ltac:(lia)). unfold cstring. entailer!.
Qed.

Lemma ch_nonzero : forall (s : list byte) i, 0 <= i <= Zlength s ->
  Znth i (s ++ [Byte.zero]) <> Byte.zero -> i < Zlength s.
Proof.
  intros. destruct (zlt i (Zlength s)); auto.
  assert (i = Zlength s) by lia. subst. rewrite Znth_app2 in H0 by lia.
  rewrite Z.sub_diag in H0. contradiction H0. reflexivity.
Qed.

Lemma cell_split : forall sh n (v : list val) p i,
  0 <= i < n -> Zlength v = n -> field_compatible (tarray tschar n) [] p ->
  data_at sh (tarray tschar n) v p =
  data_at sh (tarray tschar i) (sublist 0 i v) p *
  data_at sh tschar (Znth i v) (offset_val i p) *
  data_at sh (tarray tschar (n - (i + 1))) (sublist (i + 1) n v)
    (field_address0 (tarray tschar n) (SUB (i + 1)) p).
Proof.
  intros.
  rewrite (split3_data_at_Tarray_tschar sh n i (i+1) v p) by first [lia | exact H0].
  rewrite (arr_field_address0 tschar n p i) by (auto; lia).
  replace (i + 1 - i) with 1 by lia.
  rewrite (data_at_singleton_array_eq sh tschar (Znth i v)) by list_solve.
  change (sizeof tschar * i) with (1 * i). rewrite Z.mul_1_l. auto.
Qed.

Lemma arr_split : forall sh n (v : list val) p i,
  0 <= i <= n -> Zlength v = n -> field_compatible (tarray tschar n) [] p ->
  data_at sh (tarray tschar n) v p =
  data_at sh (tarray tschar i) (sublist 0 i v) p *
  data_at sh (tarray tschar (n - i)) (sublist i n v) (offset_val i p).
Proof.
  intros.
  rewrite (split2_data_at_Tarray_tschar sh n i v p) by first [lia | exact H0].
  rewrite (arr_field_address0 tschar n p i) by (auto; lia).
  change (sizeof tschar * i) with (1 * i). rewrite Z.mul_1_l. auto.
Qed.

Lemma str_split : forall sh n (l : list byte) p i,
  0 <= i <= n -> Zlength l = n -> field_compatible (tarray tschar n) [] p ->
  data_at sh (tarray tschar n) (map Vbyte l) p =
  data_at sh (tarray tschar i) (map Vbyte (sublist 0 i l)) p *
  data_at sh (tarray tschar (n - i)) (map Vbyte (sublist i n l)) (offset_val i p).
Proof.
  intros. rewrite (arr_split sh n (map Vbyte l) p i) by (auto; list_solve).
  rewrite !sublist_map. auto.
Qed.

Lemma str_join : forall sh n (l : list byte) p i,
  0 <= i <= n -> Zlength l = n -> field_compatible (tarray tschar n) [] p ->
  data_at sh (tarray tschar i) (map Vbyte (sublist 0 i l)) p *
  data_at sh (tarray tschar (n - i)) (map Vbyte (sublist i n l)) (offset_val i p)
  |-- data_at sh (tarray tschar n) (map Vbyte l) p.
Proof. intros. rewrite (str_split sh n l p i) by auto. auto. Qed.

Lemma str_cell_split : forall sh n (l : list byte) p i,
  0 <= i < n -> Zlength l = n -> field_compatible (tarray tschar n) [] p ->
  data_at sh (tarray tschar n) (map Vbyte l) p =
  data_at sh (tarray tschar i) (sublist 0 i (map Vbyte l)) p *
  data_at sh tschar (Vbyte (Znth i l)) (offset_val i p) *
  data_at sh (tarray tschar (n - (i + 1))) (sublist (i + 1) n (map Vbyte l))
    (field_address0 (tarray tschar n) (SUB (i + 1)) p).
Proof.
  intros. rewrite (cell_split sh n (map Vbyte l) p i) by (auto; list_solve).
  rewrite Znth_map by lia. auto.
Qed.

Lemma str_cell_join : forall sh n (l : list byte) p i,
  0 <= i < n -> Zlength l = n -> field_compatible (tarray tschar n) [] p ->
  data_at sh (tarray tschar i) (sublist 0 i (map Vbyte l)) p *
  data_at sh tschar (Vbyte (Znth i l)) (offset_val i p) *
  data_at sh (tarray tschar (n - (i + 1))) (sublist (i + 1) n (map Vbyte l))
    (field_address0 (tarray tschar n) (SUB (i + 1)) p)
  |-- data_at sh (tarray tschar n) (map Vbyte l) p.
Proof. intros. rewrite (str_cell_split sh n l p i) by auto. auto. Qed.

Lemma add_ptr_tschar : forall p n, isptr p -> Int.min_signed <= n <= Int.max_signed ->
  force_val (sem_binary_operation' Oadd (tptr tschar) tint p (Vint (Int.repr n))) =
  offset_val n p.
Proof.
  intros.
  change (force_val (sem_add_ptr_int tschar Signed p (Vint (Int.repr n))) = offset_val n p).
  rewrite sem_add_pi_ptr_special by auto. simpl.
  change (sizeof tschar) with 1. rewrite Z.mul_1_l. auto.
Qed.

Lemma isptr_off : forall p i, isptr p -> isptr (offset_val i p).
Proof. intros. destruct p; try contradiction; simpl; auto. Qed.

Lemma byte_signed_eq : forall c z, -128 <= z <= 127 ->
  Int.repr (Byte.signed c) = Int.repr z -> Byte.signed c = z.
Proof.
  intros. pose proof (Byte.signed_range c).
  apply repr_inj_signed; auto; unfold repable_signed;
  change Byte.min_signed with (-128) in *; change Byte.max_signed with 127 in *; rep_lia.
Qed.

Lemma int_eq_true_byte : forall c z, -128 <= z <= 127 ->
  Int.eq (Int.repr (Byte.signed c)) (Int.repr z) = true -> Byte.signed c = z.
Proof.
  intros. pose proof (Int.eq_spec (Int.repr (Byte.signed c)) (Int.repr z)).
  rewrite H0 in H1. apply byte_signed_eq; auto.
Qed.

Lemma int_eq_false_byte : forall c z,
  Int.eq (Int.repr (Byte.signed c)) (Int.repr z) = false -> Byte.signed c <> z.
Proof.
  intros. pose proof (Int.eq_spec (Int.repr (Byte.signed c)) (Int.repr z)).
  rewrite H in H0. intro; subst; auto.
Qed.

Lemma signed_nonzero : forall c z, Byte.signed c = z -> z <> 0 -> c <> Byte.zero.
Proof. intros. intro; subst. auto. Qed.

Definition okp(args : list (list byte)) (ptrs : list val) (v : val) : Prop :=
  v = nullval \/ exists j i, 0 <= j < Zlength ptrs /\ 0 <= i <= Zlength (Znth j args) /\
                             v = offset_val i (Znth j ptrs).

Lemma okp_in : forall args ptrs j i, 0 <= j < Zlength ptrs -> 0 <= i <= Zlength (Znth j args) ->
  okp args ptrs (offset_val i (Znth j ptrs)).
Proof. intros. right. exists j, i. auto. Qed.

Lemma okp_base : forall args (ptrs : list val) j, 0 <= j < Zlength ptrs -> Forall isptr ptrs ->
  okp args ptrs (Znth j ptrs).
Proof.
  intros. right. exists j, 0. split; auto. split; [list_solve | ].
  assert (isptr (Znth j ptrs)) by (apply Forall_Znth; auto).
  destruct (Znth j ptrs); try contradiction. simpl. rewrite Ptrofs.add_zero. auto.
Qed.

Lemma notin_sublist : forall (x : byte) lo hi l, ~ In x l -> ~ In x (sublist lo hi l).
Proof. intros. intro HI. apply H. eapply sublist.sublist_In; eauto. Qed.

Definition apre (args : list (list byte)) (ptrs : list val) (j i : Z) : mpred :=
  !! (field_compatible (tarray tschar (Zlength (Znth j args) + 1)) [] (Znth j ptrs) /\
      ~ In Byte.zero (Znth j args)) &&
  (data_at Ews (tarray tschar i) (map Vbyte (sublist 0 i (Znth j args ++ [Byte.zero])))
     (Znth j ptrs) * arest args ptrs j).

Lemma args_pred_sub : forall args ptrs j i,
  Zlength args = Zlength ptrs -> 0 <= j < Zlength args -> 0 <= i <= Zlength (Znth j args) ->
  args_pred args ptrs =
  cstring Ews (sublist i (Zlength (Znth j args)) (Znth j args)) (offset_val i (Znth j ptrs)) *
  apre args ptrs j i.
Proof.
  intros. rewrite (args_pred_open args ptrs j) by auto. unfold apre, cstring.
  assert (E1 : Zlength (sublist i (Zlength (Znth j args)) (Znth j args)) + 1 =
               Zlength (Znth j args) + 1 - i) by list_solve.
  assert (E2 : sublist i (Zlength (Znth j args)) (Znth j args) ++ [Byte.zero] =
               sublist i (Zlength (Znth j args) + 1) (Znth j args ++ [Byte.zero])) by list_solve.
  rewrite E1, E2.
  apply pred_ext.
  - Intros.
    apply derives_trans with
      (!! field_compatible (tarray tschar (Zlength (Znth j args) + 1)) [] (Znth j ptrs) &&
       (data_at Ews (tarray tschar (Zlength (Znth j args) + 1))
          (map Vbyte (Znth j args ++ [Byte.zero])) (Znth j ptrs) * arest args ptrs j)).
    { apply andp_right; [ entailer! | apply derives_refl ]. }
    Intros.
    rewrite (str_split Ews (Zlength (Znth j args) + 1) (Znth j args ++ [Byte.zero])
               (Znth j ptrs) i) by (auto; list_solve).
    entailer!. eapply notin_sublist; eauto.
  - Intros.
    rewrite (str_split Ews (Zlength (Znth j args) + 1) (Znth j args ++ [Byte.zero])
               (Znth j ptrs) i) by (auto; list_solve).
    entailer!.
Qed.

Lemma args_pred_unsub : forall args ptrs j i,
  Zlength args = Zlength ptrs -> 0 <= j < Zlength args -> 0 <= i <= Zlength (Znth j args) ->
  cstring Ews (sublist i (Zlength (Znth j args)) (Znth j args)) (offset_val i (Znth j ptrs)) *
  apre args ptrs j i |-- args_pred args ptrs.
Proof. intros. rewrite (args_pred_sub args ptrs j i) by auto. auto. Qed.

Lemma okp_valid : forall args ptrs v, Zlength args = Zlength ptrs -> okp args ptrs v ->
  args_pred args ptrs |-- valid_pointer v.
Proof.
  intros. destruct H0 as [-> | (j & i & Hj & Hi & ->)].
  - apply valid_pointer_null.
  - rewrite (args_pred_sub args ptrs j i) by lia.
    apply sepcon_valid_pointer1. unfold cstring. Intros.
    apply data_at_valid_ptr.
    + apply readable_nonidentity. auto.
    + rewrite sizeof_tarray_tschar by list_solve. list_solve.
Qed.
#[export] Hint Resolve okp_valid : valid_pointer.

#[export] Hint Resolve FILE_handle_valid : valid_pointer.

Lemma byte_range : forall c, -128 <= Byte.signed c <= 127.
Proof.
  intros. pose proof (Byte.signed_range c).
  change Byte.min_signed with (-128) in *. change Byte.max_signed with 127 in *. lia.
Qed.

Ltac fwdc := forward; try solve [entailer!; list_solve].

Lemma argv_tc :forall (ptrs : list val) k, Forall isptr ptrs -> 0 <= k < Zlength ptrs ->
  tc_val (tptr tschar) (Znth k (ptrs ++ [nullval])).
Proof.
  intros. rewrite app_Znth1 by lia.
  assert (isptr (Znth k ptrs)) by (apply Forall_Znth; auto; lia).
  destruct (Znth k ptrs); try contradiction; simpl; auto.
Qed.

Lemma lit22_cell : forall gv,
  lit gv ___stringlit_22 v___stringlit_22 = data_at Ers tschar (Vbyte Byte.zero) (gv ___stringlit_22).
Proof.
  intros. unfold lit, cstring. change (lit_bytes v___stringlit_22) with (@nil byte).
  simpl. rewrite prop_true_andp by (intro; auto).
  apply data_at_singleton_array_eq. reflexivity.
Qed.

Lemma globs_fold :forall gv, hp_ok gv ->
  lit gv ___stringlit_14 v___stringlit_14 * lit gv ___stringlit_23 v___stringlit_23 *
  lit gv ___stringlit_25 v___stringlit_25 * lit gv ___stringlit_1 v___stringlit_1 *
  lit gv ___stringlit_24 v___stringlit_24 * lit gv ___stringlit_21 v___stringlit_21 *
  lit gv ___stringlit_19 v___stringlit_19 * lit gv ___stringlit_26 v___stringlit_26 *
  lit gv ___stringlit_27 v___stringlit_27 * lit gv ___stringlit_15 v___stringlit_15 *
  lit gv ___stringlit_16 v___stringlit_16 * lit gv ___stringlit_20 v___stringlit_20 *
  lit gv ___stringlit_18 v___stringlit_18 * lit gv ___stringlit_17 v___stringlit_17 *
  lit gv ___stringlit_13 v___stringlit_13 * lit gv ___stringlit_22 v___stringlit_22 *
  stdin_cell gv * stdout_cell gv * stderr_cell gv * globs_other gv |-- globs gv.
Proof. intros. rewrite (globs_split gv H). unfold globs_needed. auto. Qed.

Definition gwo (gv : globals) : mpred :=
  lit gv ___stringlit_14 v___stringlit_14 * lit gv ___stringlit_23 v___stringlit_23 *
  lit gv ___stringlit_25 v___stringlit_25 *
  lit gv ___stringlit_24 v___stringlit_24 * lit gv ___stringlit_21 v___stringlit_21 *
  lit gv ___stringlit_19 v___stringlit_19 * lit gv ___stringlit_26 v___stringlit_26 *
  lit gv ___stringlit_27 v___stringlit_27 * lit gv ___stringlit_15 v___stringlit_15 *
  lit gv ___stringlit_16 v___stringlit_16 * lit gv ___stringlit_20 v___stringlit_20 *
  lit gv ___stringlit_18 v___stringlit_18 * lit gv ___stringlit_17 v___stringlit_17 *
  lit gv ___stringlit_13 v___stringlit_13 * lit gv ___stringlit_22 v___stringlit_22 *
  stdin_cell gv * stdout_cell gv * globs_other gv.

Lemma globs_oom : forall gv, hp_ok gv -> globs gv = oom gv * gwo gv.
Proof.
  intros. rewrite (globs_split gv H). unfold globs_needed, oom, gwo.
  apply pred_ext; cancel.
Qed.

Lemma globs_oom_fold : forall gv, hp_ok gv -> oom gv * gwo gv |-- globs gv.
Proof. intros. rewrite (globs_oom gv H). auto. Qed.

Lemma body_huffcode_main : semax_body Vprog Gprog f_huffcode_main huffcode_main_spec.
Proof.
  start_function.
  change (globvars2pred gv (prog_vars prog)) with (globs gv).
  get_hp_ok gv.
  assert_PROP (Forall isptr ptrs) as Hptrs
    by (sep_apply (args_pred_isptr args ptrs ltac:(lia)); entailer!).
  rewrite (globs_split gv HPOK). unfold globs_needed. Intros.
  unfold stdin_cell, stdout_cell.
  do 10 forward.
  fold (stdin_cell gv). fold (stdout_cell gv).
  sep_apply (globs_fold gv HPOK).
  forward.
  forward_loop (EX k : Z, EX mz : Z, EX cz : Z, EX fin : val, EX fout : val, EX a : val,
    PROP (1 <= k <= Z.max 1 argc; okp args ptrs fin; okp args ptrs fout; okp args ptrs a)
    LOCAL (temp _k (Vint (Int.repr k)); temp _arg a; temp _rc (Vint (Int.repr 0));
           temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
           temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
           temp _file_out fout; temp _file_in fin;
           temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
           gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
    SEP (globs gv; mem_mgr gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs))
  continue: (EX k : Z, EX mz : Z, EX cz : Z, EX fin : val, EX fout : val, EX a : val,
    PROP (1 <= k < argc; okp args ptrs fin; okp args ptrs fout; okp args ptrs a)
    LOCAL (temp _k (Vint (Int.repr k)); temp _arg a; temp _rc (Vint (Int.repr 0));
           temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
           temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
           temp _file_out fout; temp _file_in fin;
           temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
           gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
    SEP (globs gv; mem_mgr gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs))
  break: (EX mz : Z, EX cz : Z, EX fin : val, EX fout : val, EX a : val,
    PROP (okp args ptrs fin; okp args ptrs fout; okp args ptrs a)
    LOCAL (temp _arg a; temp _rc (Vint (Int.repr 0));
           temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
           temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
           temp _file_out fout; temp _file_in fin;
           temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
           gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
    SEP (globs gv; mem_mgr gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
  { Exists 1 0 1 nullval nullval nullval. entailer!. unfold okp; auto. }
  { Intros k mz cz fin fout a.
    forward_if (EX b1 : bool,
      PROP (b1 = true -> k < argc /\ Byte.signed (Znth 0 (Znth k args ++ [Byte.zero])) = 45)
      LOCAL (temp _t'1 (bool2val b1);
           temp _k (Vint (Int.repr k)); temp _arg a; temp _rc (Vint (Int.repr 0));
           temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
           temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
           temp _file_out fout; temp _file_in fin;
           temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
           gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
      SEP (globs gv; mem_mgr gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
    - forward. { entailer!. apply argv_tc; auto; lia. }
      rewrite app_Znth1 by lia.
      rewrite (args_pred_open args ptrs k) by lia. Intros.
      fwdc. fwdc.
      Exists (Int.eq (Int.repr (Byte.signed (Znth 0 (Znth k args ++ [Byte.zero])))) (Int.repr 45)).
      rewrite (args_pred_open args ptrs k) by lia.
      entailer!.
      split; auto. apply int_eq_true_byte; auto; lia.
    - forward. Exists false. entailer!.
    - Intros b1.
      forward_if (EX b2 : bool,
        PROP (b2 = true -> k < argc /\ 0 < Zlength (Znth k args) /\
                           Znth 1 (Znth k args ++ [Byte.zero]) <> Byte.zero)
        LOCAL (temp _t'2 (bool2val b2);
           temp _k (Vint (Int.repr k)); temp _arg a; temp _rc (Vint (Int.repr 0));
           temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
           temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
           temp _file_out fout; temp _file_in fin;
           temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
           gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
        SEP (globs gv; mem_mgr gv;
           data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
           args_pred args ptrs)).
      + destruct (H6 H7) as [Hk H45].
        assert (Hlen : 0 < Zlength (Znth k args)).
        { apply (ch_nonzero (Znth k args) 0); [list_solve | ].
          apply (signed_nonzero _ 45); auto; lia. }
        forward. { entailer!. apply argv_tc; auto; lia. }
        rewrite app_Znth1 by lia.
        rewrite (args_pred_open args ptrs k) by lia. Intros.
        fwdc. fwdc.
        Exists (negb (Int.eq (Int.repr (Byte.signed (Znth 1 (Znth k args ++ [Byte.zero])))) (Int.repr 0))).
        rewrite (args_pred_open args ptrs k) by lia.
        entailer!.
        split; [lia | split; [lia | ]].
        destruct (Int.eq _ _) eqn:E; try discriminate.
        apply int_eq_false_byte in E. intro HZ. rewrite HZ in E. apply E; reflexivity.
      + forward. Exists false. entailer!.
      + Intros b2.
        forward_if; [ | forward; Exists mz cz fin fout a; entailer! ].
        destruct (H7 H8) as (Hk & Hlen & H1nz). clear H6.
        assert (Hlen2 : 1 < Zlength (Znth k args)) by (apply ch_nonzero; auto; lia).
        forward. { entailer!. apply argv_tc; auto; lia. }
        rewrite app_Znth1 by lia.
        assert (Hpk : isptr (Znth k ptrs)) by (apply Forall_Znth; auto; lia).
        forward.
        rewrite add_ptr_tschar by (auto; rep_lia).
        rewrite (args_pred_open args ptrs k) by lia. Intros.
        assert_PROP (field_compatible (tarray tschar (Zlength (Znth k args) + 1)) []
                       (Znth k ptrs)) as FC by entailer!.
        rewrite (str_split Ews _ _ (Znth k ptrs) 1) by (auto; list_solve). Intros.
        fwdc.
        forward_if (EX b3 : bool,
          PROP ()
          LOCAL (temp _t'3 (bool2val b3); temp _p (offset_val 1 (Znth k ptrs));
             temp _k (Vint (Int.repr k)); temp _arg a; temp _rc (Vint (Int.repr 0));
             temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
             temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
             temp _file_out fout; temp _file_in fin;
             temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
             gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
          SEP (globs gv; mem_mgr gv;
             data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
             data_at Ews (tarray tschar 1)
               (map Vbyte (sublist 0 1 (Znth k args ++ [Byte.zero]))) (Znth k ptrs);
             data_at Ews (tarray tschar (Zlength (Znth k args) + 1 - 1))
               (map Vbyte (sublist 1 (Zlength (Znth k args) + 1) (Znth k args ++ [Byte.zero])))
               (offset_val 1 (Znth k ptrs));
             arest args ptrs k)).
        { fwdc. fwdc. Exists (Int.eq (Int.repr (Byte.signed (Znth 1 (sublist 1 (Zlength (Znth k args) + 1) (Znth k args ++ [Byte.zero]))))) (Int.repr 0)).
          entailer!. }
        { forward. Exists false. entailer!. }
        Intros b3.
        sep_apply (str_join Ews (Zlength (Znth k args) + 1) (Znth k args ++ [Byte.zero])
                     (Znth k ptrs) 1 ltac:(list_solve) ltac:(list_solve) FC).
        sep_apply (args_pred_close args ptrs k ltac:(lia) ltac:(lia) H6).
        forward_if.
        { forward. Exists mz cz fin fout a. entailer!. }
        forward_loop (EX k' : Z, EX i : Z, EX bp : bool, EX mz' : Z, EX cz' : Z,
                      EX fin' : val, EX fout' : val, EX a' : val,
          PROP (1 <= k' < argc; bp = false -> 1 <= i <= Zlength (Znth k' args);
                okp args ptrs fin'; okp args ptrs fout'; okp args ptrs a')
          LOCAL (temp _p (if bp then gv ___stringlit_22 else offset_val i (Znth k' ptrs));
             temp _k (Vint (Int.repr k')); temp _arg a'; temp _rc (Vint (Int.repr 0));
             temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
             temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
             temp _file_out fout'; temp _file_in fin';
             temp _compress (Vint (Int.repr cz')); temp _memory (Vint (Int.repr mz'));
             gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
          SEP (args_pred args ptrs; globs gv; mem_mgr gv;
             data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv))
        break: (EX k' : Z, EX mz' : Z, EX cz' : Z, EX fin' : val, EX fout' : val, EX a' : val,
          PROP (1 <= k' < argc; okp args ptrs fin'; okp args ptrs fout'; okp args ptrs a')
          LOCAL (temp _k (Vint (Int.repr k')); temp _arg a'; temp _rc (Vint (Int.repr 0));
             temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
             temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
             temp _file_out fout'; temp _file_in fin';
             temp _compress (Vint (Int.repr cz')); temp _memory (Vint (Int.repr mz'));
             gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
          SEP (globs gv; mem_mgr gv;
             data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
             args_pred args ptrs)).
        { Exists k 1 false mz cz fin fout a. entailer!. }
        { Intros k' i bp mz' cz' fin' fout' a'.
          destruct bp.
          - rewrite (globs_split gv HPOK). unfold globs_needed. rewrite lit22_cell. Intros.
            forward.
            forward_if.
            + exfalso. match goal with Hz : Byte.zero <> Byte.zero |- _ => apply Hz; reflexivity end.
            + rewrite <- lit22_cell. sep_apply (globs_fold gv HPOK).
              forward. Exists k' mz' cz' fin' fout' a'. entailer!.
          - match goal with Hb : false = false -> _ |- _ => specialize (Hb eq_refl) end.
            assert (Hpk' : isptr (Znth k' ptrs)) by (apply Forall_Znth; auto; lia).
            rewrite (args_pred_open args ptrs k') by lia. Intros.
            assert_PROP (field_compatible (tarray tschar (Zlength (Znth k' args) + 1)) []
                           (Znth k' ptrs)) as FC' by entailer!.
            rewrite (str_cell_split Ews (Zlength (Znth k' args) + 1) (Znth k' args ++ [Byte.zero])
                       (Znth k' ptrs) i) by (auto; list_solve). Intros.
            forward.
            forward_if.
            + forward. forward.
              rewrite add_ptr_tschar by (auto using isptr_off; rep_lia).
              rewrite offset_offset_val.
              forward.
              assert (Hci : i < Zlength (Znth k' args)) by (apply ch_nonzero; auto; lia).
              sep_apply (str_cell_join Ews (Zlength (Znth k' args) + 1) (Znth k' args ++ [Byte.zero])
                       (Znth k' ptrs) i ltac:(list_solve) ltac:(list_solve) FC').
              sep_apply (args_pred_close args ptrs k' ltac:(lia) ltac:(lia) ltac:(assumption)).
              forward_if (EX b6 : bool,
                PROP (b6 = true -> Byte.signed (Znth i (Znth k' args ++ [Byte.zero])) = 105 \/
                                   Byte.signed (Znth i (Znth k' args ++ [Byte.zero])) = 111)
                LOCAL (temp _t'6 (bool2val b6);
                   temp _opt (Vbyte (Znth i (Znth k' args ++ [Byte.zero])));
                   temp _p (offset_val (i + 1) (Znth k' ptrs));
                   temp _k (Vint (Int.repr k')); temp _arg a'; temp _rc (Vint (Int.repr 0));
                   temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
                   temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
                   temp _file_out fout'; temp _file_in fin';
                   temp _compress (Vint (Int.repr cz')); temp _memory (Vint (Int.repr mz'));
                   gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
                SEP (args_pred args ptrs; globs gv; mem_mgr gv;
                   data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv)).
              { forward. Exists true. entailer!. }
              { forward. Exists (Int.eq (Int.repr (Byte.signed (Znth i (Znth k' args ++ [Byte.zero])))) (Int.repr 111)).
                entailer!. right; apply int_eq_true_byte; [lia | assumption]. }
              Intros b6.
              forward_if (EX k2 : Z, EX bp2 : bool, EX j : Z, EX a2 : val, EX optz : Z,
                PROP (1 <= k2 < argc; bp2 = false -> 1 <= j <= Zlength (Znth k2 args);
                      okp args ptrs a2; -128 <= optz <= 127)
                LOCAL (temp _opt (Vint (Int.repr optz));
                   temp _p (if bp2 then gv ___stringlit_22 else offset_val j (Znth k2 ptrs));
                   temp _k (Vint (Int.repr k2)); temp _arg a2; temp _rc (Vint (Int.repr 0));
                   temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
                   temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
                   temp _file_out fout'; temp _file_in fin';
                   temp _compress (Vint (Int.repr cz')); temp _memory (Vint (Int.repr mz'));
                   gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
                SEP (args_pred args ptrs; globs gv; mem_mgr gv;
                   data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv)).
              { (* -i or -o *)
                rewrite (args_pred_open args ptrs k') by lia. Intros.
                rewrite (str_cell_split Ews (Zlength (Znth k' args) + 1) (Znth k' args ++ [Byte.zero])
                       (Znth k' ptrs) (i + 1)) by (auto; list_solve). Intros.
                forward.
                sep_apply (str_cell_join Ews (Zlength (Znth k' args) + 1) (Znth k' args ++ [Byte.zero])
                       (Znth k' ptrs) (i + 1) ltac:(list_solve) ltac:(list_solve) FC').
                sep_apply (args_pred_close args ptrs k' ltac:(lia) ltac:(lia) ltac:(assumption)).
                forward_if (EX k2 : Z, EX a2 : val, EX optz : Z,
                  PROP (1 <= k2 < argc; okp args ptrs a2; -128 <= optz <= 127)
                  LOCAL (temp _opt (Vint (Int.repr optz));
                     temp _p (offset_val (i + 1) (Znth k' ptrs));
                     temp _k (Vint (Int.repr k2)); temp _arg a2; temp _rc (Vint (Int.repr 0));
                     temp _close_out (Vint (Int.repr 0)); temp _close_in (Vint (Int.repr 0));
                     temp _out (gv ___stdout_FILE); temp _in (gv ___stdin_FILE);
                     temp _file_out fout'; temp _file_in fin';
                     temp _compress (Vint (Int.repr cz')); temp _memory (Vint (Int.repr mz'));
                     gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
                  SEP (args_pred args ptrs; globs gv; mem_mgr gv;
                     data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv)).
                - forward. Exists k' (offset_val (i + 1) (Znth k' ptrs))
                    (Byte.signed (Znth i (Znth k' args ++ [Byte.zero]))).
                  entailer!; repeat split; try (apply okp_in; lia); try apply byte_range.
                - forward_if.
                  + forward. forward. forward. { entailer!. apply argv_tc; auto; lia. }
                    rewrite app_Znth1 by lia.
                    Exists (k' + 1) (Znth (k' + 1) ptrs)
                      (Byte.signed (Znth i (Znth k' args ++ [Byte.zero]))).
                    entailer!. apply okp_base; auto; lia.
                  + forward. { entailer!. apply argv_tc; auto; lia. }
                    rewrite app_Znth1 by lia.
                    rewrite (args_pred_open_c args ptrs 0) by lia. Intros.
                    rewrite (globs_split gv HPOK). unfold globs_needed. Intros.
                    change (lit gv ___stringlit_21 v___stringlit_21) with
                      (cstring Ers (lit_bytes v___stringlit_21) (gv ___stringlit_21)).
                    forward_call (Ews, Znth 0 args, Znth 0 ptrs, Ers, lit_bytes v___stringlit_21,
                      gv ___stringlit_21, Byte.signed (Znth i (Znth k' args ++ [Byte.zero])), gv).
                    forward.
                    change (cstring Ers (lit_bytes v___stringlit_21) (gv ___stringlit_21)) with
                      (lit gv ___stringlit_21 v___stringlit_21).
                    sep_apply (globs_fold gv HPOK).
                    sep_apply (args_pred_close_c args ptrs 0 ltac:(lia) ltac:(lia)).
                    Exists k' a' 0. entailer!.
                - Intros k2 a2 optz.
                  forward.
                  Exists k2 true 0 a2 optz. entailer!. }
              { forward. Exists k' false (i + 1) a' (Byte.signed (Znth i (Znth k' args ++ [Byte.zero]))).
                entailer!. }
              Intros k2 bp2 j a2 optz.
              forward_if.
              { forward. forward. Exists k2 j bp2 mz' cz' a2 fout' a2. entailer!. }
              { forward. forward. Exists k2 j bp2 mz' cz' fin' a2 a2. entailer!. }
              { forward. forward. Exists k2 j bp2 mz' 1 fin' fout' a2. entailer!. }
              { forward. forward. Exists k2 j bp2 mz' 0 fin' fout' a2. entailer!. }
              { rewrite (globs_split gv HPOK). unfold globs_needed. Intros.
                unfold stdout_cell. forward.
                forward_call (gv ___stdout_FILE, gv).
                { unfold std_stream; auto. }
                fold (stdout_cell gv). sep_apply (globs_fold gv HPOK).
                forward. Exists (Int.repr 0). unfold globs. entailer!. all: apply derives_refl. }
              { forward. forward. Exists k2 j bp2 1 cz' fin' fout' a2. entailer!. }
              { forward_if (EX b7 : bool,
                  PROP ()
                  LOCAL (temp _t'7 (bool2val b7); temp _opt (Vint (Int.repr optz));
                     temp _k (Vint (Int.repr k2)); gvars gv; temp _argc (Vint (Int.repr argc));
                     temp _argv argv)
                  SEP (args_pred args ptrs; globs gv; mem_mgr gv;
                     data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv)).
                { forward. Exists (negb (Int.eq (Int.repr optz) (Int.repr 0))). entailer!. }
                { forward. Exists false. entailer!. }
                Intros b7.
                forward_if (PROP ()
                  LOCAL (gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
                  SEP (args_pred args ptrs; globs gv; mem_mgr gv;
                     data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv)).
                { forward. { entailer!. apply argv_tc; auto; lia. }
                  rewrite app_Znth1 by lia.
                  rewrite (args_pred_open_c args ptrs 0) by lia. Intros.
                  rewrite (globs_split gv HPOK). unfold globs_needed. Intros.
                  change (lit gv ___stringlit_23 v___stringlit_23) with
                    (cstring Ers (lit_bytes v___stringlit_23) (gv ___stringlit_23)).
                  forward_call (Ews, Znth 0 args, Znth 0 ptrs, Ers, lit_bytes v___stringlit_23,
                    gv ___stringlit_23, optz, gv).
                  change (cstring Ers (lit_bytes v___stringlit_23) (gv ___stringlit_23)) with
                    (lit gv ___stringlit_23 v___stringlit_23).
                  sep_apply (globs_fold gv HPOK).
                  sep_apply (args_pred_close_c args ptrs 0 ltac:(lia) ltac:(lia)).
                  entailer!. }
                { forward. entailer!. }
                rewrite (globs_split gv HPOK). unfold globs_needed. Intros.
                unfold stderr_cell. forward.
                forward_call (gv ___stderr_FILE, gv).
                { unfold std_stream; auto. }
                fold (stderr_cell gv). sep_apply (globs_fold gv HPOK).
                forward. Exists (Int.repr 1). unfold globs. entailer!. all: apply derives_refl. }
            + sep_apply (str_cell_join Ews (Zlength (Znth k' args) + 1) (Znth k' args ++ [Byte.zero])
                       (Znth k' ptrs) i ltac:(list_solve) ltac:(list_solve) FC').
              sep_apply (args_pred_close args ptrs k' ltac:(lia) ltac:(lia) ltac:(assumption)).
              forward. Exists k' mz' cz' fin' fout' a'. entailer!.
        }
  }
  { Intros k' mz' cz' fin' fout' a'. forward. Exists (k' + 1) mz' cz' fin' fout' a'.
    entailer!. }
  Intros mz cz fin fout a.
  assert (HL : Zlength args = Zlength ptrs) by lia.
  forward_if (EX own_i : bool, EX fi : val,
    PROP (fok gv own_i fi)
    LOCAL (temp _in fi; temp _close_in (Vint (Int.repr (if own_i then 1 else 0)));
           temp _rc (Vint (Int.repr 0)); temp _close_out (Vint (Int.repr 0));
           temp _out (gv ___stdout_FILE); temp _file_out fout;
           temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
           gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
    SEP (fh own_i fi; globs gv; mem_mgr gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
  { destruct H2 as [Hfn | (j & i & Hj & Hi & Hfin)].
    { subst fin. contradiction. }
    subst fin.
    rewrite (args_pred_sub args ptrs j i) by lia. Intros.
    rewrite (globs_split gv HPOK). unfold globs_needed. Intros.
    change (lit gv ___stringlit_24 v___stringlit_24) with
      (cstring Ers (lit_bytes v___stringlit_24) (gv ___stringlit_24)).
    forward_call (Ews, Ers, offset_val i (Znth j ptrs), gv ___stringlit_24,
                  sublist i (Zlength (Znth j args)) (Znth j args), lit_bytes v___stringlit_24).
    Intros fi.
    change (cstring Ers (lit_bytes v___stringlit_24) (gv ___stringlit_24)) with
      (lit gv ___stringlit_24 v___stringlit_24).
    sep_apply (globs_fold gv HPOK).
    sep_apply (args_pred_unsub args ptrs j i HL ltac:(lia) ltac:(lia)).
    forward_if (PROP (fi <> nullval)
      LOCAL (temp _in fi; temp _file_in (offset_val i (Znth j ptrs));
             temp _rc (Vint (Int.repr 0)); temp _close_out (Vint (Int.repr 0));
             temp _out (gv ___stdout_FILE); temp _file_out fout;
             temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
             gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
      SEP (FILE_handle fi; globs gv; mem_mgr gv;
           data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
           args_pred args ptrs)).
    { if_tac; [ apply tc_test_null; auto | apply denote_tc_test_eq_split; auto 50 with valid_pointer ]. }
    { rewrite if_true by auto.
      rewrite (args_pred_sub args ptrs j i) by lia. Intros.
      rewrite (globs_split gv HPOK). unfold globs_needed. Intros.
      change (lit gv ___stringlit_25 v___stringlit_25) with
        (cstring Ers (lit_bytes v___stringlit_25) (gv ___stringlit_25)).
      forward_call (Ers, lit_bytes v___stringlit_25, gv ___stringlit_25, Ews,
                    sublist i (Zlength (Znth j args)) (Znth j args), offset_val i (Znth j ptrs), gv).
      change (cstring Ers (lit_bytes v___stringlit_25) (gv ___stringlit_25)) with
        (lit gv ___stringlit_25 v___stringlit_25).
      sep_apply (globs_fold gv HPOK).
      sep_apply (args_pred_unsub args ptrs j i HL ltac:(lia) ltac:(lia)).
      forward. Exists (Int.repr 1). unfold globs. entailer!. all: apply derives_refl. }
    { forward. rewrite if_false by auto. entailer!. }
    forward.
    Exists true fi. unfold fh. entailer!. }
  { forward. Exists false (gv ___stdin_FILE). unfold fh. entailer!.
    try (intro; unfold std_stream; auto). }
  Intros own_i fi.
  forward_if (EX own_o : bool, EX fo : val,
    PROP (fok gv own_o fo)
    LOCAL (temp _out fo; temp _close_out (Vint (Int.repr (if own_o then 1 else 0)));
           temp _in fi; temp _close_in (Vint (Int.repr (if own_i then 1 else 0)));
           temp _rc (Vint (Int.repr 0));
           temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
           gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
    SEP (fh own_o fo; fh own_i fi; globs gv; mem_mgr gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
  { destruct H3 as [Hfn | (j & i & Hj & Hi & Hfout)].
    { subst fout. contradiction. }
    subst fout.
    rewrite (args_pred_sub args ptrs j i) by lia. Intros.
    rewrite (globs_split gv HPOK). unfold globs_needed. Intros.
    change (lit gv ___stringlit_26 v___stringlit_26) with
      (cstring Ers (lit_bytes v___stringlit_26) (gv ___stringlit_26)).
    forward_call (Ews, Ers, offset_val i (Znth j ptrs), gv ___stringlit_26,
                  sublist i (Zlength (Znth j args)) (Znth j args), lit_bytes v___stringlit_26).
    Intros fo.
    change (cstring Ers (lit_bytes v___stringlit_26) (gv ___stringlit_26)) with
      (lit gv ___stringlit_26 v___stringlit_26).
    sep_apply (globs_fold gv HPOK).
    sep_apply (args_pred_unsub args ptrs j i HL ltac:(lia) ltac:(lia)).
    forward_if (PROP (fo <> nullval)
      LOCAL (temp _out fo; temp _file_out (offset_val i (Znth j ptrs));
             temp _in fi; temp _close_in (Vint (Int.repr (if own_i then 1 else 0)));
             temp _rc (Vint (Int.repr 0)); temp _close_out (Vint (Int.repr 0));
             temp _compress (Vint (Int.repr cz)); temp _memory (Vint (Int.repr mz));
             gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
      SEP (FILE_handle fo; fh own_i fi; globs gv; mem_mgr gv;
           data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
           args_pred args ptrs)).
    { if_tac; [ apply tc_test_null; auto | apply denote_tc_test_eq_split; auto 50 with valid_pointer ]. }
    { rewrite if_true by auto.
      rewrite (args_pred_sub args ptrs j i) by lia. Intros.
      rewrite (globs_split gv HPOK). unfold globs_needed. Intros.
      change (lit gv ___stringlit_27 v___stringlit_27) with
        (cstring Ers (lit_bytes v___stringlit_27) (gv ___stringlit_27)).
      forward_call (Ers, lit_bytes v___stringlit_27, gv ___stringlit_27, Ews,
                    sublist i (Zlength (Znth j args)) (Znth j args), offset_val i (Znth j ptrs), gv).
      change (cstring Ers (lit_bytes v___stringlit_27) (gv ___stringlit_27)) with
        (lit gv ___stringlit_27 v___stringlit_27).
      sep_apply (globs_fold gv HPOK).
      sep_apply (args_pred_unsub args ptrs j i HL ltac:(lia) ltac:(lia)).
      forward_if (PROP ()
        LOCAL (gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
        SEP (globs gv; mem_mgr gv;
             data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
             args_pred args ptrs)).
      { destruct own_i; [ | contradiction ].
        unfold fh. forward_call fi. entailer!. }
      { destruct own_i; [ discriminate | ].
        forward. unfold fh. entailer!. }
      forward. Exists (Int.repr 1). unfold globs. entailer!. all: apply derives_refl. }
    { forward. rewrite if_false by auto. entailer!. }
    forward.
    Exists true fo. change (fh true fo) with (FILE_handle fo). entailer!. }
  { forward. Exists false (gv ___stdout_FILE). change (fh false (gv ___stdout_FILE)) with (@emp mpred _ _). entailer!.
    try (intro; unfold std_stream; auto). }
  Intros own_o fo.
  rewrite (globs_oom gv HPOK). Intros.
  forward_if (EX r : int,
    PROP ()
    LOCAL (temp _rc (Vint r); temp _out fo; temp _close_out (Vint (Int.repr (if own_o then 1 else 0)));
           temp _in fi; temp _close_in (Vint (Int.repr (if own_i then 1 else 0)));
           gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
    SEP (fh own_o fo; fh own_i fi; oom gv; mem_mgr gv; gwo gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
  { forward_if (EX r : int,
      PROP ()
      LOCAL (temp _t'10 (Vint r); temp _out fo;
             temp _close_out (Vint (Int.repr (if own_o then 1 else 0)));
             temp _in fi; temp _close_in (Vint (Int.repr (if own_i then 1 else 0)));
             gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
      SEP (fh own_o fo; fh own_i fi; oom gv; mem_mgr gv; gwo gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
    { forward_call (own_i, fi, own_o, fo, gv). Intros r. forward. Exists r. entailer!. }
    { forward_call (own_i, fi, own_o, fo, gv). Intros r. forward. Exists r. entailer!. }
    Intros r. forward. Exists r. entailer!. }
  { forward_if (EX r : int,
      PROP ()
      LOCAL (temp _rc (Vint r); temp _out fo;
             temp _close_out (Vint (Int.repr (if own_o then 1 else 0)));
             temp _in fi; temp _close_in (Vint (Int.repr (if own_i then 1 else 0)));
             gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
      SEP (fh own_o fo; fh own_i fi; oom gv; mem_mgr gv; gwo gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
    { forward_call (own_i, fi, own_o, fo, gv). Intros r. forward. Exists r. entailer!. }
    { forward_call (own_i, fi, own_o, fo, gv). Intros r. forward. Exists r. entailer!. }
    }
  Intros r.
  forward_if (PROP ()
    LOCAL (temp _rc (Vint r); temp _out fo;
           temp _close_out (Vint (Int.repr (if own_o then 1 else 0)));
           gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
    SEP (fh own_o fo; oom gv; mem_mgr gv; gwo gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
  { destruct own_i; [ | contradiction ].
    unfold fh at 2. forward_call fi. entailer!. }
  { destruct own_i; [ discriminate | ].
    forward. unfold fh at 2. entailer!. }
  forward_if (PROP ()
    LOCAL (temp _rc (Vint r); gvars gv; temp _argc (Vint (Int.repr argc)); temp _argv argv)
    SEP (oom gv; mem_mgr gv; gwo gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
  { destruct own_o; [ | contradiction ].
    unfold fh. forward_call fo. entailer!. }
  { destruct own_o; [ discriminate | ].
    forward. unfold fh. entailer!. }
  sep_apply (globs_oom_fold gv HPOK). forward. Exists r. unfold globs.
  entailer!. all: apply derives_refl.
Qed.

(* ---------- memory_decode_file / memory_encode_file ---------- *)
Lemma fc0_schar_uchar : forall n k p,
  field_compatible0 (tarray tschar n) (SUB k) p <-> field_compatible0 (tarray tuchar n) (SUB k) p.
Proof.
  intros. split; intros (A1 & A2 & A3 & A4 & A5);
  (split; [exact A1 | split; [reflexivity | split; [exact A3 | split; [ | exact A5]]]]);
  destruct p; try contradiction; hnf in A4 |- *;
  apply align_compatible_rec_Tarray; intros;
  apply align_compatible_rec_Tarray_inv with (i := i0) in A4; auto;
  eapply align_compatible_rec_by_value_inv in A4; try reflexivity;
  eapply align_compatible_rec_by_value; try reflexivity; apply A4.
Qed.

Lemma fa0_eq : forall n k p,
  field_address0 (tarray tschar n) (SUB k) p = field_address0 (tarray tuchar n) (SUB k) p.
Proof.
  intros. unfold field_address0.
  destruct (field_compatible0_dec (tarray tschar n) (SUB k) p) as [A | A];
  destruct (field_compatible0_dec (tarray tuchar n) (SUB k) p) as [B | B]; auto.
  - exfalso. apply B. apply fc0_schar_uchar. auto.
  - exfalso. apply A. apply fc0_schar_uchar. auto.
Qed.

Lemma undef_conv : forall sh m p, 0 <= m < Ptrofs.modulus ->
  data_at sh (tarray tschar m) (Zrepeat Vundef m) p =
  data_at sh (tarray tuchar m) (Zrepeat Vundef m) p.
Proof.
  intros.
  change (data_at sh (tarray tschar m) (Zrepeat Vundef m) p) with (data_at_ sh (tarray tschar m) p).
  change (data_at sh (tarray tuchar m) (Zrepeat Vundef m) p) with (data_at_ sh (tarray tuchar m) p).
  rewrite <- memory_block_data_at__tarray_tschar_eq by auto.
  rewrite <- memory_block_data_at__tarray_tuchar_eq by auto.
  auto.
Qed.

Lemma fread_conv : forall sh n (bs : list byte) m p,
  Zlength bs + m = n -> 0 <= m -> n < Ptrofs.modulus ->
  data_at sh (tarray tschar n) (map Vbyte bs ++ Zrepeat Vundef m) p =
  data_at sh (tarray tuchar n) (map Vubyte bs ++ Zrepeat Vundef m) p.
Proof.
  intros.
  pose proof (Zlength_nonneg bs).
  rewrite (split2_data_at_Tarray_app (Zlength bs) n sh tschar (map Vbyte bs) (Zrepeat Vundef m))
    by (first [ rewrite Zlength_map; auto | rewrite Zlength_Zrepeat; lia ]).
  rewrite (split2_data_at_Tarray_app (Zlength bs) n sh tuchar (map Vubyte bs) (Zrepeat Vundef m))
    by (first [ rewrite Zlength_map; auto | rewrite Zlength_Zrepeat; lia ]).
  rewrite data_at_tarray_tschar_tuchar. f_equal.
  rewrite fa0_eq. replace (n - Zlength bs) with m by lia.
  apply undef_conv. lia.
Qed.

Lemma uarr_app : forall sh n (l1 l2 : list (reptype tuchar)) p,
  Zlength l1 + Zlength l2 = n ->
  data_at sh (tarray tuchar n) (l1 ++ l2) p =
  data_at sh (tarray tuchar (Zlength l1)) l1 p *
  data_at sh (tarray tuchar (Zlength l2)) l2
    (field_address0 (tarray tuchar n) (SUB (Zlength l1)) p).
Proof.
  intros. assert (HH : Zlength l2 = n - Zlength l1) by lia.
  rewrite (split2_data_at_Tarray_app (Zlength l1) n sh tuchar l1 l2)
    by first [reflexivity | exact HH].
  replace (n - Zlength l1) with (Zlength l2) by lia. auto.
Qed.


Lemma data_at_size_eq : forall sh t n m (l : list (reptype t)) p, n = m ->
  data_at sh (tarray t n) l p |-- data_at sh (tarray t m) l p.
Proof. intros. subst. auto. Qed.

Lemma join_free : forall sh n (bl : list byte) m p, Zlength bl + m = n -> 0 <= m ->
  data_at sh (tarray tuchar (Zlength bl)) (map Vubyte bl) p *
  data_at sh (tarray tuchar m) (Zrepeat Vundef m)
    (field_address0 (tarray tuchar n) (SUB (Zlength bl)) p)
  |-- data_at_ sh (tarray tuchar n) p.
Proof.
  intros. eapply derives_trans; [ | apply data_at_data_at_ ].
  rewrite (uarr_app sh n (map Vubyte bl) (Zrepeat Vundef m) p) by list_solve.
  rewrite Zlength_map, Zlength_Zrepeat by lia. auto.
Qed.

Ltac dead_if :=
  first [ discriminate | contradiction
        | (exfalso; match goal with Hx : ?x <> ?x |- _ => apply Hx; reflexivity end)
        | (exfalso; match goal with Hx : typed_true _ _ |- _ => inv Hx end)
        | (exfalso; match goal with Hx : typed_false _ _ |- _ => inv Hx end) ].

Lemma buf_resize : forall sh n (bl : list byte) m p, Zlength bl + m = n -> 0 <= m ->
  data_at sh (tarray tuchar n) (map Vubyte bl ++ Zrepeat Vundef m) p
  |-- data_at sh (tarray tuchar (Zlength bl + Zlength (Zrepeat Vundef m)))
        (map Vubyte bl ++ Zrepeat Vundef m) p.
Proof. intros. apply data_at_size_eq. list_solve. Qed.

Lemma buf_unresize : forall sh n (bl : list byte) m p, Zlength bl + m = n -> 0 <= m ->
  data_at sh (tarray tuchar (Zlength bl + Zlength (Zrepeat Vundef m)))
    (map Vubyte bl ++ Zrepeat Vundef m) p
  |-- data_at_ sh (tarray tuchar n) p.
Proof.
  intros. eapply derives_trans; [ apply data_at_size_eq | apply data_at_data_at_ ].
  list_solve.
Qed.

Lemma cur_add : forall c k, 0 <= c <= Int.max_unsigned -> 0 <= k <= Int.max_unsigned ->
  c + k <= Int.max_unsigned ->
  Int.repr (Int64.unsigned (Int64.add (Int64.repr (Int.unsigned (Int.repr c))) (Int64.repr k))) =
  Int.repr (c + k).
Proof.
  intros. rewrite Int.unsigned_repr by rep_lia. unfold Int64.add.
  rewrite !(Int64.unsigned_repr c), !(Int64.unsigned_repr k) by rep_lia.
  rewrite Int64.unsigned_repr by rep_lia. auto.
Qed.

Lemma body_memory_decode_file : semax_body Vprog Gprog f_memory_decode_file memory_decode_file_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward. forward.
  forward_loop (EX bytes : list byte, EX b : val,
    PROP (Zlength bytes <= Int.max_unsigned - 1024; b = nullval -> bytes = [])
    LOCAL (temp _inc (Vint (Int.repr 1024)); temp _cur (Vint (Int.repr (Zlength bytes)));
     temp _len (Vint (Int.repr (Zlength bytes))); temp _buf b;
     lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
     gvars gv; temp _in fi; temp _out fo)
    SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
     data_at Tsh (tptr tuchar) nullval v_bufout;
     mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
     if eq_dec b nullval then emp
     else malloc_token Ews (tarray tuchar (Zlength bytes)) b *
          data_at Ews (tarray tuchar (Zlength bytes)) (map Vubyte bytes) b))
  continue: (EX bytes : list byte, EX nb : list byte, EX b : val,
    PROP (Zlength bytes <= Int.max_unsigned - 1024; 0 <= Zlength nb <= 1024; isptr b)
    LOCAL (temp _n (Vlong (Int64.repr (Zlength nb)));
     temp _inc (Vint (Int.repr 1024));
     temp _cur (Vint (Int.repr (Zlength bytes + Zlength nb)));
     temp _len (Vint (Int.repr (Zlength bytes + 1024))); temp _buf b;
     lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
     gvars gv; temp _in fi; temp _out fo)
    SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
     data_at Tsh (tptr tuchar) nullval v_bufout;
     mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
     malloc_token Ews (tarray tuchar (Zlength bytes + 1024)) b;
     data_at Ews (tarray tuchar (Zlength bytes + 1024))
       (map Vubyte (bytes ++ nb) ++ Zrepeat Vundef (1024 - Zlength nb)) b))
  break: (EX bytes : list byte, EX nb : list byte, EX b : val,
    PROP (Zlength bytes <= Int.max_unsigned - 1024; 0 <= Zlength nb <= 1024; isptr b;
          Zlength nb = 1024 -> Int.max_unsigned - 1024 < Zlength bytes + 1024)
    LOCAL (temp _n (Vlong (Int64.repr (Zlength nb)));
     temp _inc (Vint (Int.repr 1024));
     temp _cur (Vint (Int.repr (Zlength bytes + Zlength nb)));
     temp _len (Vint (Int.repr (Zlength bytes + 1024))); temp _buf b;
     lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
     gvars gv; temp _in fi; temp _out fo)
    SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
     data_at Tsh (tptr tuchar) nullval v_bufout;
     mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
     malloc_token Ews (tarray tuchar (Zlength bytes + 1024)) b;
     data_at Ews (tarray tuchar (Zlength bytes + 1024))
       (map Vubyte (bytes ++ nb) ++ Zrepeat Vundef (1024 - Zlength nb)) b)).
  { Exists (@nil byte) nullval. rewrite if_true by auto. entailer!. rewrite Zlength_nil. rep_lia. }
  { Intros bytes b.
    forward.
    forward_call (existT (fun t => list (reptype t)) tuchar (map Vubyte bytes), b,
                  Zlength bytes, Zlength bytes + 1024, gv).
    { simpl projT1. simpl projT2. cancel. }
    { simpl projT2. split; [rep_lia | ].
      intro Hb. specialize (H2 Hb). subst bytes. auto. }
    Intros q. simpl projT1. simpl projT2.
    rewrite add_repr.
    forward_if.
    { if_tac; [ apply tc_test_null; auto | ].
      apply denote_tc_test_eq_split; [ | apply valid_pointer_null ].
      auto 50 with valid_pointer. }
    { rewrite if_true by auto.
      forward_if (PROP ()
        LOCAL (lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
               gvars gv; temp _in fi; temp _out fo)
        SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
             data_at Tsh (tptr tuchar) nullval v_bufout;
             mem_mgr gv; oom gv; fh own_i fi; fh own_o fo)).
      { if_tac; [ apply tc_test_null; auto | ].
        apply denote_tc_test_eq_split; [ | apply valid_pointer_null ].
        auto 50 with valid_pointer. }
      { forward_call (tarray tuchar (Zlength bytes), b, gv).
        { rewrite !if_false by (intro; subst; contradiction).
          sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength bytes))). cancel. }
        entailer!. }
      { forward. rewrite if_true by auto. entailer!. }
      forward. Exists (Int.repr 1). entailer!. }
    rewrite if_false by auto.
    Intros.
    rewrite Z.min_l by lia. rewrite sublist_same by list_solve.
    replace (Zlength bytes + 1024 - Zlength bytes) with 1024 by lia.
    change (default_val tuchar) with Vundef.
    forward.
    assert_PROP (field_compatible (tarray tuchar (Zlength bytes + 1024)) [] q) as FCq
      by entailer!.
    assert_PROP (isptr q) as Pq by entailer!.
    rewrite (uarr_app Ews (Zlength bytes + 1024) _ _ q)
      by list_solve.
    rewrite Zlength_map, Zlength_Zrepeat by lia.
    Intros.
    assert (FA : field_address0 (tarray tuchar (Zlength bytes + 1024)) (SUB (Zlength bytes)) q =
                 offset_val (Zlength bytes) q).
    { rewrite arr_field_address0 by (auto; list_solve). simpl. f_equal. lia. }
    rewrite FA.
    rewrite <- undef_conv by rep_lia.
    change (data_at Ews (tarray tschar 1024) (Zrepeat Vundef 1024) (offset_val (Zlength bytes) q))
      with (data_at_ Ews (tarray tschar 1024) (offset_val (Zlength bytes) q)).
    sep_apply (fh_pre gv own_i fi H).
    forward_call (offset_val (Zlength bytes) q, 1, 1024, fi, own_i, gv).
    Intros vret. destruct vret as [k nb]. simpl fst in *. simpl snd in *.
    change (if own_i then FILE_handle fi else emp) with (fh own_i fi).
    rewrite Vptrofs_long.
    rewrite !Z.mul_1_l. rewrite Z.mul_1_r in *.
    rewrite (fread_conv Ews 1024 _ (1024 - k) (offset_val (Zlength bytes) q))
      by (first [lia | rep_lia]).
    forward.
    subst k.
    Exists bytes nb q.
    rewrite cur_add by (pose proof (Zlength_nonneg bytes); rep_lia).
    rewrite map_app, <- app_assoc.
    rewrite (uarr_app Ews (Zlength bytes + 1024) _ _ q) by list_solve.
    rewrite Zlength_map, FA.
    entailer!.
    apply data_at_size_eq. list_solve. }
  { Intros bytes nb b.
    forward_if (EX t2 : bool,
      PROP (t2 = true <-> Zlength nb = 1024 /\ Zlength bytes + 1024 <= Int.max_unsigned - 1024)
      LOCAL (temp _t'1 (bool2val t2); temp _n (Vlong (Int64.repr (Zlength nb)));
       temp _inc (Vint (Int.repr 1024));
       temp _cur (Vint (Int.repr (Zlength bytes + Zlength nb)));
       temp _len (Vint (Int.repr (Zlength bytes + 1024))); temp _buf b;
       lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
       gvars gv; temp _in fi; temp _out fo)
      SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
       data_at Tsh (tptr tuchar) nullval v_bufout;
       mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
       malloc_token Ews (tarray tuchar (Zlength bytes + 1024)) b;
       data_at Ews (tarray tuchar (Zlength bytes + 1024))
         (map Vubyte (bytes ++ nb) ++ Zrepeat Vundef (1024 - Zlength nb)) b)).
    { forward.
      Exists (negb (Int.ltu (Int.repr (-1 - 1024)) (Int.repr (Zlength bytes + 1024)))).
      entailer!.
      match goal with Hq : Int64.eq _ _ = true |- _ => rename Hq into HE end.
      apply Int64.same_if_eq in HE.
      apply (f_equal Int64.unsigned) in HE.
      rewrite Int.unsigned_repr in HE by rep_lia.
      rewrite !Int64.unsigned_repr in HE by rep_lia.
      unfold Int.ltu.
      rewrite (Int.unsigned_repr (Zlength bytes + 1024)) by rep_lia.
      change (Int.unsigned (Int.repr (-1 - 1024))) with (Int.max_unsigned - 1024).
      destruct (zlt _ _) as [Hz | Hz]; simpl; split; intro HH;
        [ discriminate | destruct HH; rep_lia | split; rep_lia | reflexivity ]. }
    { forward. Exists false. entailer!.
      split; intro HH; try discriminate. destruct HH as [HH _].
      exfalso. apply H3. rewrite HH. reflexivity. }
    Intros t2.
    forward_if.
    { destruct (proj1 H3 H4) as [Hn Hl].
      forward. Exists (bytes ++ nb) b. rewrite if_false by (destruct b; try contradiction; discriminate).
      rewrite Hn, Z.sub_diag, Zrepeat_0, app_nil_r.
      rewrite Zlength_app, Hn.
      entailer!. }
    { forward. Exists bytes nb b. entailer!. } }
  Intros bytes nb b.
  forward_if.
  { forward_call (tarray tuchar (Zlength bytes + 1024), b, gv).
    { rewrite if_false by (destruct b; try contradiction; discriminate).
      sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength bytes + 1024))). cancel. }
    forward. Exists (Int.repr 1). entailer!. }
  forward_if.
  { subst b. contradiction. }
  sep_apply (data_at_data_at_ Tsh tuint (Vint (Int.repr 0)) v_bufoutlen).
  sep_apply (data_at_data_at_ Tsh (tptr tuchar) nullval v_bufout).
  sep_apply (buf_resize Ews (Zlength bytes + 1024) (bytes ++ nb) (1024 - Zlength nb) b
               ltac:(list_solve) ltac:(lia)).
  forward_call (Ews, b, bytes ++ nb, Zrepeat Vundef (1024 - Zlength nb), Tsh, v_bufout,
                v_bufoutlen, gv).
  { entailer!. rewrite Zlength_app. auto. }
  { rewrite Zlength_app, Zlength_Zrepeat by lia. rep_lia. }
  Intros vret. destruct vret as [[[ok out] D] ob]. simpl fst in *. simpl snd in *.
  sep_apply (buf_unresize Ews (Zlength bytes + 1024) (bytes ++ nb) (1024 - Zlength nb) b
               ltac:(list_solve) ltac:(lia)).
  assert (Hbl : Zlength (bytes ++ nb) + (1024 - Zlength nb) = Zlength bytes + 1024)
    by (rewrite Zlength_app; lia).
  destruct ok.
  - forward_if; [ dead_if | ].
    Intros.
    forward_call (tarray tuchar (Zlength bytes + 1024), b, gv).
    { rewrite if_false by (destruct b; try contradiction; discriminate).
      cancel. }
    assert_PROP (isptr out) as Pout by entailer!.
    forward. forward.
    rewrite (uarr_app Ews D _ _ out) by list_solve. Intros.
    rewrite Zlength_map, Zlength_Zrepeat by lia.
    sep_apply (fh_pre gv own_o fo H0).
    forward_call (Ews, out, 1, Zlength ob, map Vubyte ob, fo, own_o, gv).
    { rewrite Z.mul_1_l. cancel. }
    { apply Zlength_map. }
    Intros k2.
    change (if own_o then FILE_handle fo else emp) with (fh own_o fo).
    rewrite Z.mul_1_l.
    forward.
    forward_if.
    { forward.
      forward_call (tarray tuchar D, out, gv).
      { rewrite if_false by (destruct out; try contradiction; discriminate).
        sep_apply (join_free Ews D ob (D - Zlength ob) out ltac:(lia) ltac:(lia)).
        cancel. }
      forward. Exists (Int.repr 1). entailer!. }
    forward.
    forward_call (tarray tuchar D, out, gv).
    { rewrite if_false by (destruct out; try contradiction; discriminate).
      sep_apply (join_free Ews D ob (D - Zlength ob) out ltac:(lia) ltac:(lia)).
      cancel. }
    forward. Exists (Int.repr 0). entailer!.
  - forward_if; [ | dead_if ].
    forward_call (tarray tuchar (Zlength bytes + 1024), b, gv).
    { rewrite if_false by (destruct b; try contradiction; discriminate).
      cancel. }
    forward. Exists (Int.repr 1). entailer!.
Qed.


Lemma body_memory_encode_file : semax_body Vprog Gprog f_memory_encode_file memory_encode_file_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward. forward.
  forward_loop (EX bytes : list byte, EX b : val,
    PROP (Zlength bytes <= Int.max_unsigned - 1024; b = nullval -> bytes = [])
    LOCAL (temp _inc (Vint (Int.repr 1024)); temp _cur (Vint (Int.repr (Zlength bytes)));
     temp _len (Vint (Int.repr (Zlength bytes))); temp _buf b;
     lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
     gvars gv; temp _in fi; temp _out fo)
    SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
     data_at Tsh (tptr tuchar) nullval v_bufout;
     mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
     if eq_dec b nullval then emp
     else malloc_token Ews (tarray tuchar (Zlength bytes)) b *
          data_at Ews (tarray tuchar (Zlength bytes)) (map Vubyte bytes) b))
  continue: (EX bytes : list byte, EX nb : list byte, EX b : val,
    PROP (Zlength bytes <= Int.max_unsigned - 1024; 0 <= Zlength nb <= 1024; isptr b)
    LOCAL (temp _n (Vlong (Int64.repr (Zlength nb)));
     temp _inc (Vint (Int.repr 1024));
     temp _cur (Vint (Int.repr (Zlength bytes + Zlength nb)));
     temp _len (Vint (Int.repr (Zlength bytes + 1024))); temp _buf b;
     lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
     gvars gv; temp _in fi; temp _out fo)
    SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
     data_at Tsh (tptr tuchar) nullval v_bufout;
     mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
     malloc_token Ews (tarray tuchar (Zlength bytes + 1024)) b;
     data_at Ews (tarray tuchar (Zlength bytes + 1024))
       (map Vubyte (bytes ++ nb) ++ Zrepeat Vundef (1024 - Zlength nb)) b))
  break: (EX bytes : list byte, EX nb : list byte, EX b : val,
    PROP (Zlength bytes <= Int.max_unsigned - 1024; 0 <= Zlength nb <= 1024; isptr b;
          Zlength nb = 1024 -> Int.max_unsigned - 1024 < Zlength bytes + 1024)
    LOCAL (temp _n (Vlong (Int64.repr (Zlength nb)));
     temp _inc (Vint (Int.repr 1024));
     temp _cur (Vint (Int.repr (Zlength bytes + Zlength nb)));
     temp _len (Vint (Int.repr (Zlength bytes + 1024))); temp _buf b;
     lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
     gvars gv; temp _in fi; temp _out fo)
    SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
     data_at Tsh (tptr tuchar) nullval v_bufout;
     mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
     malloc_token Ews (tarray tuchar (Zlength bytes + 1024)) b;
     data_at Ews (tarray tuchar (Zlength bytes + 1024))
       (map Vubyte (bytes ++ nb) ++ Zrepeat Vundef (1024 - Zlength nb)) b)).
  { Exists (@nil byte) nullval. rewrite if_true by auto. entailer!. rewrite Zlength_nil. rep_lia. }
  { Intros bytes b.
    forward.
    forward_call (existT (fun t => list (reptype t)) tuchar (map Vubyte bytes), b,
                  Zlength bytes, Zlength bytes + 1024, gv).
    { simpl projT1. simpl projT2. cancel. }
    { simpl projT2. split; [rep_lia | ].
      intro Hb. specialize (H2 Hb). subst bytes. auto. }
    Intros q. simpl projT1. simpl projT2.
    rewrite add_repr.
    forward_if.
    { if_tac; [ apply tc_test_null; auto | ].
      apply denote_tc_test_eq_split; [ | apply valid_pointer_null ].
      auto 50 with valid_pointer. }
    { rewrite if_true by auto.
      forward_if (PROP ()
        LOCAL (lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
               gvars gv; temp _in fi; temp _out fo)
        SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
             data_at Tsh (tptr tuchar) nullval v_bufout;
             mem_mgr gv; oom gv; fh own_i fi; fh own_o fo)).
      { if_tac; [ apply tc_test_null; auto | ].
        apply denote_tc_test_eq_split; [ | apply valid_pointer_null ].
        auto 50 with valid_pointer. }
      { forward_call (tarray tuchar (Zlength bytes), b, gv).
        { rewrite !if_false by (intro; subst; contradiction).
          sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength bytes))). cancel. }
        entailer!. }
      { forward. rewrite if_true by auto. entailer!. }
      forward. Exists (Int.repr 1). entailer!. }
    rewrite if_false by auto.
    Intros.
    rewrite Z.min_l by lia. rewrite sublist_same by list_solve.
    replace (Zlength bytes + 1024 - Zlength bytes) with 1024 by lia.
    change (default_val tuchar) with Vundef.
    forward.
    assert_PROP (field_compatible (tarray tuchar (Zlength bytes + 1024)) [] q) as FCq
      by entailer!.
    assert_PROP (isptr q) as Pq by entailer!.
    rewrite (uarr_app Ews (Zlength bytes + 1024) _ _ q)
      by list_solve.
    rewrite Zlength_map, Zlength_Zrepeat by lia.
    Intros.
    assert (FA : field_address0 (tarray tuchar (Zlength bytes + 1024)) (SUB (Zlength bytes)) q =
                 offset_val (Zlength bytes) q).
    { rewrite arr_field_address0 by (auto; list_solve). simpl. f_equal. lia. }
    rewrite FA.
    rewrite <- undef_conv by rep_lia.
    change (data_at Ews (tarray tschar 1024) (Zrepeat Vundef 1024) (offset_val (Zlength bytes) q))
      with (data_at_ Ews (tarray tschar 1024) (offset_val (Zlength bytes) q)).
    sep_apply (fh_pre gv own_i fi H).
    forward_call (offset_val (Zlength bytes) q, 1, 1024, fi, own_i, gv).
    Intros vret. destruct vret as [k nb]. simpl fst in *. simpl snd in *.
    change (if own_i then FILE_handle fi else emp) with (fh own_i fi).
    rewrite Vptrofs_long.
    rewrite !Z.mul_1_l. rewrite Z.mul_1_r in *.
    rewrite (fread_conv Ews 1024 _ (1024 - k) (offset_val (Zlength bytes) q))
      by (first [lia | rep_lia]).
    forward.
    subst k.
    Exists bytes nb q.
    rewrite cur_add by (pose proof (Zlength_nonneg bytes); rep_lia).
    rewrite map_app, <- app_assoc.
    rewrite (uarr_app Ews (Zlength bytes + 1024) _ _ q) by list_solve.
    rewrite Zlength_map, FA.
    entailer!.
    apply data_at_size_eq. list_solve. }
  { Intros bytes nb b.
    forward_if (EX t2 : bool,
      PROP (t2 = true <-> Zlength nb = 1024 /\ Zlength bytes + 1024 <= Int.max_unsigned - 1024)
      LOCAL (temp _t'1 (bool2val t2); temp _n (Vlong (Int64.repr (Zlength nb)));
       temp _inc (Vint (Int.repr 1024));
       temp _cur (Vint (Int.repr (Zlength bytes + Zlength nb)));
       temp _len (Vint (Int.repr (Zlength bytes + 1024))); temp _buf b;
       lvar _bufoutlen tuint v_bufoutlen; lvar _bufout (tptr tuchar) v_bufout;
       gvars gv; temp _in fi; temp _out fo)
      SEP (data_at Tsh tuint (Vint (Int.repr 0)) v_bufoutlen;
       data_at Tsh (tptr tuchar) nullval v_bufout;
       mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
       malloc_token Ews (tarray tuchar (Zlength bytes + 1024)) b;
       data_at Ews (tarray tuchar (Zlength bytes + 1024))
         (map Vubyte (bytes ++ nb) ++ Zrepeat Vundef (1024 - Zlength nb)) b)).
    { forward.
      Exists (negb (Int.ltu (Int.repr (-1 - 1024)) (Int.repr (Zlength bytes + 1024)))).
      entailer!.
      match goal with Hq : Int64.eq _ _ = true |- _ => rename Hq into HE end.
      apply Int64.same_if_eq in HE.
      apply (f_equal Int64.unsigned) in HE.
      rewrite Int.unsigned_repr in HE by rep_lia.
      rewrite !Int64.unsigned_repr in HE by rep_lia.
      unfold Int.ltu.
      rewrite (Int.unsigned_repr (Zlength bytes + 1024)) by rep_lia.
      change (Int.unsigned (Int.repr (-1 - 1024))) with (Int.max_unsigned - 1024).
      destruct (zlt _ _) as [Hz | Hz]; simpl; split; intro HH;
        [ discriminate | destruct HH; rep_lia | split; rep_lia | reflexivity ]. }
    { forward. Exists false. entailer!.
      split; intro HH; try discriminate. destruct HH as [HH _].
      exfalso. apply H3. rewrite HH. reflexivity. }
    Intros t2.
    forward_if.
    { destruct (proj1 H3 H4) as [Hn Hl].
      forward. Exists (bytes ++ nb) b. rewrite if_false by (destruct b; try contradiction; discriminate).
      rewrite Hn, Z.sub_diag, Zrepeat_0, app_nil_r.
      rewrite Zlength_app, Hn.
      entailer!. }
    { forward. Exists bytes nb b. entailer!. } }
  Intros bytes nb b.
  forward_if.
  { forward_call (tarray tuchar (Zlength bytes + 1024), b, gv).
    { rewrite if_false by (destruct b; try contradiction; discriminate).
      sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength bytes + 1024))). cancel. }
    forward. Exists (Int.repr 1). entailer!. }
  forward_if.
  { subst b. contradiction. }
  forward_if.
  { forward_call (tarray tuchar (Zlength bytes + 1024), b, gv).
    { rewrite if_false by (destruct b; try contradiction; discriminate).
      sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength bytes + 1024))). cancel. }
    forward. Exists (Int.repr 1). entailer!. }
  rewrite (uarr_app Ews (Zlength bytes + 1024) _ _ b) by list_solve. Intros.
  rewrite Zlength_map, Zlength_Zrepeat by lia.
  sep_apply (data_at_data_at_ Tsh tuint (Vint (Int.repr 0)) v_bufoutlen).
  sep_apply (data_at_data_at_ Tsh (tptr tuchar) nullval v_bufout).
  forward_call (Ews, b, bytes ++ nb, Tsh, v_bufout, v_bufoutlen, gv).
  { entailer!. rewrite Zlength_app. auto. }
  { change (Int.unsigned (Int.divu (Int.repr (-1 - 8713)) (Int.repr 32))) with 134217455 in *.
    rewrite Zlength_app. unfold TABLEMAX. rep_lia. }
  Intros vret. destruct vret as [[r out] ob]. simpl fst in *. simpl snd in *.
  assert (Hbl : Zlength (bytes ++ nb) + (1024 - Zlength nb) = Zlength bytes + 1024)
    by (rewrite Zlength_app; lia).
  forward_if.
  - forward_call (tarray tuchar (Zlength bytes + 1024), b, gv).
    { rewrite if_false by (destruct b; try contradiction; discriminate).
      sep_apply (join_free Ews (Zlength bytes + 1024) (bytes ++ nb) (1024 - Zlength nb) b Hbl
                   ltac:(lia)).
      cancel. }
    unfold out_rep. rewrite if_true by (apply H7; auto).
    Intros. forward. Exists (Int.repr 1). entailer!.
  - forward_call (tarray tuchar (Zlength bytes + 1024), b, gv).
    { rewrite if_false by (destruct b; try contradiction; discriminate).
      sep_apply (join_free Ews (Zlength bytes + 1024) (bytes ++ nb) (1024 - Zlength nb) b Hbl
                   ltac:(lia)).
      cancel. }
    unfold out_rep. rewrite if_false by (apply H8; auto).
    Intros.
    forward. forward.
    sep_apply (fh_pre gv own_o fo H0).
    forward_call (Ews, out, 1, Zlength ob, map Vubyte ob, fo, own_o, gv).
    { rewrite Z.mul_1_l. cancel. }
    { rewrite Zlength_map. lia. }
    Intros k2.
    change (if own_o then FILE_handle fo else emp) with (fh own_o fo).
    rewrite Z.mul_1_l.
    forward.
    forward_if.
    { forward.
      forward_call (tarray tuchar (Zlength ob), out, gv).
      { rewrite if_false by auto.
        sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength ob))). cancel. }
      forward. Exists (Int.repr 1). entailer!. }
    forward.
    forward_call (tarray tuchar (Zlength ob), out, gv).
    { rewrite if_false by auto.
      sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength ob))). cancel. }
    forward. Exists (Int.repr 0). entailer!.
Qed.
