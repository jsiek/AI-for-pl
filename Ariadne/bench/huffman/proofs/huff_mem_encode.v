Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Lemma uchar_undef_schar : forall sh n p, 0 <= n < Ptrofs.modulus ->
  data_at sh (tarray tuchar n) (Zrepeat Vundef n) p = data_at_ sh (tarray tschar n) p.
Proof.
  intros. rewrite <- memory_block_data_at__tarray_tschar_eq by auto.
  rewrite memory_block_data_at__tarray_tuchar_eq by auto. reflexivity.
Qed.

Lemma split_uchar : forall sh n n1 l1 l2 p,
  Zlength l1 = n1 -> Zlength l2 = n - n1 -> 0 <= n1 <= n ->
  field_compatible (tarray tuchar n) [] p ->
  data_at sh (tarray tuchar n) (l1 ++ l2) p =
  data_at sh (tarray tuchar n1) l1 p * data_at sh (tarray tuchar (n - n1)) l2 (offset_val n1 p).
Proof.
  intros. rewrite (split2_data_at_Tarray_app n1 n sh tuchar l1 l2 p) by auto.
  rewrite field_address0_offset by auto with field_compatible.
  simpl. rewrite Z.mul_1_l. reflexivity.
Qed.

Lemma out_rep_pre : forall out ob, out_rep out ob |--
  !! (out = nullval -> ob = []) &&
  (if eq_dec out nullval then emp
   else malloc_token Ews (tarray tuchar (Zlength ob)) out *
        data_at Ews (tarray tuchar (Zlength ob)) (map Vubyte ob) out).
Proof.
  intros. unfold out_rep. if_tac; entailer!.
Qed.

Lemma data_at__uchar : forall sh n p,
  data_at_ sh (tarray tuchar n) p = data_at sh (tarray tuchar n) (Zrepeat Vundef n) p.
Proof. intros. reflexivity. Qed.

Lemma join_uchar : forall sh n n1 n2 l1 l2 p,
  Zlength l1 = n1 -> Zlength l2 = n2 -> 0 <= n1 -> 0 <= n2 -> n = n1 + n2 ->
  field_compatible (tarray tuchar n) [] p ->
  data_at sh (tarray tuchar n1) l1 p * data_at sh (tarray tuchar n2) l2 (offset_val n1 p)
  |-- data_at sh (tarray tuchar n) (l1 ++ l2) p.
Proof.
  intros. subst n.
  rewrite (split_uchar sh (n1 + n2) n1 l1 l2 p H ltac:(lia) ltac:(lia) H4).
  replace (n1 + n2 - n1) with n2 by lia. auto.
Qed.

Lemma uc_arr : forall sh y p,
  data_at sh tuchar (Vint (Int.zero_ext 8 y)) p =
  data_at sh (tarray tuchar (Zlength [Byte.repr (Int.unsigned y)]))
    (map Vubyte [Byte.repr (Int.unsigned y)]) p.
Proof.
  intros. rewrite zext_ubyte. symmetry.
  change (Zlength [Byte.repr (Int.unsigned y)]) with 1.
  apply data_at_singleton_array_eq. reflexivity.
Qed.

Lemma cnn : forall q, q <> nullval -> code_or_null q = code_rep q.
Proof. intros. unfold code_or_null. rewrite if_false by auto. auto. Qed.

Lemma numbytes_le32 : forall nb, 0 <= nb <= 256 -> numbytes nb <= 32.
Proof.
  intros. unfold numbytes.
  assert (nb / 8 <= 32) by (apply Z.div_le_upper_bound; lia).
  destruct (Z.eq_dec (nb mod 8) 0); [lia|].
  assert (nb <> 256) by (intro; subst; apply n; reflexivity).
  assert (nb / 8 < 32) by (apply Z.div_lt_upper_bound; lia).
  lia.
Qed.

Lemma uc_arr2 : forall sh c p, 0 <= c <= 255 ->
  data_at sh tuchar (Vint (Int.repr c)) p =
  data_at sh (tarray tuchar (Zlength [Byte.repr c])) (map Vubyte [Byte.repr c]) p.
Proof.
  intros. rewrite <- (zext8_repr c) by lia. rewrite uc_arr.
  rewrite Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma bits_fold : forall nb bits bl, bits <> nullval -> Zlength bl = numbytes nb ->
  malloc_token Ews (tarray tuchar (Zlength bl)) bits *
  data_at Ews (tarray tuchar (Zlength bl)) (map Vubyte bl) bits |-- bits_rep nb bits bl.
Proof.
  intros. unfold bits_rep. rewrite if_false by auto. rewrite H0. auto.
Qed.

Lemma cache_rep_init : forall shc pc len sho pbo pbol cache,
  cache <> nullval -> 0 < len ->
  data_at shc t_cache (cache, (Vint (Int.repr len), (Vint (Int.repr 0), (pbo, pbol)))) pc *
  data_at sho (tptr tuchar) nullval pbo * data_at sho tuint (Vint (Int.repr 0)) pbol *
  malloc_token Ews (tarray tuchar len) cache * data_at_ Ews (tarray tuchar len) cache
  |-- cache_rep shc pc len sho pbo pbol [] [].
Proof.
  intros. unfold cache_rep. Exists cache nullval. unfold out_rep. rewrite if_true by auto.
  rewrite data_at__uchar. simpl app. rewrite Zlength_nil, Z.sub_0_r.
  entailer!.
Qed.

Ltac zl := try assumption;
  repeat match goal with l : list byte |- _ =>
    match goal with _ : 0 <= Zlength l |- _ => fail 1 | _ => idtac end;
    pose proof (Zlength_nonneg l) end;
  repeat first [rewrite Zlength_map | rewrite Zlength_app | rewrite Zlength_Zrepeat by lia]; rep_lia.

Lemma body_flush_cache : semax_body Vprog Gprog f_flush_cache flush_cache_spec.
Proof.
  start_function.
  unfold cache_rep. Intros cache out.
  unfold t_cache.
  forward_if True.
  { forward. entailer!. }
  { assert_PROP False by entailer!. contradiction. }
  forward.
  forward_if (PROP () LOCAL (gvars gv; temp _pc pc)
     SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol [] (ob ++ cb))).
  - forward. forward. forward. forward. forward. forward.
    sep_apply out_rep_pre. Intros.
    forward_call (out, Zlength ob, Zlength cb + Zlength ob, map Vubyte ob, gv).
    { specialize (H3 eq_refl). subst ob. auto. }
    Intros tmp.
    rewrite Z.min_l by lia. rewrite sublist_same by list_solve.
    replace (Zlength cb + Zlength ob - Zlength ob) with (Zlength cb) by lia.
    forward. forward. forward. forward. forward.
    assert_PROP (field_compatible (tarray tuchar (Zlength cb + Zlength ob)) [] tmp
                 /\ field_compatible (tarray tuchar len) [] cache) as Ftc by entailer!.
    destruct Ftc as [Ft Fc].
    rewrite (split_uchar Ews (Zlength cb + Zlength ob) (Zlength ob)) by zl.
    rewrite (split_uchar Ews len (Zlength cb)) by zl.
    replace (Zlength cb + Zlength ob - Zlength ob) with (Zlength cb) by lia.
    rewrite (uchar_undef_schar Ews (Zlength cb) (offset_val (Zlength ob) tmp)) by rep_lia.
    rewrite <- (data_at_tarray_tschar_tuchar Ews (Zlength cb) cb cache).
    forward_call (Ews, Ews, offset_val (Zlength ob) tmp, cache, Zlength cb, cb).
    { cancel. }
    rewrite !data_at_tarray_tschar_tuchar.
    forward. forward. forward. forward. forward.
    unfold cache_rep. Exists cache tmp.
    rewrite add_repr.
    sep_apply (join_uchar Ews (Zlength cb + Zlength ob) (Zlength ob) (Zlength cb)
                 (map Vubyte ob) (map Vubyte cb) tmp ltac:(zl) ltac:(zl) ltac:(zl)
                 ltac:(zl) ltac:(zl) Ft).
    sep_apply (join_uchar Ews len (Zlength cb) (len - Zlength cb)
                 (map Vubyte cb) (Zrepeat Vundef (len - Zlength cb)) cache
                 ltac:(zl) ltac:(zl) ltac:(zl) ltac:(zl) ltac:(zl) Fc).
    sep_apply (data_at_data_at_ Ews (tarray tuchar len)).
    rewrite data_at__uchar.
    unfold out_rep. rewrite if_false by (destruct Ft as [Ht _]; apply isptr_not_null; auto).
    rewrite Zlength_app, map_app, (Z.add_comm (Zlength ob)).
    simpl app. rewrite Zlength_nil, Z.sub_0_r.
    entailer!.
  - forward. unfold cache_rep. Exists cache out.
    assert (cb = []) by (apply Zlength_nil_inv; zl). subst cb.
    rewrite app_nil_r. entailer!.
  - forward.
Qed.

Lemma body_write_cache : semax_body Vprog Gprog f_write_cache write_cache_spec.
Proof.
  start_function.
  unfold cache_rep. Intros cache out.
  unfold t_cache.
  forward_if (temp _t'1 (Vint Int.one)).
  { forward. entailer!. destruct tw; try contradiction; try (destruct H15; contradiction); reflexivity. }
  { assert_PROP False by entailer!. contradiction. }
  forward_if True.
  all: try solve [ forward; entailer! | exfalso; match goal with Hx: Int.one = Int.zero |- _ => exact (Int.one_not_zero Hx) end ].
  Intros.
  forward. forward.
  forward_if True.
  { forward. entailer!. }
  { lia. }
  Intros.
  forward. forward.
  forward_if (EX cb' : list byte, EX ob' : list byte,
    PROP (ob' ++ cb' = ob ++ cb ++ wb) LOCAL (gvars gv)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb' ob';
         data_at shw (tarray tuchar (Zlength wb)) (map Vubyte wb) tw)).
  - forward_call (shc, pc, len, sho, pbo, pbol, cb, ob, gv).
    { unfold cache_rep. Exists cache out. entailer!. }
    unfold cache_rep. Intros cache' out'.
    forward. forward. forward. forward. forward.
    sep_apply out_rep_pre. Intros.
    rewrite !Zlength_app.
    forward_call (out', Zlength ob + Zlength cb, Zlength ob + Zlength cb + Zlength wb,
                  map Vubyte (ob ++ cb), gv).
    { match goal with Hn : _ -> ob ++ cb = [] |- _ =>
        specialize (Hn eq_refl); apply app_eq_nil in Hn; destruct Hn; subst; auto end. }
    Intros tmp.
    rewrite Z.min_l by lia. rewrite sublist_same by list_solve.
    replace (Zlength ob + Zlength cb + Zlength wb - (Zlength ob + Zlength cb))
      with (Zlength wb) by lia.
    forward. forward. forward.
    assert_PROP (field_compatible (tarray tuchar (Zlength ob + Zlength cb + Zlength wb)) [] tmp)
      as Ft by entailer!.
    rewrite (split_uchar Ews (Zlength ob + Zlength cb + Zlength wb) (Zlength ob + Zlength cb))
      by zl.
    replace (Zlength ob + Zlength cb + Zlength wb - (Zlength ob + Zlength cb))
      with (Zlength wb) by lia.
    rewrite (uchar_undef_schar Ews (Zlength wb) (offset_val (Zlength ob + Zlength cb) tmp))
      by rep_lia.
    rewrite <- (data_at_tarray_tschar_tuchar shw (Zlength wb) wb tw).
    forward_call (Ews, shw, offset_val (Zlength ob + Zlength cb) tmp, tw, Zlength wb, wb).
    { cancel. }
    rewrite !data_at_tarray_tschar_tuchar.
    forward. forward. forward. forward.
    Exists (@nil byte) (ob ++ cb ++ wb). unfold cache_rep. Exists cache' tmp.
    sep_apply (join_uchar Ews (Zlength ob + Zlength cb + Zlength wb) (Zlength ob + Zlength cb)
                 (Zlength wb) (map Vubyte (ob ++ cb)) (map Vubyte wb) tmp
                 ltac:(zl) ltac:(zl) ltac:(zl) ltac:(zl) ltac:(zl) Ft).
    unfold out_rep. rewrite if_false by (destruct Ft as [Ht _]; apply isptr_not_null; auto).
    rewrite <- map_app, app_assoc, !Zlength_app, add_repr.
    entailer!. apply app_nil_r.
  - forward. forward.
    assert (Hw : Zlength wb <= len - Zlength cb).
    { lia. }
    assert_PROP (field_compatible (tarray tuchar len) [] cache) as Fc by entailer!.
    replace (Zrepeat Vundef (len - Zlength cb)) with
      (Zrepeat Vundef (Zlength wb) ++ Zrepeat Vundef (len - (Zlength cb + Zlength wb)))
      by (rewrite Zrepeat_app by lia; f_equal; lia).
    rewrite app_assoc.
    rewrite (split_uchar Ews len (Zlength cb + Zlength wb)) by zl.
    assert_PROP (field_compatible (tarray tuchar (Zlength cb + Zlength wb)) [] cache)
      as Fc2 by entailer!.
    rewrite (split_uchar Ews (Zlength cb + Zlength wb) (Zlength cb)) by zl.
    replace (Zlength cb + Zlength wb - Zlength cb) with (Zlength wb) by lia.
    rewrite (uchar_undef_schar Ews (Zlength wb) (offset_val (Zlength cb) cache)) by rep_lia.
    rewrite <- (data_at_tarray_tschar_tuchar shw (Zlength wb) wb tw).
    forward_call (Ews, shw, offset_val (Zlength cb) cache, tw, Zlength wb, wb).
    { cancel. }
    rewrite !data_at_tarray_tschar_tuchar.
    forward. forward.
    Exists (cb ++ wb) ob. unfold cache_rep. Exists cache out.
    sep_apply (join_uchar Ews (Zlength cb + Zlength wb) (Zlength cb) (Zlength wb)
                 (map Vubyte cb) (map Vubyte wb) cache
                 ltac:(zl) ltac:(zl) ltac:(zl) ltac:(zl) ltac:(zl) Fc2).
    sep_apply (join_uchar Ews len (Zlength cb + Zlength wb) (len - (Zlength cb + Zlength wb))
                 (map Vubyte cb ++ map Vubyte wb)
                 (Zrepeat Vundef (len - (Zlength cb + Zlength wb))) cache
                 ltac:(zl) ltac:(zl) ltac:(zl) ltac:(zl) ltac:(zl) Fc).
    rewrite map_app, Zlength_app, add_repr, <- app_assoc.
    entailer!. rewrite <- app_assoc. apply derives_refl.
  - Intros cb' ob'. forward. Exists cb' ob'. entailer!.
Qed.

Lemma body_write_code_table_to_memory :
  semax_body Vprog Gprog f_write_code_table_to_memory write_code_table_to_memory_spec.
Proof.
  start_function.
  unfold enc_rep. Intros.
  forward.
  forward_loop (EX i : Z, EX cnt : int,
    PROP (0 <= i <= 256)
    LOCAL (temp _i (Vint (Int.repr i)); temp _count (Vint cnt); temp _pc pc; temp _se pSE;
           temp _symbol_count (Vint sc); gvars gv;
           lvar _b (tarray tuchar 4) v_b; lvar _uc tuchar v_uc)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb ob;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at_ Tsh (tarray tuchar 4) v_b; data_at_ Tsh tuchar v_uc))
  continue: (EX i : Z, EX cnt : int,
    PROP (0 <= i < 256)
    LOCAL (temp _i (Vint (Int.repr i)); temp _count (Vint cnt); temp _pc pc; temp _se pSE;
           temp _symbol_count (Vint sc); gvars gv;
           lvar _b (tarray tuchar 4) v_b; lvar _uc tuchar v_uc)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb ob;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at_ Tsh (tarray tuchar 4) v_b; data_at_ Tsh tuchar v_uc))
  break: (EX cnt : int,
    PROP ()
    LOCAL (temp _count (Vint cnt); temp _pc pc; temp _se pSE;
           temp _symbol_count (Vint sc); gvars gv;
           lvar _b (tarray tuchar 4) v_b; lvar _uc tuchar v_uc)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb ob;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at_ Tsh (tarray tuchar 4) v_b; data_at_ Tsh tuchar v_uc)).
  { forward. Exists 0 (Int.repr 0). entailer!. }
  { Intros i cnt.
    forward_if.
    2: { forward. Exists cnt. entailer!. }
    rewrite (iter_sepcon_Znth code_or_null codes i) by lia. Intros.
    assert_PROP (is_pointer_or_null (Znth i codes)) by entailer!.
    unfold t_enc. forward.
    forward_if (EX cnt' : int,
      PROP ()
      LOCAL (temp _i (Vint (Int.repr i)); temp _count (Vint cnt'); temp _pc pc; temp _se pSE;
             temp _symbol_count (Vint sc); gvars gv;
             lvar _b (tarray tuchar 4) v_b; lvar _uc tuchar v_uc)
      SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb ob;
           malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
           code_or_null (Znth i codes); iter_sepcon code_or_null (remove_Znth i codes);
           data_at_ Tsh (tarray tuchar 4) v_b; data_at_ Tsh tuchar v_uc)).
    - forward. Exists (Int.add cnt (Int.repr 1)). entailer!.
    - forward. Exists cnt. entailer!.
    - Intros cnt'. Exists i cnt'.
      entailer!. }
  { Intros i cnt. forward. Exists (i + 1) cnt. entailer!. }
  Intros cnt.
  forward_call (Tsh, v_b, cnt).
  Intros bl.
  forward_call (shc, pc, len, sho, pbo, pbol, cb, ob, Tsh, v_b, bl, gv).
  { rewrite H2. entailer!. }
  { rewrite H2. cancel. }
  { unfold TABLEMAX in *. split; lia. }
  Intros vret. destruct vret as [cb1 ob1]. simpl fst in *. simpl snd in *.
  match goal with Hx : _ ++ _ = ob ++ cb ++ bl |- _ =>
    apply (f_equal (@Zlength byte)) in Hx; rewrite !Zlength_app in Hx end.
  rewrite H2.
  forward_if. { dead_branch. }
  sep_apply (data_at_data_at_ Tsh (tarray tuchar 4)).
  forward_call (Tsh, v_b, sc).
  Intros bl2.
  assert (Hl2 : Zlength bl2 = 4) by assumption.
  forward_call (shc, pc, len, sho, pbo, pbol, cb1, ob1, Tsh, v_b, bl2, gv).
  { rewrite Hl2. entailer!. }
  { rewrite Hl2. cancel. }
  { unfold TABLEMAX in *. split; lia. }
  Intros vret. destruct vret as [cb2 ob2]. simpl fst in *. simpl snd in *.
  match goal with Hx : _ ++ _ = ob1 ++ cb1 ++ bl2 |- _ =>
    apply (f_equal (@Zlength byte)) in Hx; rewrite !Zlength_app in Hx end.
  rewrite Hl2.
  forward_if. { dead_branch. }
  sep_apply (data_at_data_at_ Tsh (tarray tuchar 4)).
  assert (Hb2 : Zlength ob2 + Zlength cb2 <= Zlength ob + Zlength cb + 8) by lia.
  assert (Hb2' : Zlength ob + Zlength cb + 8 <= Zlength ob2 + Zlength cb2) by lia.
  forward_loop (EX i : Z, EX cb3 : list byte, EX ob3 : list byte,
    PROP (0 <= i <= 256; Zlength ob + Zlength cb + 8 <= Zlength ob3 + Zlength cb3;
          Zlength ob3 + Zlength cb3 <= Zlength ob + Zlength cb + 8 + 34 * i)
    LOCAL (temp _i (Vint (Int.repr i)); temp _pc pc; temp _se pSE; gvars gv;
           lvar _b (tarray tuchar 4) v_b; lvar _uc tuchar v_uc)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb3 ob3;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at_ Tsh (tarray tuchar 4) v_b; data_at_ Tsh tuchar v_uc))
  continue: (EX i : Z, EX cb3 : list byte, EX ob3 : list byte,
    PROP (0 <= i < 256; Zlength ob + Zlength cb + 8 <= Zlength ob3 + Zlength cb3;
          Zlength ob3 + Zlength cb3 <= Zlength ob + Zlength cb + 8 + 34 * (i + 1))
    LOCAL (temp _i (Vint (Int.repr i)); temp _pc pc; temp _se pSE; gvars gv;
           lvar _b (tarray tuchar 4) v_b; lvar _uc tuchar v_uc)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb3 ob3;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at_ Tsh (tarray tuchar 4) v_b; data_at_ Tsh tuchar v_uc))
  break: (EX cb3 : list byte, EX ob3 : list byte,
    PROP (Zlength ob + Zlength cb + 8 <= Zlength ob3 + Zlength cb3;
          Zlength ob3 + Zlength cb3 <= Zlength ob + Zlength cb + TABLEMAX)
    LOCAL (temp _pc pc; temp _se pSE; gvars gv;
           lvar _b (tarray tuchar 4) v_b; lvar _uc tuchar v_uc)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb3 ob3;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at_ Tsh (tarray tuchar 4) v_b; data_at_ Tsh tuchar v_uc)).
  { forward. Exists 0 cb2 ob2. entailer!. }
  { Intros i cb3 ob3.
    forward_if.
    2: { forward. Exists cb3 ob3. entailer!. unfold TABLEMAX. lia. }
    rewrite (iter_sepcon_Znth code_or_null codes i) by lia. Intros.
    assert_PROP (is_pointer_or_null (Znth i codes)) by entailer!.
    unfold t_enc. forward.
    forward_if (EX cb4 : list byte, EX ob4 : list byte,
      PROP (Zlength ob + Zlength cb + 8 <= Zlength ob4 + Zlength cb4;
            Zlength ob4 + Zlength cb4 <= Zlength ob + Zlength cb + 8 + 34 * (i + 1))
      LOCAL (temp _i (Vint (Int.repr i)); temp _pc pc; temp _se pSE; gvars gv;
             lvar _b (tarray tuchar 4) v_b; lvar _uc tuchar v_uc)
      SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb4 ob4;
           malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
           code_or_null (Znth i codes); iter_sepcon code_or_null (remove_Znth i codes);
           data_at_ Tsh (tarray tuchar 4) v_b; data_at_ Tsh tuchar v_uc)).
    - assert (Hq : isptr (Znth i codes))
        by (match goal with Hx : isptr _ |- _ => exact Hx end).
      unfold code_or_null at 1. rewrite if_false by (apply isptr_not_null; auto).
      unfold code_rep. Intros nb bits bl3.
      match goal with Hx : Zlength bl3 = numbytes nb |- _ => rename Hx into Hbw end.
      forward.
      rewrite uc_arr.
      forward_call (shc, pc, len, sho, pbo, pbol, cb3, ob3, Tsh, v_uc,
                    [Byte.repr (Int.unsigned (Int.zero_ext 8 (Int.repr i)))], gv).
      { unfold TABLEMAX in *. rewrite Zlength_cons, Zlength_nil. split; lia. }
      Intros vret. destruct vret as [cb4 ob4]. simpl fst in *. simpl snd in *.
      match goal with Hx : _ ++ _ = ob3 ++ cb3 ++ _ |- _ =>
        apply (f_equal (@Zlength byte)) in Hx; rewrite !Zlength_app in Hx end.
      forward_if. { dead_branch. }
      rewrite <- uc_arr.
      forward. forward.
      rewrite uc_arr.
      match goal with |- context [data_at Tsh (tarray tuchar _) (map Vubyte ?w) v_uc] =>
        forward_call (shc, pc, len, sho, pbo, pbol, cb4, ob4, Tsh, v_uc, w, gv) end.
      { rewrite Zlength_cons, Zlength_nil in *. unfold TABLEMAX in *. split; lia. }
      Intros vret. destruct vret as [cb5 ob5]. simpl fst in *. simpl snd in *.
      match goal with Hx : _ ++ _ = ob4 ++ cb4 ++ _ |- _ =>
        apply (f_equal (@Zlength byte)) in Hx; rewrite !Zlength_app in Hx end.
      forward_if. { dead_branch. }
      rewrite <- uc_arr.
      rewrite Zlength_cons, Zlength_nil in *.
      sep_apply (data_at_data_at_ Tsh tuchar).
      unfold MAXBITS in *.
      forward.
      forward_call nb.
      forward.
      pose proof (numbytes_le32 nb ltac:(lia)). pose proof (numbytes_range nb ltac:(lia)).
      rewrite Int64.unsigned_repr by rep_lia.
      rewrite <- Hbw.
      forward_if (EX cb6 : list byte, EX ob6 : list byte,
        PROP (Zlength ob5 + Zlength cb5 <= Zlength ob6 + Zlength cb6;
              Zlength ob6 + Zlength cb6 <= Zlength ob5 + Zlength cb5 + Zlength bl3)
        LOCAL (temp _t'6 (Vint Int.zero); temp _p (Znth i codes);
               temp _i (Vint (Int.repr i)); temp _pc pc; temp _se pSE; gvars gv;
               lvar _b (tarray tuchar 4) v_b; lvar _uc tuchar v_uc)
        SEP (data_at_ Tsh tuchar v_uc; mem_mgr gv; oom gv;
             cache_rep shc pc len sho pbo pbol cb6 ob6;
             malloc_token Ews (tarray (tptr t_code) 256) pSE;
             data_at Ews (tarray (tptr t_code) 256) codes pSE;
             malloc_token Ews t_code (Znth i codes);
             data_at Ews t_code (Vlong (Int64.repr nb), bits) (Znth i codes);
             bits_rep nb bits bl3; iter_sepcon code_or_null (remove_Znth i codes);
             data_at_ Tsh (tarray tuchar 4) v_b))%assert.
      + unfold bits_rep. destruct (eq_dec bits nullval).
        { Intros. subst nb. change (numbytes 0) with 0 in Hbw. lia. }
        Intros. rewrite <- Hbw.
        forward.
        forward_call (shc, pc, len, sho, pbo, pbol, cb5, ob5, Ews, bits, bl3, gv).
        { unfold TABLEMAX in *. split; lia. }
        Intros vret. destruct vret as [cb6 ob6]. simpl fst in *. simpl snd in *.
        match goal with Hx : _ ++ _ = ob5 ++ cb5 ++ _ |- _ =>
          apply (f_equal (@Zlength byte)) in Hx; rewrite !Zlength_app in Hx end.
        forward.
        Exists cb6 ob6. unfold bits_rep. rewrite if_false by auto. rewrite <- Hbw.
        entailer!.
      + forward. Exists cb5 ob5. entailer!.
      + Intros cb6 ob6.
        forward_if. { dead_branch. }
        forward. Exists cb6 ob6.
        rewrite (cnn (Znth i codes)) by (apply isptr_not_null; auto).
        unfold code_rep. Exists nb bits bl3.
        unfold MAXBITS. entailer!.
    - forward. Exists cb3 ob3. entailer!.
    - Intros cb4 ob4. Exists i cb4 ob4. entailer!.
      rewrite (iter_sepcon_Znth code_or_null codes i) by lia. cancel. }
  { Intros i cb3 ob3. forward. Exists (i + 1) cb3 ob3. entailer!. }
  Intros cb3 ob3.
  forward.
  Exists cb3 ob3. unfold enc_rep. entailer!.
Qed.

Lemma body_do_memory_encode : semax_body Vprog Gprog f_do_memory_encode do_memory_encode_spec.
Proof.
  start_function.
  unfold enc_rep. Intros.
  match goal with Hx : Forall _ bl |- _ => rename Hx into Hfa end.
  forward. forward.
  forward_loop (EX i : Z, EX cb1 : list byte, EX ob1 : list byte, EX cby : Z, EX cbit : Z,
    PROP (0 <= i <= Zlength bl; 0 <= cby <= 255; 0 <= cbit <= 7;
          Zlength ob + Zlength cb <= Zlength ob1 + Zlength cb1;
          8 * (Zlength ob1 + Zlength cb1) + cbit <= 8 * (Zlength ob + Zlength cb) + 256 * i)
    LOCAL (temp _i (Vint (Int.repr i)); temp _curbit (Vint (Int.repr cbit));
           temp _pc pc; temp _bufin buf; temp _bufinlen (Vint (Int.repr (Zlength bl)));
           temp _se pSE; gvars gv; lvar _curbyte tuchar v_curbyte)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb1 ob1;
         data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at Tsh tuchar (Vint (Int.repr cby)) v_curbyte))
  continue: (EX i : Z, EX cb1 : list byte, EX ob1 : list byte, EX cby : Z, EX cbit : Z,
    PROP (0 <= i < Zlength bl; 0 <= cby <= 255; 0 <= cbit <= 7;
          Zlength ob + Zlength cb <= Zlength ob1 + Zlength cb1;
          8 * (Zlength ob1 + Zlength cb1) + cbit <= 8 * (Zlength ob + Zlength cb) + 256 * (i + 1))
    LOCAL (temp _i (Vint (Int.repr i)); temp _curbit (Vint (Int.repr cbit));
           temp _pc pc; temp _bufin buf; temp _bufinlen (Vint (Int.repr (Zlength bl)));
           temp _se pSE; gvars gv; lvar _curbyte tuchar v_curbyte)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb1 ob1;
         data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at Tsh tuchar (Vint (Int.repr cby)) v_curbyte))
  break: (EX cb1 : list byte, EX ob1 : list byte, EX cby : Z, EX cbit : Z,
    PROP (0 <= cby <= 255; 0 <= cbit <= 7;
          Zlength ob + Zlength cb <= Zlength ob1 + Zlength cb1;
          8 * (Zlength ob1 + Zlength cb1) + cbit <= 8 * (Zlength ob + Zlength cb) + 256 * Zlength bl)
    LOCAL (temp _curbit (Vint (Int.repr cbit));
           temp _pc pc; temp _bufin buf; temp _bufinlen (Vint (Int.repr (Zlength bl)));
           temp _se pSE; gvars gv; lvar _curbyte tuchar v_curbyte)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb1 ob1;
         data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at Tsh tuchar (Vint (Int.repr cby)) v_curbyte)).
  { forward. Exists 0 cb ob 0 0. entailer!. }
  { Intros i cb1 ob1 cby cbit.
    forward_if.
    2: { forward. Exists cb1 ob1 cby cbit. entailer!. }
    fwd. forward.
    set (b := Znth i bl).
    assert (Hb : Znth (Byte.unsigned b) codes <> nullval)
      by (subst b; rewrite Forall_Znth in Hfa; apply Hfa; lia).
    pose proof (Byte.unsigned_range_2 b) as Hbr.
    rewrite Znth_map by lia. fold b.
    assert (Huc : force_val (sem_cast tuchar tuchar (Vubyte b)) = Vint (Int.repr (Byte.unsigned b)))
      by (unfold Vubyte; simpl; try rewrite zext8_repr by rep_lia; reflexivity).
    rewrite Huc.
    set (r := Byte.unsigned b) in *.
    rewrite (iter_sepcon_Znth code_or_null codes r) by rep_lia.
    assert_PROP (is_pointer_or_null (Znth r codes)) by entailer!. Intros.
    unfold t_enc. forward.
    { entailer!. }
    set (q := Znth r codes) in *.
    rewrite (cnn q) by auto.
    unfold code_rep at 1. Intros nb bits bl3.
    match goal with Hx : Zlength bl3 = numbytes nb |- _ => rename Hx into Hbl3 end.
    unfold MAXBITS in *.
    forward.
    forward_loop (EX j : Z, EX cb2 : list byte, EX ob2 : list byte, EX cby2 : Z, EX cbit2 : Z,
      PROP (0 <= j <= nb; 0 <= cby2 <= 255; 0 <= cbit2 <= 7;
            Zlength ob + Zlength cb <= Zlength ob2 + Zlength cb2;
            8 * (Zlength ob2 + Zlength cb2) + cbit2 <= 8 * (Zlength ob + Zlength cb) + 256 * i + j)
      LOCAL (temp _i__1 (Vlong (Int64.repr j)); temp _code q;
             temp _i (Vint (Int.repr i)); temp _curbit (Vint (Int.repr cbit2));
             temp _pc pc; temp _bufin buf; temp _bufinlen (Vint (Int.repr (Zlength bl)));
             temp _se pSE; gvars gv; lvar _curbyte tuchar v_curbyte)
      SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb2 ob2;
           data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
           malloc_token Ews (tarray (tptr t_code) 256) pSE;
           data_at Ews (tarray (tptr t_code) 256) codes pSE;
           malloc_token Ews t_code q; data_at Ews t_code (Vlong (Int64.repr nb), bits) q;
           bits_rep nb bits bl3; iter_sepcon code_or_null (remove_Znth r codes);
           data_at Tsh tuchar (Vint (Int.repr cby2)) v_curbyte))%assert
    continue: (EX j : Z, EX cb2 : list byte, EX ob2 : list byte, EX cby2 : Z, EX cbit2 : Z,
      PROP (0 <= j < nb; 0 <= cby2 <= 255; 0 <= cbit2 <= 7;
            Zlength ob + Zlength cb <= Zlength ob2 + Zlength cb2;
            8 * (Zlength ob2 + Zlength cb2) + cbit2 <= 8 * (Zlength ob + Zlength cb) + 256 * i + j + 1)
      LOCAL (temp _i__1 (Vlong (Int64.repr j)); temp _code q;
             temp _i (Vint (Int.repr i)); temp _curbit (Vint (Int.repr cbit2));
             temp _pc pc; temp _bufin buf; temp _bufinlen (Vint (Int.repr (Zlength bl)));
             temp _se pSE; gvars gv; lvar _curbyte tuchar v_curbyte)
      SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb2 ob2;
           data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
           malloc_token Ews (tarray (tptr t_code) 256) pSE;
           data_at Ews (tarray (tptr t_code) 256) codes pSE;
           malloc_token Ews t_code q; data_at Ews t_code (Vlong (Int64.repr nb), bits) q;
           bits_rep nb bits bl3; iter_sepcon code_or_null (remove_Znth r codes);
           data_at Tsh tuchar (Vint (Int.repr cby2)) v_curbyte))%assert
    break: (EX cb2 : list byte, EX ob2 : list byte, EX cby2 : Z, EX cbit2 : Z,
      PROP (0 <= cby2 <= 255; 0 <= cbit2 <= 7;
            Zlength ob + Zlength cb <= Zlength ob2 + Zlength cb2;
            8 * (Zlength ob2 + Zlength cb2) + cbit2 <= 8 * (Zlength ob + Zlength cb) + 256 * (i + 1))
      LOCAL (temp _i (Vint (Int.repr i)); temp _curbit (Vint (Int.repr cbit2));
             temp _pc pc; temp _bufin buf; temp _bufinlen (Vint (Int.repr (Zlength bl)));
             temp _se pSE; gvars gv; lvar _curbyte tuchar v_curbyte)
      SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb2 ob2;
           data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
           malloc_token Ews (tarray (tptr t_code) 256) pSE;
           data_at Ews (tarray (tptr t_code) 256) codes pSE;
           malloc_token Ews t_code q; data_at Ews t_code (Vlong (Int64.repr nb), bits) q;
           bits_rep nb bits bl3; iter_sepcon code_or_null (remove_Znth r codes);
           data_at Tsh tuchar (Vint (Int.repr cby2)) v_curbyte))%assert.
    - Exists 0 cb1 ob1 cby cbit. entailer!.
    - Intros j cb2 ob2 cby2 cbit2.
      forward.
      forward_if.
      2: { forward. Exists cb2 ob2 cby2 cbit2. entailer!. }
      unfold bits_rep.
      destruct (eq_dec bits nullval).
      { Intros. lia. }
      Intros.
      forward.
      rewrite <- Hbl3.
      forward_call (Ews, bits, bl3, j).
      { repeat split; try rep_lia. rewrite Hbl3. apply numbytes_bound; lia. }
      Intros rb.
      forward.
      { entailer!. rep_lia. }
      forward.
      { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
      forward. forward.
      rewrite add_repr, zext8_repr by lia. rewrite ?zext8_repr by lia.
      pose proof (zext8_unsigned (Int.or (Int.repr cby2) (Int.shl rb (Int.repr cbit2)))).
      sep_apply (bits_fold nb bits bl3 n Hbl3).
      forward_if (EX cb3 : list byte, EX ob3 : list byte, EX cby3 : Z, EX cbit3 : Z,
        PROP (0 <= cby3 <= 255; 0 <= cbit3 <= 7;
              Zlength ob + Zlength cb <= Zlength ob3 + Zlength cb3;
              8 * (Zlength ob3 + Zlength cb3) + cbit3 <= 8 * (Zlength ob + Zlength cb) + 256 * i + j + 1)
        LOCAL (temp _i__1 (Vlong (Int64.repr j)); temp _code q;
               temp _i (Vint (Int.repr i)); temp _curbit (Vint (Int.repr cbit3));
               temp _pc pc; temp _bufin buf; temp _bufinlen (Vint (Int.repr (Zlength bl)));
               temp _se pSE; gvars gv; lvar _curbyte tuchar v_curbyte)
        SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb3 ob3;
             data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
             malloc_token Ews (tarray (tptr t_code) 256) pSE;
             data_at Ews (tarray (tptr t_code) 256) codes pSE;
             malloc_token Ews t_code q; data_at Ews t_code (Vlong (Int64.repr nb), bits) q;
             bits_rep nb bits bl3; iter_sepcon code_or_null (remove_Znth r codes);
             data_at Tsh tuchar (Vint (Int.repr cby3)) v_curbyte))%assert.
      +
        rewrite uc_arr.
        match goal with |- context [data_at Tsh (tarray tuchar _) (map Vubyte ?w) v_curbyte] =>
          forward_call (shc, pc, len, sho, pbo, pbol, cb2, ob2, Tsh, v_curbyte, w, gv) end.
        { rewrite Zlength_cons, Zlength_nil. split; lia. }
        Intros vret. destruct vret as [cb3 ob3]. simpl fst in *. simpl snd in *.
        match goal with Hx : _ ++ _ = ob2 ++ cb2 ++ _ |- _ =>
          apply (f_equal (@Zlength byte)) in Hx; rewrite !Zlength_app in Hx end.
        forward_if. { dead_branch. }
        rewrite <- uc_arr.
        forward. forward.
        rewrite Zlength_cons, Zlength_nil in *.
        Exists cb3 ob3 0 0. entailer!.
      + forward.
        Exists cb2 ob2 (Int.unsigned (Int.zero_ext 8 (Int.or (Int.repr cby2) (Int.shl rb (Int.repr cbit2))))) (cbit2 + 1).
        rewrite Int.repr_unsigned. entailer!.
      + Intros cb3 ob3 cby3 cbit3. Exists j cb3 ob3 cby3 cbit3. entailer!.
    - Intros j cb2 ob2 cby2 cbit2. forward. Exists (j + 1) cb2 ob2 cby2 cbit2. entailer!.
    - Intros cb2 ob2 cby2 cbit2.
      Exists i cb2 ob2 cby2 cbit2.
      rewrite (iter_sepcon_Znth code_or_null codes r) by rep_lia.
      rewrite (cnn (Znth r codes)) by auto.
      unfold code_rep. Exists nb bits bl3. entailer!. apply derives_refl. }
  { Intros i cb1 ob1 cby cbit. forward. Exists (i + 1) cb1 ob1 cby cbit. entailer!. }
  Intros cb1 ob1 cby cbit.
  forward_if (EX cb2 : list byte, EX ob2 : list byte,
    PROP (Zlength ob + Zlength cb <= Zlength ob2 + Zlength cb2;
          Zlength ob2 + Zlength cb2 <= Zlength ob + Zlength cb + 32 * Zlength bl + 1)
    LOCAL (temp _t'4 (Vint (Int.repr 0)); gvars gv; lvar _curbyte tuchar v_curbyte)
    SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb2 ob2;
         data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
         malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes;
         data_at_ Tsh tuchar v_curbyte))%assert.
  - rewrite (uc_arr2 Tsh cby v_curbyte) by lia.
    forward_call (shc, pc, len, sho, pbo, pbol, cb1, ob1, Tsh, v_curbyte, [Byte.repr cby], gv).
    { rewrite Zlength_cons, Zlength_nil. split; lia. }
    Intros vret. destruct vret as [cb2 ob2]. simpl fst in *. simpl snd in *.
    match goal with Hx : _ ++ _ = ob1 ++ cb1 ++ _ |- _ =>
      apply (f_equal (@Zlength byte)) in Hx; rewrite !Zlength_app in Hx end.
    rewrite <- (uc_arr2 Tsh cby v_curbyte) by lia.
    sep_apply (data_at_data_at_ Tsh tuchar).
    forward.
    rewrite Zlength_cons, Zlength_nil in *.
    Exists cb2 ob2. entailer!.
  - forward.
    sep_apply (data_at_data_at_ Tsh tuchar).
    Exists cb1 ob1. entailer!.
  - Intros cb2 ob2. forward.
    Exists cb2 ob2. unfold enc_rep. entailer!.
Qed.

Lemma body_huffman_encode_memory :
  semax_body Vprog Gprog f_huffman_encode_memory huffman_encode_memory_spec.
Proof.
  start_function.
  forward.
  assert_PROP (isptr pbo /\ isptr pbol) as Hp by entailer!.
  destruct Hp as [Hpbo Hpbol].
  forward_if (temp _t'1 (Vint Int.zero)).
  { assert_PROP False by entailer!. contradiction. }
  { forward. entailer!. destruct pbol; try contradiction; reflexivity. }
  forward_if. { dead_branch. }
  forward_call (Tsh, v_cache, 1024, sho, pbo, pbol, gv).
  Intros cache.
  destruct (eq_dec cache nullval) as [Hc | Hc].
  { forward_if. 2: { dead_branch. }
    forward. Exists (Int.repr 1) nullval (@nil byte).
    unfold out_rep. rewrite if_true by auto. entailer!.
    repeat match goal with |- _ /\ _ => split | |- _ -> _ => intro end;
    try discriminate; auto. }
  forward_if. { dead_branch. }
  Intros.
  sep_apply (cache_rep_init Tsh v_cache 1024 sho pbo pbol cache).
  change (data_at_ Tsh (tarray (tptr (Tstruct _huffman_node_tag noattr)) 256) v_sf)
    with (data_at_ Tsh t_sf v_sf).
  forward_call (Tsh, v_sf, shb, buf, bl, gv).
  { unfold TABLEMAX in *; repeat split; auto; rep_lia. }
  Intros l.
  forward_call (Tsh, v_sf, l, gv).
  Intros vret. destruct vret as [[[pSE codes] l'] t]. simpl fst in *. simpl snd in *.
  unfold t_sf.
  forward.
  forward_call (Tsh, v_cache, 1024, sho, pbo, pbol, @nil byte, @nil byte, pSE, codes,
                Int.repr (Zlength bl), gv).
  { rewrite ?Zlength_nil. unfold TABLEMAX in *. repeat split; auto; rep_lia. }
  Intros vret. destruct vret as [cb1 ob1]. simpl fst in *. simpl snd in *.
  forward_if (EX cb2 : list byte, EX ob2 : list byte,
    PROP (8 <= Zlength ob2 + Zlength cb2; Zlength ob2 + Zlength cb2 <= Int.max_unsigned)
    LOCAL (temp _rc (Vint (Int.repr 0)); temp _se pSE; temp _root (Znth 0 l'); gvars gv;
           lvar _sf (tarray (tptr (Tstruct _huffman_node_tag noattr)) 256) v_sf;
           lvar _cache (Tstruct _buf_cache_tag noattr) v_cache)
    SEP (mem_mgr gv; oom gv; cache_rep Tsh v_cache 1024 sho pbo pbol cb2 ob2;
         data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
         data_at Tsh (tarray (tptr t_node) 256) l' v_sf;
         tree_rep t nullval (Znth 0 l'); enc_rep pSE codes)).
  - forward_call (Tsh, v_cache, 1024, sho, pbo, pbol, cb1, ob1, shb, buf, bl, pSE, codes, gv).
    { rewrite ?Zlength_nil in *. unfold TABLEMAX in *. repeat split; auto; try rep_lia.
      match goal with Hx : Forall _ bl |- _ => eapply Forall_impl; [| exact Hx] end.
      intros a Ha. simpl in Ha.
      match goal with Hx : forall s, 0 <= s < 256 -> _ -> _ |- _ => apply Hx; [rep_lia | auto] end. }
    Intros vret. destruct vret as [cb2 ob2]. simpl fst in *. simpl snd in *.
    forward. Exists cb2 ob2. entailer!. rewrite ?Zlength_nil in *. unfold TABLEMAX in *. rep_lia.
  - dead_branch.
  - Intros cb2 ob2.
    forward_call (Tsh, v_cache, 1024, sho, pbo, pbol, cb2, ob2, gv).
    forward_call (t, nullval, Znth 0 l', gv).
    forward_call (pSE, codes, gv).
    unfold cache_rep. Intros cache' out'.
    rewrite Zlength_nil.
    sep_apply (data_at_data_at_ Ews (tarray tuchar 1024)).
    forward_call (Tsh, v_cache, cache', 1024, (Vint (Int.repr 0), (pbo, pbol)), gv).
    { rewrite if_false by (apply isptr_not_null; auto). cancel. }
    destruct (eq_dec out' nullval) as [Ho | Ho].
    { unfold out_rep. rewrite if_true by auto. Intros.
      match goal with Hx : ob2 ++ cb2 = [] |- _ =>
        apply (f_equal (@Zlength byte)) in Hx; rewrite Zlength_app, Zlength_nil in Hx end.
      lia. }
    forward.
    Exists (Int.repr 0) out' (ob2 ++ cb2). rewrite Zlength_app. entailer!.
Qed.
