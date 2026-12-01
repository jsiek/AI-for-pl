Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

(* The out-of-memory path: print and exit. *)
Ltac oom_path gv :=
  unfold oom; Intros;
  unfold stderr_cell, FILEt;
  forward;
  unfold lit;
  forward_call (Ers, gv ___stringlit_1, lit_bytes v___stringlit_1,
                gv ___stderr_FILE, false, gv);
  [ rewrite prop_true_andp by (unfold std_stream; right; right; reflexivity);
    cancel | ];
  forward_call 1;
  entailer!.

Lemma body_xmalloc : semax_body Vprog Gprog f_xmalloc xmalloc_spec.
Proof.
  start_function.
  forward_call (t, gv).
  Intros p.
  forward_if (PROP () LOCAL (temp _mem p; gvars gv)
              SEP (mem_mgr gv; oom gv; malloc_token Ews t p; data_at_ Ews t p)).
  - if_tac; entailer!.
  - rewrite if_true by auto. oom_path gv.
  - rewrite if_false by auto. forward. entailer!.
  - forward. Exists p. entailer!.
Qed.

Lemma body_xrealloc : semax_body Vprog Gprog f_xrealloc xrealloc_spec.
Proof.
  start_function.
  forward_call (existT (fun t => list (reptype t)) tuchar old, p, n, m, gv).
  { simpl; try rewrite Z.mul_1_l; entailer!. }
  { simpl; try rewrite Z.mul_1_l; repeat split; auto; lia. }
  Intros q. simpl projT1. simpl projT2.
  forward_if (PROP () LOCAL (temp _mem q; gvars gv)
              SEP (mem_mgr gv; oom gv; malloc_token Ews (tarray tuchar m) q;
                   data_at Ews (tarray tuchar m)
                     (sublist 0 (Z.min n m) old ++ Zrepeat Vundef (m - Z.min n m)) q)).
  - if_tac. entailer!. entailer!.
  - rewrite if_true by auto. oom_path gv.
  - rewrite if_false by auto. forward. entailer!.
  - forward. Exists q. entailer!.
Qed.

Lemma body_new_leaf_node : semax_body Vprog Gprog f_new_leaf_node new_leaf_node_spec.
Proof.
  start_function.
  forward_call (t_node, gv).
  Intros p.
  unfold t_node.
  repeat forward.
  Exists p. simpl tree_rep. Exists Int64.zero. entailer!.
  rewrite !zext8_repr by rep_lia. apply derives_refl.
Qed.

Lemma body_new_nonleaf_node : semax_body Vprog Gprog f_new_nonleaf_node new_nonleaf_node_spec.
Proof.
  start_function.
  forward_call (t_node, gv).
  Intros p.
  unfold t_node.
  repeat forward.
  Exists p. entailer!.
Qed.

Lemma body_free_huffman_tree : semax_body Vprog Gprog f_free_huffman_tree free_huffman_tree_spec.
Proof.
  start_function.
  destruct t as [ | s | l r ]; simpl tree_rep.
  - Intros. forward_if; [ forward | ]; try entailer!; try (subst; contradiction).
  - Intros c.
    forward_if. { subst p. assert_PROP False by entailer!. contradiction. }
    forward.
    forward_if (PROP () LOCAL (temp _subtree p; gvars gv)
      SEP (mem_mgr gv; malloc_token Ews t_node p;
           data_at Ews t_node (Vint (Int.repr 1), (Vlong c, (par, (nullval, (nullval, Vint (Int.repr s)))))) p)).
    { discriminate. }
    { forward. entailer!. }
    forward_call (t_node, p, gv).
    { rewrite if_false by (intro; subst; contradiction).
      sep_apply (data_at_data_at_ Ews t_node). cancel. }
    entailer!.
  - Intros c sym pl pr.
    forward_if. { subst p. assert_PROP False by entailer!. contradiction. }
    forward.
    forward_if (PROP () LOCAL (temp _subtree p; gvars gv)
      SEP (mem_mgr gv; malloc_token Ews t_node p;
           data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (par, (pl, (pr, sym))))) p)).
    { forward. forward_call (l, p, pl, gv).
      forward. forward_call (r, p, pr, gv). entailer!. }
    { dead_branch. }
    forward_call (t_node, p, gv).
    { rewrite if_false by (intro; subst; contradiction).
      sep_apply (data_at_data_at_ Ews t_node). cancel. }
    entailer!.
Qed.

Lemma body_free_code : semax_body Vprog Gprog f_free_code free_code_spec.
Proof.
  start_function.
  unfold code_rep, bits_rep. Intros nb bits bl.
  assert_PROP (isptr q) by entailer!.
  forward.
  all: try solve [entailer!].
  destruct (eq_dec bits nullval) as [Hb|Hb]; cbv beta iota.
  - Intros.
    forward_call (tarray tuchar (numbytes nb), bits, gv).
    { rewrite if_true by auto. cancel. }
    forward_call (t_code, q, gv).
    { rewrite if_false by (intro; subst; contradiction).
      sep_apply (data_at_data_at_ Ews t_code). cancel. }
    entailer!.
  - forward_call (tarray tuchar (numbytes nb), bits, gv).
    { rewrite if_false by auto.
      sep_apply (data_at_data_at_ Ews (tarray tuchar (numbytes nb))). cancel. }
  forward_call (t_code, q, gv).
  { rewrite if_false by (intro; subst; contradiction).
    sep_apply (data_at_data_at_ Ews t_code). cancel. }
  entailer!.
Qed.

Lemma body_free_encoder : semax_body Vprog Gprog f_free_encoder free_encoder_spec.
Proof.
  start_function.
  unfold enc_rep. Intros.
  forward_for_simple_bound 256 (EX i : Z,
    PROP ()
    LOCAL (temp _pSE pSE; gvars gv)
    SEP (mem_mgr gv; malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null (sublist i 256 codes))).
  - entailer!. rewrite sublist_same by lia. cancel.
  - rewrite (sublist_next' i 256 codes) by lia. simpl iter_sepcon.
    Intros.
    assert_PROP (is_pointer_or_null (Znth i codes)) by entailer!.
    unfold t_enc. forward.
    unfold code_or_null at 1.
    forward_if (PROP () LOCAL (temp _i (Vlong (Int64.repr i)); temp _pSE pSE; gvars gv)
      SEP (mem_mgr gv; malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
           iter_sepcon code_or_null (sublist (i+1) 256 codes))).
    + if_tac; ptr_test_tac.
    + rewrite if_false by nullv.
      forward_call (Znth i codes, gv). entailer!.
    + forward. rewrite if_true by nullv. entailer!.
  - rewrite sublist_nil. simpl iter_sepcon.
    assert_PROP (isptr pSE) by entailer!.
    forward_call (t_enc, pSE, gv).
    { rewrite if_false by (apply isptr_not_null; auto).
      sep_apply (data_at_data_at_ Ews t_enc). cancel. }
    entailer!.
Qed.

Lemma body_init_frequencies : semax_body Vprog Gprog f_init_frequencies init_frequencies_spec.
Proof.
  start_function.
  forward_for_simple_bound 256
    (EX k : Z,
      PROP ()
      LOCAL (temp _pSF p)
      SEP (data_at sh t_sf (Zrepeat nullval k ++ Zrepeat Vundef (256 - k)) p)).
  - entailer!.
  - unfold t_sf. forward. entailer!;
    apply derives_refl'; f_equal; list_solve.
  - entailer!; apply derives_refl'; f_equal; list_solve.
Qed.

Lemma body_usage : semax_body Vprog Gprog f_usage usage_spec.
Proof.
  start_function.
  unfold lit.
  forward_call (Ers, gv ___stringlit_20, lit_bytes v___stringlit_20, f, false, gv).
  { rewrite prop_true_andp by auto. cancel. }
  entailer!.
Qed.

Lemma body_put_u32 : semax_body Vprog Gprog f_put_u32 put_u32_spec.
Proof.
  start_function.
  do 4 forward.
  Exists [Byte.repr (Int.unsigned (Int.zero_ext 8 (Int.shru x (Int.repr 24))));
          Byte.repr (Int.unsigned (Int.zero_ext 8 (Int.shru x (Int.repr 16))));
          Byte.repr (Int.unsigned (Int.zero_ext 8 (Int.shru x (Int.repr 8))));
          Byte.repr (Int.unsigned (Int.zero_ext 8 x))].
  entailer!.
  apply derives_refl'. f_equal. rewrite !zext_ubyte. reflexivity.
Qed.

Lemma body_get_u32 : semax_body Vprog Gprog f_get_u32 get_u32_spec.
Proof.
  start_function.
  destruct bl as [|b0 [|b1 [|b2 [|b3 [|]]]]];
    try (exfalso; list_solve).
  do 4 fwd.
  forward.
  Exists (Int.or (Int.or (Int.or (Int.shl (Int.repr (Byte.unsigned b0)) (Int.repr 24))
     (Int.shl (Int.repr (Byte.unsigned b1)) (Int.repr 16)))
     (Int.shl (Int.repr (Byte.unsigned b2)) (Int.repr 8))) (Int.repr (Byte.unsigned b3))).
  entailer!.
Qed.

Lemma body_numbytes_from_numbits : semax_body Vprog Gprog f_numbytes_from_numbits numbytes_from_numbits_spec.
Proof.
  start_function.
  forward_if (PROP () LOCAL (temp _t'1 (Vint (Int.repr (if Z.eq_dec (nb mod 8) 0 then 0 else 1)));
                             temp _numbits (Vlong (Int64.repr nb))) SEP ()).
  - forward. entailer!.
    rewrite Int64.unsigned_repr in H0' by rep_lia.
    change (Int64.unsigned (Int64.repr (Int.signed (Int.repr 8)))) with 8 in H0'.
    destruct (Z.eq_dec (nb mod 8) 0); [contradiction | reflexivity].
  - forward. entailer!.
    rewrite modu8 in * by lia.
    pose proof (Z.mod_pos_bound nb 8).
    destruct (Z.eq_dec (nb mod 8) 0); auto.
    exfalso. apply n. apply (f_equal Int64.unsigned) in H0.
    rewrite Int64.unsigned_repr in H0 by rep_lia. auto.
  - forward. entailer!.
    unfold numbytes. destruct (Z.eq_dec (nb mod 8) 0); reflexivity.
Qed.

Lemma body_get_bit : semax_body Vprog Gprog f_get_bit get_bit_spec.
Proof.
  start_function.
  assert (0 <= i / 8) by (apply Z.div_pos; lia).
  fwd.
  pose proof (Z.mod_pos_bound i 8 ltac:(lia)).
  forward.
  { apply prop_right. rewrite !Int64.Z_mod_modulus_eq.
    rewrite (Z.mod_small i) by rep_lia. rewrite Z.mod_small by rep_lia. lia. }
  Exists (Int.zero_ext 8 (Int.and (Int.shr (Int.repr (Byte.unsigned (Znth (i / 8) bl)))
                                          (Int.repr (i mod 8))) (Int.repr 1))).
  entailer!.
  rewrite modu8 by lia. unfold Vubyte. simpl.
  unfold Int64.loword. rewrite Int64.unsigned_repr by rep_lia. auto.
Qed.
Lemma body_init_cache : semax_body Vprog Gprog f_init_cache init_cache_spec.
Proof.
  start_function.
  assert_PROP (isptr pc /\ isptr pbo /\ isptr pbol) as Hp by entailer!.
  destruct Hp as (Hpc & Hpbo & Hpbol).
  forward_if (temp _t'1 (Vint Int.one)).
  { forward. entailer!. destruct pbo; try contradiction; reflexivity. }
  { assert_PROP False by entailer!. contradiction. }
  forward_if (temp _t'2 (Vint Int.one)).
  { forward. entailer!. destruct pbol; try contradiction; reflexivity. }
  { assert_PROP False by entailer!. contradiction. }
  forward_if True.
  all: try solve [ forward; entailer! | exfalso; match goal with Hx: Int.one = Int.zero |- _ => exact (Int.one_not_zero Hx) end ].
  Intros.
  forward_if (temp _t'3 (Vint Int.zero)).
  { assert_PROP False by entailer!. contradiction. }
  { forward. entailer!. destruct pbol; try contradiction; reflexivity. }
  forward_if True.
  all: try solve [ forward; entailer! | exfalso; match goal with Hx: Int.zero <> Int.zero |- _ => exact (Hx eq_refl) end ].
  Intros.
  forward_call (tarray tuchar size, gv).
  all: try (simpl; rewrite Z.max_r by lia; rep_lia).
  Intros p.
  unfold t_cache.
  do 6 forward.
  forward.
  assert_PROP (is_pointer_or_null p) by (if_tac; entailer!).
  forward.
  forward_if (temp _t'5 (Vint (Int.repr (if eq_dec p nullval then 1 else 0)))).
  { if_tac; ptr_test_tac. }
  { forward. entailer!. destruct (eq_dec p nullval); [subst; contradiction | reflexivity]. }
  { forward. entailer!. }
  forward.
  Exists p. entailer!.
Qed.
Lemma body_free_cache : semax_body Vprog Gprog f_free_cache free_cache_spec.
Proof.
  start_function.
  unfold t_cache.
  forward_if (PROP () LOCAL (temp _pc pc; gvars gv)
    SEP (mem_mgr gv; data_at shc (Tstruct _buf_cache_tag noattr) (cache, (Vint (Int.repr len), rest)) pc;
         if eq_dec cache nullval then emp
         else malloc_token Ews (tarray tuchar len) cache * data_at_ Ews (tarray tuchar len) cache)).
  - forward. entailer!.
  - assert_PROP False by entailer!. contradiction.
  - assert_PROP (is_pointer_or_null cache) by (if_tac; entailer!).
    forward.
    forward_if (PROP () LOCAL (temp _pc pc; gvars gv)
      SEP (mem_mgr gv; data_at shc (Tstruct _buf_cache_tag noattr) (nullval, (Vint (Int.repr len), rest)) pc)).
    + if_tac; ptr_test_tac.
    + rewrite if_false by nullv. Intros.
      forward. forward_call (tarray tuchar len, cache, gv).
      { rewrite if_false by nullv. cancel. }
      forward. entailer!.
    + rewrite if_true by nullv. forward. entailer!.
    + entailer!.
Qed.
Lemma data_at_void_node : forall sh v p,
  data_at sh (tptr tvoid) v p = data_at sh (tptr t_node) v p.
Proof.
  intros. unfold data_at, field_at, at_offset.
  f_equal.
  - f_equal. unfold field_compatible. apply prop_ext. simpl.
    split; intros (A & B & C & D & F); repeat split; auto;
    unfold align_compatible in *; destruct p; auto;
    (eapply align_compatible_rec_by_value_inv in D; [|reflexivity];
     eapply align_compatible_rec_by_value; [reflexivity|]; auto).
Qed.

Ltac sf_fin :=
  unfold qsort_elem; rewrite ?data_at_void_node; unfold t_node;
  repeat match goal with Ex: ?E ?x = (_ : list qsort_cell) |- context [?E ?x] => rewrite Ex end;
  cbn [iter_sepcon fst snd projT1 projT2]; entailer!.
Ltac sf_retk :=
  match goal with |- semax _ _ (Sreturn _) _ => idtac
                | |- semax _ _ (Ssequence (Sreturn _) _) _ => idtac end;
  forward;
  first [ solve [Exists (Int.repr 0); sf_fin] | solve [Exists (Int.repr 1); sf_fin]
        | solve [Exists (Int.neg (Int.repr 1)); sf_fin] ].
Ltac sf_kill :=
  first [ exfalso; match goal with
            | Hx: Int.one = Int.zero |- _ => exact (Int.one_not_zero Hx)
            | Hx: Int.repr 1 = Int.repr 0 |- _ => exact (Int.one_not_zero Hx)
            | Hx: Int.zero <> Int.zero |- _ => exact (Hx eq_refl)
            | Hx: ?a <> ?a |- _ => exact (Hx eq_refl)
            | Hx: Int.repr 1 = Int.zero |- _ => exact (Int.one_not_zero Hx)
            | Hx: Int.repr ?a = Int.repr ?b |- _ => apply repr_inj_signed in Hx; [lia | rep_lia | rep_lia]
            | Hx: Int.repr 0 <> Int.repr 0 |- _ => exact (Hx eq_refl) end
        | exfalso; apply Int.one_not_zero; assumption
        | exfalso; match goal with Hx: ?a <> ?b |- _ => apply Hx; reflexivity end
        | assert_PROP False by entailer!; contradiction ].
Ltac sf_ifret :=
  match goal with |- semax _ _ (Ssequence (Sifthenelse _ _ _) _) _ => idtac end;
  first [ solve [forward_if False; try solve [sf_retk | sf_kill | entailer!]; try (Intros; contradiction)]
        | forward_if True; try solve [sf_retk | sf_kill | (match goal with |- semax _ _ Sskip _ => forward; entailer! end) | entailer!]; [ Intros ] ].

Lemma body_SFComp : semax_body Vprog Gprog f_SFComp SFComp_spec.
Proof.
  start_function.
  rewrite !data_at_void_node.
  destruct H as [[Hx Ex] | (vx & cx & Ex & Hcx)];
  destruct H0 as [[Hy Ey] | (vy & cy & Ey & Hcy)];
  unfold qsort_elem; rewrite ?Ex, ?Ey; cbn [iter_sepcon fst snd projT1 projT2]; Intros;
  (forward; try solve [entailer!]); (forward; try solve [entailer!]).
  all: try (assert_PROP (isptr x) as Px by entailer!).
  all: try (assert_PROP (isptr y) as Py by entailer!).
  all: forward_if (temp _t'1 (Vint (Int.repr (if eq_dec x nullval then if eq_dec y nullval then 1 else 0 else 0)))).
  all: try solve [forward; entailer!; repeat if_tac; subst; try contradiction; try reflexivity; auto].
  all: try solve [assert_PROP False by entailer!; contradiction].
  all: try solve [forward; entailer!].
  all: try solve [forward; entailer!; rewrite ?if_true by auto;
    rewrite ?if_false by (intro; subst; contradiction);
    destruct y; try contradiction; reflexivity].
  all: unfold t_node in *.
  all: repeat (first [rewrite if_true by auto | rewrite if_false by (intro Hn; rewrite Hn in *; simpl in *; contradiction)]).
  all: sf_ifret.
  all: try sf_ifret.
  all: try sf_ifret.
  destruct vx as [ax [bx rx]]; destruct vy as [ay [by0 ry]]; simpl in Hcx, Hcy; subst bx by0.
  forward. forward.
  forward_if True.
  { sf_retk. }
  { forward. forward. forward_if True.
    { sf_retk. }
    { forward. entailer!. }
    entailer!. }
  Intros. sf_retk.
Qed.
Lemma body_memread : semax_body Vprog Gprog f_memread memread_spec. Admitted.
Ltac std_side :=
  rewrite prop_true_andp by (unfold std_stream; auto 6); cancel.

Lemma body_option_error : semax_body Vprog Gprog f_option_error option_error_spec.
Proof.
  start_function.
  unfold stderr_cell, lit, FILEt.
  forward.
  forward_call (shp, pr, sp, gv ___stderr_FILE, false, gv). std_side.
  forward.
  forward_call (Ers, gv ___stringlit_17, lit_bytes v___stringlit_17, gv ___stderr_FILE, false, gv).
  std_side.
  forward.
  forward_call (shm, msg, sm, gv ___stderr_FILE, false, gv). std_side.
  forward.
  forward_call (Ers, gv ___stringlit_18, lit_bytes v___stringlit_18, gv ___stderr_FILE, false, gv).
  std_side.
  forward.
  forward_call (opt, gv ___stderr_FILE, false, gv). std_side.
  forward.
  forward_call (Ers, gv ___stringlit_19, lit_bytes v___stringlit_19, gv ___stderr_FILE, false, gv).
  std_side.
  entailer!.
Qed.

Lemma body_open_error : semax_body Vprog Gprog f_open_error open_error_spec.
Proof.
  start_function.
  unfold stderr_cell, lit, FILEt.
  forward_call tt.
  Intros e.
  forward.
  forward_call (Ers, gv ___stringlit_13, lit_bytes v___stringlit_13, gv ___stderr_FILE, false, gv).
  std_side.
  forward.
  forward_call (shw, w, sw, gv ___stderr_FILE, false, gv). std_side.
  forward.
  forward_call (Ers, gv ___stringlit_14, lit_bytes v___stringlit_14, gv ___stderr_FILE, false, gv).
  std_side.
  forward.
  forward_call (shf, fl, sf, gv ___stderr_FILE, false, gv). std_side.
  forward.
  forward_call (Ers, gv ___stringlit_15, lit_bytes v___stringlit_15, gv ___stderr_FILE, false, gv).
  std_side.
  forward.
  forward_call (Int.signed e, gv ___stderr_FILE, false, gv).
  { rewrite Int.repr_signed. entailer!. }
  { std_side. }
  forward.
  forward_call (Ers, gv ___stringlit_16, lit_bytes v___stringlit_16, gv ___stderr_FILE, false, gv).
  std_side.
  entailer!.
Qed.
