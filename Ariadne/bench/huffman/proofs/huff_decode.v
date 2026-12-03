(* Bodies of the code-table writer and readers and of the two decoders:
   write_code_table, memread, read_code_table, read_code_table_from_memory,
   huffman_decode_file, huffman_decode_memory. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

(* VST's simplify_remove_localdef_temp decides identifier equality with
   simpl, which takes exponential time on identifiers with a long common
   prefix (dataBytes / dataBytesOut, bufin / bufinlen).  Decide it with
   vm_compute instead. *)
Lemma dec_rlt_false : forall a b (T : Type) (x y : T),
  Pos.eqb a b = false -> (if rlt_ident_eq a b then x else y) = y.
Proof.
  intros. destruct (rlt_ident_eq a b); auto. subst. rewrite Pos.eqb_refl in H. discriminate.
Qed.

Lemma dec_rlt_true : forall a b (T : Type) (x y : T),
  Pos.eqb a b = true -> (if rlt_ident_eq a b then x else y) = x.
Proof.
  intros. apply Pos.eqb_eq in H. destruct (rlt_ident_eq a b); auto. contradiction.
Qed.

Local Ltac simplify_remove_localdef_temp ::=
  match goal with |- context [remove_localdef_temp ?i ?L] =>
    let u := constr:(remove_localdef_temp i L) in
    let u' := eval lazy delta [remove_localdef_temp] beta iota in u in
    let u' := eval lazy zeta in u' in
    change u with u'
  end;
  repeat first [ rewrite dec_rlt_false by (vm_compute; reflexivity)
               | rewrite dec_rlt_true by (vm_compute; reflexivity) ].

(* a load of an unsigned char holding a known byte *)
Ltac fwd_u := forward; try solve [entailer!;
  match goal with Hs : 0 <= _ <= Byte.max_unsigned |- _ => apply (proj2 Hs) end].

Lemma dec_zip_up : forall cs t h, ctx_ok cs ->
  seg cs h * tree_rep t (parent_of cs) h |-- tree_rep (plug cs t) nullval (top cs h).
Proof.
  induction cs as [|f cs IH]; intros t h Hok; simpl.
  - rewrite emp_sepcon. auto.
  - destruct Hok as [Hq Hok].
    unfold frame_rep.
    eapply derives_trans; [|apply (IH _ (f_q f) Hok)].
    destruct f as [d q qpar c sym sib sibp]; simpl in *. subst qpar.
    Intros.
    destruct d; simpl tree_rep.
    + Exists c sym sibp h. entailer!.
    + Exists c sym h sibp. entailer!.
Qed.

Definition dec_frame_of (b : bool) (p par : val) (c : int64) (sym : val)
  (l r : htree) (pl pr : val) : frame :=
  mkFrame b p par c sym (if b then l else r) (if b then pl else pr).

Lemma dec_descend : forall b cs p c sym l r pl pr,
  is_pointer_or_null (parent_of cs) ->
  seg cs p * malloc_token Ews t_node p *
  data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (pl, (pr, sym))))) p *
  tree_rep l p pl * tree_rep r p pr
  |-- seg (dec_frame_of b p (parent_of cs) c sym l r pl pr :: cs) (if b then pr else pl) *
      tree_rep (if b then r else l) p (if b then pr else pl).
Proof.
  intros. unfold dec_frame_of. destruct b; simpl; unfold frame_rep; simpl; entailer!.
Qed.

Lemma dec_descend_facts : forall b cs p c sym l r pl pr,
  ctx_ok cs ->
  ctx_ok (dec_frame_of b p (parent_of cs) c sym l r pl pr :: cs) /\
  parent_of (dec_frame_of b p (parent_of cs) c sym l r pl pr :: cs) = p /\
  top (dec_frame_of b p (parent_of cs) c sym l r pl pr :: cs) (if b then pr else pl) = top cs p /\
  plug (dec_frame_of b p (parent_of cs) c sym l r pl pr :: cs) (if b then r else l) =
  plug cs (HNode l r).
Proof.
  intros. unfold dec_frame_of. destruct b; simpl; auto.
Qed.

Definition dec_fresh_ok (r : htree) (v1 v2 v3 : val) : Prop :=
  (exists s c, r = HLeaf s /\ 0 <= s <= Byte.max_unsigned /\
     v1 = Vint (Int.repr 1) /\ v2 = Vlong c /\ v3 = Vint (Int.repr s)) \/
  (exists c, r = HNode HNil HNil /\ v1 = Vint (Int.repr 0) /\ v2 = Vlong c).

Lemma dec_fresh_fold : forall r v1 v2 v3 par q,
  dec_fresh_ok r v1 v2 v3 -> is_pointer_or_null par ->
  malloc_token Ews t_node q *
  data_at Ews t_node (v1, (v2, (par, (nullval, (nullval, v3))))) q
  |-- tree_rep r par q.
Proof.
  intros. destruct H as [(s & c & -> & Hs & -> & -> & ->) | (c & -> & -> & ->)]; simpl.
  - Exists c. entailer!.
  - Exists c v3 nullval nullval. entailer!.
Qed.

Lemma dec_tc_uchar : forall s, 0 <= s <= Byte.max_unsigned -> tc_val tuchar (Vint (Int.repr s)).
Proof. intros. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. Qed.

Lemma dec_leaf_nonnull : forall s par q, tree_rep (HLeaf s) par q |-- !! (q <> nullval).
Proof. intros. simpl tree_rep. Intros c. entailer!. Qed.

Lemma dec_fresh_leaf : forall s c, 0 <= s <= Byte.max_unsigned -> dec_fresh_ok (HLeaf s) (Vint (Int.repr 1)) (Vlong c) (Vint (Int.repr s)).
Proof. intros. left. exists s, c. auto. Qed.

Lemma dec_fresh_node : forall c v3, dec_fresh_ok (HNode HNil HNil) (Vint (Int.repr 0)) (Vlong c) v3.
Proof. intros. right. exists c. auto. Qed.

Lemma dec_descend_one : forall cs p c sym l r pl pr,
  is_pointer_or_null (parent_of cs) ->
  seg cs p * malloc_token Ews t_node p *
  data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (pl, (pr, sym))))) p *
  tree_rep l p pl * tree_rep r p pr
  |-- seg (dec_frame_of true p (parent_of cs) c sym l r pl pr :: cs) pr * tree_rep r p pr.
Proof. intros. apply (dec_descend true); auto. Qed.

Lemma dec_descend_zero : forall cs p c sym l r pl pr,
  is_pointer_or_null (parent_of cs) ->
  seg cs p * malloc_token Ews t_node p *
  data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (pl, (pr, sym))))) p *
  tree_rep l p pl * tree_rep r p pr
  |-- seg (dec_frame_of false p (parent_of cs) c sym l r pl pr :: cs) pl * tree_rep l p pl.
Proof. intros. apply (dec_descend false); auto. Qed.

Lemma dec_facts : forall b cs p c sym l r pl pr p', ctx_ok cs ->
  ctx_ok (dec_frame_of b p (parent_of cs) c sym l r pl pr :: cs) /\
  parent_of (dec_frame_of b p (parent_of cs) c sym l r pl pr :: cs) = p /\
  top (dec_frame_of b p (parent_of cs) c sym l r pl pr :: cs) p' = top cs p.
Proof. intros. destruct b; simpl; auto. Qed.

Lemma dec_slice : forall sh (v : list val) N i n p,
  field_compatible (tarray tuchar N) [] p ->
  0 <= i -> 0 <= n -> i + n <= N -> Zlength v = N ->
  data_at sh (tarray tuchar N) v p =
  data_at sh (tarray tuchar i) (sublist 0 i v) p *
  data_at sh (tarray tuchar n) (sublist i (i + n) v) (offset_val i p) *
  data_at sh (tarray tuchar (N - (i + n))) (sublist (i + n) N v) (offset_val (i + n) p).
Proof.
  intros. unfold tarray.
  rewrite (split3_data_at_Tarray_tuchar sh N i (i + n) v p) by lia.
  change (Tarray tuchar N noattr) with (tarray tuchar N).
  rewrite !arr_field_address0 by (auto; lia).
  change (sizeof tuchar) with 1. rewrite !Z.mul_1_l.
  replace (i + n - i) with n by lia. auto.
Qed.

Lemma dec_uchar_schar_ : forall sh n p, 0 <= n < Ptrofs.modulus ->
  data_at_ sh (tarray tuchar n) p = data_at_ sh (tarray tschar n) p.
Proof.
  intros. rewrite <- memory_block_data_at__tarray_tuchar_eq by auto.
  rewrite <- memory_block_data_at__tarray_tschar_eq by auto. auto.
Qed.

Lemma body_memread : semax_body Vprog Gprog f_memread memread_spec.
Proof.
  start_function.
  set (N := Zlength bl + Zlength tl).
  assert_PROP (field_compatible (tarray tuchar N) [] buf /\ isptr pi /\ isptr bo) as Hp
    by entailer!.
  destruct Hp as (Hfc & Hpi & Hbo).
  assert (Hbuf : isptr buf) by (destruct Hfc; auto).
  forward_if (temp _t'1 (Vint Int.one)).
  { forward. entailer!. destruct pi; try contradiction; reflexivity. }
  { assert_PROP False by entailer!. contradiction. }
  forward_if (temp _t'2 (Vint Int.one)).
  { forward. entailer!. destruct bo; try contradiction; reflexivity. }
  { exfalso. apply Int.one_not_zero. auto. }
  forward_if True.
  { forward. entailer!. }
  { exfalso. apply Int.one_not_zero. auto. }
  forward.
  forward_if True.
  { forward. entailer!. }
  { exfalso. lia. }
  forward.
  forward_if.
  { exfalso. lia. }
  forward.
  forward_if.
  { destruct (zle (idx + n) (Zlength bl)); [lia|]. forward. }
  forward.
  destruct (zle (idx + n) (Zlength bl)); [|lia].
  assert (HN : Zlength (map Vubyte bl ++ tl) = N) by (unfold N; list_solve).
  assert (Hmid : sublist idx (idx + n) (map Vubyte bl ++ tl) =
                 map Vubyte (sublist idx (idx + n) bl)) by list_solve.
  rewrite (dec_slice shb (map Vubyte bl ++ tl) N idx n buf) by (first [assumption | unfold N; list_solve]).
  rewrite Hmid.
  rewrite <- data_at_tarray_tschar_tuchar.
  rewrite dec_uchar_schar_ by rep_lia.
  forward_call (sho, shb, bo, offset_val idx buf, n, sublist idx (idx + n) bl).
  { cancel. }
  { list_solve. }
  forward. forward. rewrite add_repr, !data_at_tarray_tschar_tuchar, <- Hmid. forward.
  rewrite (dec_slice shb (map Vubyte bl ++ tl) (Zlength bl + Zlength tl) idx n buf) by (first [assumption | list_solve]). rewrite Hmid. cancel.
Qed.

Lemma dec_code_or_null_nonnull : forall q, q <> nullval -> code_or_null q = code_rep q.
Proof. intros. unfold code_or_null. rewrite if_false by auto. auto. Qed.

Lemma body_write_code_table: semax_body Vprog Gprog f_write_code_table write_code_table_spec.
Proof.
  start_function.
  unfold enc_rep. Intros.
  forward.
  forward_for_simple_bound 256 (EX i : Z, EX cnt : int,
    PROP ()
    LOCAL (temp _count (Vint cnt); temp _out f; temp _se pSE; temp _symbol_count (Vint sc);
           gvars gv; lvar _b (tarray tuchar 4) v_b)
    SEP (fh own f; malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
         iter_sepcon code_or_null codes; data_at_ Tsh (tarray tuchar 4) v_b)).
  - Exists Int.zero. entailer!.
  - rewrite (iter_sepcon_Znth code_or_null codes i) by lia. Intros.
    assert_PROP (is_pointer_or_null (Znth i codes)) by entailer!.
    unfold t_enc. forward.
    forward_if (EX c2 : int,
      PROP ()
      LOCAL (temp _count (Vint c2); temp _i (Vint (Int.repr i)); temp _out f; temp _se pSE;
             temp _symbol_count (Vint sc); gvars gv; lvar _b (tarray tuchar 4) v_b)
      SEP (fh own f; malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
           code_or_null (Znth i codes); iter_sepcon code_or_null (remove_Znth i codes);
           data_at_ Tsh (tarray tuchar 4) v_b)).
    + forward. Exists (Int.add cnt (Int.repr 1)). entailer!.
    + forward. Exists cnt. entailer!.
    + Intros c2. Exists c2. rewrite (iter_sepcon_Znth code_or_null codes i) by lia.
      entailer!.
  - Intros cnt.
    forward_call (Tsh, v_b, cnt).
    Intros bl.
    sep_apply (fh_pre gv own f H).
    forward_call (Tsh, v_b, 1, 4, map Vubyte bl, f, own, gv).
    { list_solve. }
    Intros k.
    change (if own then FILE_handle f else emp) with (fh own f).
    forward_if.
    { forward. Exists (Int.repr 1). unfold enc_rep. entailer!. }
    forward_call (Tsh, v_b, sc).
    Intros bl2.
    sep_apply (fh_pre gv own f H).
    forward_call (Tsh, v_b, 1, 4, map Vubyte bl2, f, own, gv).
    { list_solve. }
    Intros k2.
    change (if own then FILE_handle f else emp) with (fh own f).
    forward_if.
    { forward. Exists (Int.repr 1). unfold enc_rep. entailer!. }
    forward_for_simple_bound 256 (EX i : Z,
      PROP ()
      LOCAL (temp _out f; temp _se pSE; gvars gv; lvar _b (tarray tuchar 4) v_b)
      SEP (fh own f; malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
           iter_sepcon code_or_null codes; data_at_ Tsh (tarray tuchar 4) v_b)).
    + entailer!.
    + rewrite (iter_sepcon_Znth code_or_null codes i) by lia. Intros.
      assert_PROP (is_pointer_or_null (Znth i codes)) by entailer!.
      unfold t_enc. forward.
      forward_if (
        PROP ()
        LOCAL (temp _i (Vint (Int.repr i)); temp _out f; temp _se pSE;
               gvars gv; lvar _b (tarray tuchar 4) v_b)
        SEP (fh own f; malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
             code_or_null (Znth i codes); iter_sepcon code_or_null (remove_Znth i codes);
             data_at_ Tsh (tarray tuchar 4) v_b)).
      * rewrite (dec_code_or_null_nonnull (Znth i codes)) by nullv.
        
        unfold code_rep at 1. Intros nb bits cbl.
        sep_apply (fh_pre gv own f H).
        forward_call (i, f, own, gv).
        { apply prop_right. simpl. rewrite zext8_repr by lia. auto. }
        change (if own then FILE_handle f else emp) with (fh own f).
        forward.
        sep_apply (fh_pre gv own f H).
        unfold MAXBITS in *.
        forward_call (nb, f, own, gv).
        { apply prop_right. simpl. rewrite Int64.Z_mod_modulus_eq, Z.mod_small by rep_lia. auto. }
        change (if own then FILE_handle f else emp) with (fh own f).
        forward.
        forward_call nb.
        pose proof (numbytes_range nb ltac:(lia)).
        forward. rewrite Int64.unsigned_repr by rep_lia.
        forward_if (EX t4 : int,
          PROP ()
          LOCAL (temp _t'4 (Vint t4); temp _p (Znth i codes); temp _i (Vint (Int.repr i)); temp _out f;
                 temp _se pSE; gvars gv; lvar _b (tarray tuchar 4) v_b)
          SEP (fh own f; malloc_token Ews t_enc pSE; data_at Ews t_enc codes pSE;
               malloc_token Ews t_code (Znth i codes); data_at Ews t_code (Vlong (Int64.repr nb), bits) (Znth i codes);
               bits_rep nb bits cbl; iter_sepcon code_or_null (remove_Znth i codes);
               data_at_ Tsh (tarray tuchar 4) v_b))%assert.
        -- unfold bits_rep. destruct (eq_dec bits nullval).
           { Intros. subst nb. change (numbytes 0) with 0 in *. lia. }
           Intros. forward.
           sep_apply (fh_pre gv own f H).
           forward_call (Ews, bits, 1, numbytes nb, map Vubyte cbl, f, own, gv).
           { rewrite Z.mul_1_l. cancel. }
           { list_solve. }

           Intros k3.
           change (if own then FILE_handle f else emp) with (fh own f).
           forward.
           Exists (Int.repr (Z.b2z (negb (Int64.eq (Int64.repr k3) (Int64.repr (numbytes nb)))))).
           unfold bits_rep. rewrite if_false by auto. rewrite Z.mul_1_l. entailer!.
        -- forward. Exists Int.zero. entailer!.
        -- Intros t4.
           forward_if.
           { forward. Exists (Int.repr 1). unfold enc_rep.
             rewrite (iter_sepcon_Znth code_or_null codes i) by lia.
             rewrite (dec_code_or_null_nonnull (Znth i codes)) by nullv.
             unfold code_rep. Exists nb bits cbl. entailer!. }
           forward. entailer!.
           rewrite (dec_code_or_null_nonnull (Znth i codes)) by nullv.
           unfold code_rep. Exists nb bits cbl. entailer!.
      * forward. entailer!.
      * rewrite (iter_sepcon_Znth code_or_null codes i) by lia. entailer!.
    + forward. Exists (Int.repr 0). unfold enc_rep. entailer!.
Qed.

Lemma body_huffman_decode_file : semax_body Vprog Gprog f_huffman_decode_file huffman_decode_file_spec.
Proof.
  start_function.
  forward. forward. forward. forward.
  forward_call (own_i, fi, Tsh, v_root, v_data_count, gv).
  Intros vret. destruct vret as [[[b root] T] dc]. simpl fst in *; simpl snd in *.
  forward_if.
  { destruct b; [discriminate|]. destruct H2 as (-> & -> & ->); auto.
    forward. Exists (Int.repr 1). simpl tree_rep. entailer!. }
  destruct b; [|discriminate].
  forward.
  forward_if (PROP ()
    LOCAL (temp _t'2 (Vint (if eq_dec root nullval then Int.one else Int.zero));
           temp _p nullval; temp _c (Vint (Int.repr 0)); gvars gv;
           lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root;
           temp _in fi; temp _out fo)
    SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
         data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint dc) v_data_count;
         tree_rep T nullval root)).
  { forward. forward. entailer!. match goal with Hx : true = true -> _ |- _ => rewrite (Hx eq_refl eq_refl) end. reflexivity. }
  { forward. entailer!. rewrite if_false by auto. auto. }
  destruct (eq_dec root nullval). forward_if.
  { subst. assert_PROP (T = HNil) as HT by (entailer!; tauto). subst T. simpl tree_rep. Intros. forward. Exists (Int.repr 0). entailer!. }
  { exfalso. apply Int.one_not_zero. auto. }
  forward_if. { exfalso. lia. }
  forward.
  destruct T as [|s|l0 r0].
  { simpl tree_rep. Intros. contradiction. }
  { (* the root is a leaf *)
    simpl tree_rep. Intros c0.
    forward.
    forward_if. 2: { exfalso. unfold typed_false in *. simpl in *. discriminate. }
    forward_loop (EX d : int,
      PROP ()
      LOCAL (temp _in fi; temp _out fo; gvars gv;
             lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root)
      SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
           data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint d) v_data_count;
           malloc_token Ews t_node root;
           data_at Ews t_node (Vint (Int.repr 1), (Vlong c0, (nullval, (nullval,
             (nullval, Vint (Int.repr s)))))) root))%assert
    break: (EX d : int,
      PROP ()
      LOCAL (temp _in fi; temp _out fo; gvars gv;
             lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root)
      SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
           data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint d) v_data_count;
           malloc_token Ews t_node root;
           data_at Ews t_node (Vint (Int.repr 1), (Vlong c0, (nullval, (nullval,
             (nullval, Vint (Int.repr s)))))) root))%assert.
    - Exists dc. entailer!.
    - Intros d. forward. forward.
      forward_if.
      2: { forward. Exists (Int.sub d (Int.repr 1)). entailer!. }
      forward. forward. { entailer!. match goal with Hs : 0 <= s <= Byte.max_unsigned |- _ => apply Hs end. }
      sep_apply (fh_pre gv own_o fo H0).
      forward_call (s, fo, own_o, gv).
      change (if own_o then FILE_handle fo else emp) with (fh own_o fo).
      Exists (Int.sub d (Int.repr 1)). entailer!.
    - Intros d. forward.
      forward_call (HLeaf s, nullval, root, gv).
      { simpl tree_rep. Exists c0. entailer!. }
      forward. Exists (Int.repr 0). entailer!. }
  (* the root is a node *)
  simpl tree_rep. Intros c0 sym0 pl0 pr0.
  forward.
  forward_if. { exfalso. unfold typed_true in *. simpl in *. discriminate. }
  forward.
  forward_loop (EX d : int, EX cs : list frame, EX p : val, EX l : htree, EX r : htree,
      EX cv : Z,
      PROP (isptr root; ctx_ok cs; plug cs (HNode l r) = HNode l0 r0; top cs p = root)
      LOCAL (temp _p p; temp _c (Vint (Int.repr cv)); temp _in fi; temp _out fo; gvars gv;
             lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root)
      SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
           data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint d) v_data_count;
           seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert
  break: (EX d : int, EX cs : list frame, EX p : val, EX l : htree, EX r : htree,
      EX cv : Z,
      PROP (isptr root; ctx_ok cs; plug cs (HNode l r) = HNode l0 r0; top cs p = root)
      LOCAL (temp _p p; temp _c (Vint (Int.repr cv)); temp _in fi; temp _out fo; gvars gv;
             lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root)
      SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
           data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint d) v_data_count;
           seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert.
  { Exists dc (@nil frame) root l0 r0 0. simpl seg. simpl tree_rep.
    Exists c0 sym0 pl0 pr0. entailer!. }
  { Intros d cs p l r cv.
    forward.
    forward_if (EX v4 : int, EX cv' : Z,
      PROP (v4 <> Int.zero -> 0 <= cv' <= 255)
      LOCAL (temp _t'4 (Vint v4); temp _p p; temp _c (Vint (Int.repr cv')); temp _in fi;
             temp _out fo; gvars gv;
             lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root)
      SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
           data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint d) v_data_count;
           seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert.
    { sep_apply (fh_pre gv own_i fi H).
      forward_call (fi, own_i, gv).
      Intros rc.
      change (if own_i then FILE_handle fi else emp) with (fh own_i fi).
      forward. forward.
      Exists (Int.repr (if zeq rc (-1) then 0 else 1)) rc.
      entailer!.
      match goal with Hr : rc = -1 \/ _ |- _ => rename Hr into Hrc end.
      split.
      { intros Hn. destruct (zeq rc (-1)); [subst; exfalso; apply Hn; reflexivity|].
        destruct Hrc; [contradiction|auto]. }
      destruct (zeq rc (-1)). { subst. reflexivity. }
      destruct Hrc as [Hr|Hr]; [contradiction|].
      rewrite Int.eq_false; [reflexivity|].
      intro E. apply repr_inj_signed in E; rep_lia. }
    { forward. Exists Int.zero cv. entailer!. }
    Intros v4 cv'.
    forward_if.
    2: { forward. Exists d cs p l r cv'. entailer!. }
    assert (Hcv : 0 <= cv' <= 255) by auto.
    forward. forward.
    forward_loop (EX d2 : int, EX cs2 : list frame, EX p2 : val, EX l2 : htree, EX r2 : htree,
        EX m : Z,
      PROP (isptr root; ctx_ok cs2; plug cs2 (HNode l2 r2) = HNode l0 r0; top cs2 p2 = root;
            0 <= m <= 255)
      LOCAL (temp _mask (Vint (Int.repr m)); temp _byte (Vint (Int.repr cv')); temp _p p2;
             temp _c (Vint (Int.repr cv')); temp _in fi; temp _out fo; gvars gv;
             lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root)
      SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
           data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint d2) v_data_count;
           seg cs2 p2; tree_rep (HNode l2 r2) (parent_of cs2) p2))%assert
    break: (EX d : int, EX cs : list frame, EX p : val, EX l : htree, EX r : htree,
      EX cv : Z,
      PROP (isptr root; ctx_ok cs; plug cs (HNode l r) = HNode l0 r0; top cs p = root)
      LOCAL (temp _p p; temp _c (Vint (Int.repr cv)); temp _in fi; temp _out fo; gvars gv;
             lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root)
      SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
           data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint d) v_data_count;
           seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert.
    { Exists d cs p l r 1. entailer!. rewrite !zext8_repr by lia. auto. }
    { Intros d2 cs2 p2 l2 r2 m.
      forward.
      forward_if (EX v7 : int,
        PROP ()
        LOCAL (temp _t'7 (Vint v7); temp _mask (Vint (Int.repr m));
               temp _byte (Vint (Int.repr cv')); temp _p p2;
               temp _c (Vint (Int.repr cv')); temp _in fi; temp _out fo; gvars gv;
               lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root)
        SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
             data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint d2) v_data_count;
             seg cs2 p2; tree_rep (HNode l2 r2) (parent_of cs2) p2))%assert.
      { forward. match goal with |- context [temp _t'7 (Vint ?v)] => Exists v end. entailer!. }
      { forward. Exists Int.zero. entailer!. }
      Intros v7.
      forward_if.
      2: { forward. Exists d2 cs2 p2 l2 r2 cv'. entailer!. }
      simpl tree_rep. Intros c2 sym2 pl2 pr2.
      forward_if (EX b : bool,
        PROP ()
        LOCAL (temp _t'8 (if b then pr2 else pl2); temp _mask (Vint (Int.repr m));
               temp _byte (Vint (Int.repr cv')); temp _p p2;
               temp _c (Vint (Int.repr cv')); temp _in fi; temp _out fo; gvars gv;
               lvar _data_count tuint v_data_count; lvar _root (tptr t_node) v_root)
        SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
             data_at Tsh (tptr t_node) root v_root; data_at Tsh tuint (Vint d2) v_data_count;
             seg cs2 p2; malloc_token Ews t_node p2;
             data_at Ews t_node (Vint (Int.repr 0), (Vlong c2, (parent_of cs2, (pl2, (pr2, sym2))))) p2;
             tree_rep l2 p2 pl2; tree_rep r2 p2 pr2))%assert.
      { forward. forward. Exists true. entailer!. }
      { forward. forward. Exists false. entailer!. }
      Intros b.
      forward.
      sep_apply (dec_descend b cs2 p2 c2 sym2 l2 r2 pl2 pr2 ltac:(assumption)). Intros.
      destruct (dec_descend_facts b cs2 p2 c2 sym2 l2 r2 pl2 pr2 ltac:(assumption))
        as (Hok3 & Hpar3 & Htop3 & Hplug3).
      revert Hok3 Hpar3 Htop3 Hplug3.
      generalize (dec_frame_of b p2 (parent_of cs2) c2 sym2 l2 r2 pl2 pr2 :: cs2) as cs3.
      generalize (if b then r2 else l2) as t3.
      generalize (if b then pr2 else pl2) as p3.
      intros p3 t3 cs3 Hok3 Hpar3 Htop3 Hplug3.
      rewrite <- Hpar3.
      match goal with Hp: plug cs2 _ = _ , Ht : top cs2 p2 = _ |- _ =>
        rewrite Hp in Hplug3; rewrite Ht in Htop3 end.
      forward_if.
      { forward.
        sep_apply (dec_zip_up cs3 t3 p3 Hok3).
        rewrite Hplug3, Htop3.
        forward_call (HNode l0 r0, nullval, root, gv).
        forward. Exists (Int.repr 1). entailer!. }
      forward.
      set (m' := Int.unsigned (Int.zero_ext 8 (Int.shl (Int.repr m) (Int.repr 1)))).
      assert (Hm' : 0 <= m' <= 255) by apply zext8_unsigned.
      destruct t3 as [|s3|l3 r3].
      { simpl tree_rep. Intros. contradiction. }
      { simpl tree_rep. Intros c3.
        forward.
        forward_if. 2: { exfalso. unfold typed_false in *. simpl in *. discriminate. }
        forward. { entailer!. match goal with Hs : 0 <= s3 <= Byte.max_unsigned |- _ => apply Hs end. }
        sep_apply (fh_pre gv own_o fo H0).
        forward_call (s3, fo, own_o, gv).
        change (if own_o then FILE_handle fo else emp) with (fh own_o fo).
        forward. forward. forward.
        assert (Hfold : malloc_token Ews t_node p3 *
          data_at Ews t_node (Vint (Int.repr 1), (Vlong c3, (parent_of cs3, (nullval,
            (nullval, Vint (Int.repr s3)))))) p3
          |-- tree_rep (HLeaf s3) (parent_of cs3) p3)
          by (simpl tree_rep; Exists c3; entailer!).
        sep_apply Hfold.
        sep_apply (dec_zip_up cs3 (HLeaf s3) p3 Hok3).
        rewrite Hplug3, Htop3.
        Exists (Int.sub d2 (Int.repr 1)) (@nil frame) root l0 r0 m'.
        simpl seg. entailer!. { unfold m'. rewrite Int.repr_unsigned. auto. } apply derives_refl. }
      { simpl tree_rep. Intros c3 sym3 pl3 pr3.
        forward.
        forward_if. { exfalso. unfold typed_true in *. simpl in *. discriminate. }
        forward.
        Exists d2 cs3 p3 l3 r3 m'. simpl tree_rep. Exists c3 sym3 pl3 pr3. entailer!.
        unfold m'. rewrite Int.repr_unsigned. auto. } }
    }
  { Intros d cs p l r cv.
    forward.
    sep_apply (dec_zip_up cs (HNode l r) p ltac:(assumption)).
    match goal with Hp: plug cs _ = _ , Ht : top cs p = _ |- _ => rewrite Hp, Ht end.
    forward_call (HNode l0 r0, nullval, root, gv).
    forward. Exists (Int.repr 0). entailer!. }
Qed.

Lemma dec_numbytes_small : forall nb, 1 <= nb <= 255 -> 1 <= numbytes nb <= 32.
Proof.
  intros. unfold numbytes.
  pose proof (Z.div_mod nb 8 ltac:(lia)). pose proof (Z.mod_pos_bound nb 8 ltac:(lia)).
  destruct (Z.eq_dec (nb mod 8) 0); nia.
Qed.

Definition dec_shc : share := Share.comp Ews.
Lemma dec_shc_eq : dec_shc = Share.comp Ews.
Proof. reflexivity. Qed.

Lemma dec_rejoin : forall v p,
  data_at Ews (tarray tschar 4) v p * data_at_ dec_shc (tarray tuchar 4) p
  |-- data_at_ Tsh (tarray tuchar 4) p.
Proof.
  intros. rewrite dec_shc_eq. sep_apply (data_at_data_at_ Ews (tarray tschar 4)).
  rewrite <- dec_uchar_schar_ by rep_lia.
  rewrite (data_at__share_join _ _ _ _ _ (comp_join_top Ews)). auto.
Qed.

Lemma dec_rejoin' : forall v p,
  data_at Ews (tarray tuchar 4) v p * data_at_ dec_shc (tarray tuchar 4) p
  |-- data_at_ Tsh (tarray tuchar 4) p.
Proof.
  intros. rewrite dec_shc_eq. sep_apply (data_at_data_at_ Ews (tarray tuchar 4)).
  rewrite (data_at__share_join _ _ _ _ _ (comp_join_top Ews)). auto.
Qed.

#[local] Opaque dec_shc.

Lemma dec_fread_full : forall sh n (bs : list byte) p, Zlength bs = n ->
  data_at sh (tarray tschar (1 * n)) (map Vbyte bs ++ Zrepeat Vundef (1 * (n - n))) p =
  data_at sh (tarray tuchar n) (map Vubyte bs) p.
Proof.
  intros. rewrite Z.mul_1_l, Z.sub_diag. simpl Zrepeat. rewrite app_nil_r.
  apply data_at_tarray_tschar_tuchar.
Qed.

Lemma dec_fread_part : forall sh n (l : list val) p, 0 <= n < Ptrofs.modulus ->
  data_at sh (tarray tschar (1 * n)) l p |-- data_at_ sh (tarray tuchar n) p.
Proof.
  intros. rewrite Z.mul_1_l. sep_apply (data_at_data_at_ sh (tarray tschar n)).
  rewrite dec_uchar_schar_ by auto. auto.
Qed.

Lemma dec_eq64 : forall k n, Int64.eq (Int64.repr k) (Int64.repr n) = true ->
  Int64.unsigned (Int64.repr k) = Int64.unsigned (Int64.repr n).
Proof. intros. apply Int64.same_if_eq in H. rewrite H. auto. Qed.

Lemma dec_ltu0 : forall db, Int.ltu (Int.repr 0) db = false -> db = Int.zero.
Proof.
  intros. unfold Int.ltu in H. destruct (zlt _ _); [discriminate|].
  rewrite Int.unsigned_repr in g by rep_lia. pose proof (Int.unsigned_range db).
  rewrite <- (Int.repr_unsigned db). replace (Int.unsigned db) with 0 by lia. reflexivity.
Qed.

Ltac fgetc_ok rc :=
  match goal with Hr : rc = -1 \/ _ |- _ =>
    let Hx := fresh "Hx" in
    assert (Hx : 0 <= rc <= 255) by (destruct Hr as [Hr|Hr];
      [subst; exfalso; match goal with Hn : _ <> _ |- _ => apply Hn; reflexivity end | exact Hr]);
    clear Hr end.

Lemma body_read_code_table : semax_body Vprog Gprog f_read_code_table read_code_table_spec.
Proof.
  start_function.
  forward. forward. change (Vlong (Int64.repr (Int.signed (Int.repr 0)))) with nullval.
  sep_apply (fh_pre gv own f H).
  rewrite <- (data_at__share_join _ _ _ (tarray tuchar 4) _ (comp_join_top Ews)).
  rewrite <- dec_shc_eq.
  rewrite dec_uchar_schar_ by rep_lia.
  forward_call (v_b, 1, 4, f, own, gv).
  { rewrite Z.mul_1_l. cancel. }
  Intros vret. destruct vret as [k bs]. simpl fst in *; simpl snd in *.
  change (if own then FILE_handle f else emp) with (fh own f).
  forward_if.
  { forward. Exists false nullval HNil Int.zero. simpl tree_rep.
    sep_apply dec_rejoin. entailer!. }
  assert (k = 4) by (apply dec_eq64 in H2; rewrite !Int64.unsigned_repr in H2 by rep_lia; lia). subst k.
  rewrite (dec_fread_full Ews 4 bs v_b) by lia.
  forward_call (Ews, v_b, bs).
  Intros r1.

  forward_if.
  { forward. Exists false nullval HNil Int.zero. simpl tree_rep.
    sep_apply dec_rejoin'. entailer!. }
  forward.
  sep_apply (data_at_data_at_ Ews (tarray tuchar 4)).
  rewrite dec_uchar_schar_ by rep_lia.
  sep_apply (fh_pre gv own f H).
  forward_call (v_b, 1, 4, f, own, gv).
  Intros vret. destruct vret as [k2 bs2]. simpl fst in *; simpl snd in *.
  change (if own then FILE_handle f else emp) with (fh own f).
  forward_if.
  { forward. Exists false nullval HNil Int.zero. simpl tree_rep.
    sep_apply dec_rejoin. entailer!. }
  assert (k2 = 4).
  { match goal with Hx : Int64.eq (Int64.repr k2) _ = true |- _ =>
      apply dec_eq64 in Hx; rewrite !Int64.unsigned_repr in Hx by rep_lia; lia end. }
  subst k2.
  rewrite (dec_fread_full Ews 4 bs2 v_b) by lia.
  assert (Hbs2 : Zlength bs2 = 4) by lia. clear H1 H2 H5 H6 H0 H4.
  freeze FR := (data_at_ dec_shc _ v_b) (fh own f) (mem_mgr gv) (oom gv) (data_at shr _ _ ro) (data_at shr _ _ dbo).
  forward_call (Ews, v_b, bs2).
  Intros db.
  thaw FR. sep_apply dec_rejoin'.
  forward_if (EX v5 : int,
    PROP (v5 = Int.zero -> Int.unsigned r1 = 0 -> db = Int.zero)
    LOCAL (temp _t'5 (Vint v5); temp _count (Vint r1); temp _dataBytes (Vint db);
           temp _root nullval;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _in f; temp _rootOut ro;
           temp _dataBytesOut dbo)
    SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
         data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo))%assert.
  { forward. Exists (if Int.ltu (Int.repr 0) db then Int.one else Int.zero).
    entailer!.
    split; [intros Hz _; destruct (Int.ltu (Int.repr 0) db) eqn:E; [exfalso; apply Int.one_not_zero; auto | apply dec_ltu0; auto] | destruct (Int.ltu (Int.repr 0) db); reflexivity].
  }
  { forward. Exists Int.zero. entailer!. exfalso.
    match goal with Hn : r1 <> _, Hc : Int.unsigned r1 = 0 |- _ => apply Hn;
      rewrite <- (Int.repr_unsigned r1), Hc; reflexivity end. }
  Intros v5.
  forward_if.
  { forward. Exists false nullval HNil Int.zero. simpl tree_rep. entailer!. }
  forward_loop (EX cnt : Z, EX root : val, EX T : htree,
    PROP (0 <= cnt <= 256; root = nullval -> cnt = Int.unsigned r1;
          Int.unsigned r1 = 0 -> db = Int.zero)
    LOCAL (temp _count (Vint (Int.repr cnt)); temp _root root; temp _dataBytes (Vint db);
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _in f; temp _rootOut ro;
           temp _dataBytesOut dbo)
    SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
         data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo;
         tree_rep T nullval root))%assert
  break: (EX root : val, EX T : htree,
    PROP (root = nullval -> db = Int.zero)
    LOCAL (temp _root root; temp _dataBytes (Vint db);
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _in f; temp _rootOut ro;
           temp _dataBytesOut dbo)
    SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
         data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo;
         tree_rep T nullval root))%assert.
  { Exists (Int.unsigned r1) nullval HNil. simpl tree_rep. entailer!.
    rewrite Int.repr_unsigned; auto. }
  { Intros cnt root T.
    forward. forward.
    forward_if.
    2: { forward. Exists root T. entailer!.
      match goal with Hc : nullval = nullval -> ?c = Int.unsigned r1,
                      Hd : Int.unsigned r1 = 0 -> _ |- _ =>
        apply Hd; rewrite <- (Hc eq_refl); lia end. }
    forward.
    sep_apply (fh_pre gv own f H).
    forward_call (f, own, gv).
    Intros rc1.
    change (if own then FILE_handle f else emp) with (fh own f).
    forward.
    forward_if.
    { forward_call (T, nullval, root, gv).
      forward. Exists false nullval HNil Int.zero. simpl tree_rep. entailer!. }
    fgetc_ok rc1.
    forward.
    sep_apply (fh_pre gv own f H).
    forward_call (f, own, gv).
    Intros rc2.
    change (if own then FILE_handle f else emp) with (fh own f).
    forward.
    forward_if.
    { forward_call (T, nullval, root, gv).
      forward. Exists false nullval HNil Int.zero. simpl tree_rep. entailer!. }
    fgetc_ok rc2.
    forward.
    rewrite !zext8_repr by lia.
    forward_if (EX root' : val, EX T' : htree,
      PROP (root' <> nullval)
      LOCAL (temp _root root'; temp _numbits (Vint (Int.repr rc2));
             temp _symbol (Vint (Int.repr rc1));
             temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
             temp _dataBytes (Vint db);
             lvar _b (tarray tuchar 4) v_b; gvars gv; temp _in f; temp _rootOut ro;
             temp _dataBytesOut dbo)
      SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
           data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo;
           tree_rep T' nullval root'))%assert.
    { assert_PROP (T = HNil) as HT by (entailer!; tauto). subst T. simpl tree_rep. Intros.
      subst root.
      forward_if.
      { forward_if.
        { forward. Exists false nullval HNil Int.zero. simpl tree_rep. entailer!. }
        forward_call (rc1, gv).
        Intros q.
        assert_PROP (q <> nullval) as Hq
          by (sep_apply (dec_leaf_nonnull rc1 nullval q); entailer!).
        forward. forward. forward.
        Exists true q (HLeaf rc1) db. entailer!. }
      forward_call (Int64.repr 0, nullval, nullval, gv).
      Intros q.
      forward.
      Exists q (HNode HNil HNil). simpl tree_rep. Exists (Int64.repr 0) Vundef nullval nullval.
      entailer!. }
    { forward. Exists root T. entailer!. }
    Intros root' T'.
    forward_if.
    { forward_call (T', nullval, root', gv).
      forward. Exists false nullval HNil Int.zero. simpl tree_rep. entailer!. }
    assert (Hnb : 1 <= rc2 <= 255).
    { destruct (zeq rc2 0); [subst; exfalso;
        first [match goal with Hn : ?a <> ?a |- _ => exact (Hn eq_refl) end | lia] | lia]. }
    forward_if True.
    { forward. entailer!. }
    { assert_PROP False by entailer!. contradiction. }
    Intros.
    forward.
    forward_call rc2.
    pose proof (dec_numbytes_small rc2 Hnb) as Hnby.
    forward.
    rewrite Int64.unsigned_repr by rep_lia. rewrite !zext8_repr by lia.
    forward_call (tarray tuchar (numbytes rc2), gv).
    all: try (simpl; rewrite Z.max_r by lia; rep_lia).
    Intros bytes.
    assert_PROP (isptr bytes) as Pb by entailer!.
    rewrite (dec_uchar_schar_ Ews (numbytes rc2) bytes) by rep_lia.
    sep_apply (fh_pre gv own f H).
    forward_call (bytes, 1, numbytes rc2, f, own, gv).
    { rewrite Z.mul_1_l. cancel. }
    Intros vret. destruct vret as [k bs3]. simpl fst in *; simpl snd in *.
    change (if own then FILE_handle f else emp) with (fh own f).
    forward_if.
    { sep_apply (dec_fread_part Ews (numbytes rc2)
        (map Vbyte bs3 ++ Zrepeat Vundef (1 * (numbytes rc2 - k))) bytes ltac:(rep_lia)).
      forward_call (tarray tuchar (numbytes rc2), bytes, gv).
      { rewrite if_false by (apply isptr_not_null; auto). cancel. }
      forward_call (T', nullval, root', gv).
      forward. Exists false nullval HNil Int.zero. simpl tree_rep. entailer!. }
    assert (k = numbytes rc2).
    { match goal with Hx : Int64.eq (Int64.repr k) _ = true |- _ =>
        apply dec_eq64 in Hx; rewrite Int.unsigned_repr in Hx by rep_lia;
        rewrite !Int64.unsigned_repr in Hx by rep_lia; lia end. }
    subst k.
    rewrite (dec_fread_full Ews (numbytes rc2) bs3 bytes) by lia.
    assert (Hbs3 : Zlength bs3 = numbytes rc2) by lia.
    rewrite <- Hbs3.
    forward_for_simple_bound rc2 (EX i : Z, EX p : val, EX cs : list frame, EX t : htree,
      PROP (ctx_ok cs; top cs p = root'; t <> HNil)
      LOCAL (temp _p p; temp _bytes bytes; temp _numbits (Vint (Int.repr rc2));
             temp _symbol (Vint (Int.repr rc1)); temp _root root';
             temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
             temp _dataBytes (Vint db); lvar _b (tarray tuchar 4) v_b; gvars gv;
             temp _in f; temp _rootOut ro; temp _dataBytesOut dbo)
      SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
           data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo;
           malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
           data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
           seg cs p; tree_rep t (parent_of cs) p))%assert.
    { assert_PROP (T' <> HNil) as HT'.
      { entailer!.
        match goal with Hn : ?x <> nullval, Hi : ?x = nullval <-> HNil = HNil |- _ =>
          apply Hn, Hi; reflexivity end. }
      Exists root' (@nil frame) T'. simpl seg. entailer!. apply derives_refl. }
    { match goal with |- semax _ ?P _ _ => let P' := eval cbv beta in P in change P with P' end.
      Intros p cs t.
      destruct t as [|s|l r]; [contradiction| |].
      { simpl tree_rep. Intros c.
        forward.
        forward_if. 2: { exfalso. unfold typed_false in *. simpl in *. discriminate. }
        forward_call (tarray tuchar (Zlength bs3), bytes, gv).
        { rewrite if_false by (apply isptr_not_null; auto).
          sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength bs3))). cancel. }
        assert (Hfold : malloc_token Ews t_node p *
          data_at Ews t_node (Vint (Int.repr 1), (Vlong c, (parent_of cs, (nullval,
            (nullval, Vint (Int.repr s)))))) p
          |-- tree_rep (HLeaf s) (parent_of cs) p)
          by (simpl tree_rep; Exists c; entailer!).
        sep_apply Hfold.
        sep_apply (dec_zip_up cs (HLeaf s) p ltac:(assumption)).
        match goal with Ht : top cs p = _ |- _ => rewrite Ht end.
        forward_call (plug cs (HLeaf s), nullval, root', gv).
        forward. Exists false nullval HNil Int.zero. simpl tree_rep. entailer!. }
      simpl tree_rep. Intros c sym pl pr.
      forward.
      forward_if. { exfalso. unfold typed_true in *. simpl in *. discriminate. }
      assert_PROP (isptr p) as Pp by entailer!.
      forward_call (Ews, bytes, bs3, i).
      { pose proof (numbytes_bound i rc2 ltac:(lia)). repeat split; rep_lia. }
      Intros bit.
      forward_if (EX p2 : val, EX cs2 : list frame, EX t2 : htree,
        PROP (ctx_ok cs2; top cs2 p2 = root'; t2 <> HNil)
        LOCAL (temp _p p2; temp _curbit (Vint (Int.repr i));
               temp _bytes bytes; temp _numbits (Vint (Int.repr rc2));
               temp _symbol (Vint (Int.repr rc1)); temp _root root';
               temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
               temp _dataBytes (Vint db); lvar _b (tarray tuchar 4) v_b; gvars gv;
               temp _in f; temp _rootOut ro; temp _dataBytesOut dbo)
        SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
             data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo;
             malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
             data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
             seg cs2 p2; tree_rep t2 (parent_of cs2) p2))%assert.
      { (* bit 1: the one child *)
        forward_if True. { forward. entailer!. } { assert_PROP False by entailer!. contradiction. }
        Intros.
        forward.
        forward_if (EX pr' : val, EX r' : htree,
          PROP (pr' <> nullval)
          LOCAL (temp _p p; temp _curbit (Vint (Int.repr i));
                 temp _bytes bytes; temp _numbits (Vint (Int.repr rc2));
                 temp _symbol (Vint (Int.repr rc1)); temp _root root';
                 temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
                 temp _dataBytes (Vint db); lvar _b (tarray tuchar 4) v_b; gvars gv;
                 temp _in f; temp _rootOut ro; temp _dataBytesOut dbo)
          SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
               data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo;
               malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
               data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
               seg cs p; malloc_token Ews t_node p;
               data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (pl, (pr', sym))))) p;
               tree_rep l p pl; tree_rep r' p pr'))%assert.
        { assert_PROP (r = HNil) as Hr by (entailer!; tauto). subst r. simpl tree_rep. Intros.
          subst pr.
          forward_if (EX q : val, EX v1 : val, EX v2 : val, EX v3 : val, EX r' : htree,
            PROP (dec_fresh_ok r' v1 v2 v3)
            LOCAL (temp _t'16 q; temp _p p; temp _curbit (Vint (Int.repr i));
                   temp _bytes bytes; temp _numbits (Vint (Int.repr rc2));
                   temp _symbol (Vint (Int.repr rc1)); temp _root root';
                   temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
                   temp _dataBytes (Vint db); lvar _b (tarray tuchar 4) v_b; gvars gv;
                   temp _in f; temp _rootOut ro; temp _dataBytesOut dbo)
            SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
                 data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo;
                 malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
                 data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
                 seg cs p; malloc_token Ews t_node p;
                 data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (pl, (nullval, sym))))) p;
                 tree_rep l p pl; malloc_token Ews t_node q;
                 data_at Ews t_node (v1, (v2, (nullval, (nullval, (nullval, v3))))) q))%assert.
          { forward_call (rc1, gv). Intros q. simpl tree_rep. Intros cq. forward.
            Exists q (Vint (Int.repr 1)) (Vlong cq) (Vint (Int.repr rc1)) (HLeaf rc1).
            entailer!. apply dec_fresh_leaf. rep_lia. }
          { forward_call (Int64.repr 0, nullval, nullval, gv). Intros q. forward.
            Exists q (Vint (Int.repr 0)) (Vlong (Int64.repr 0)) Vundef (HNode HNil HNil).
            entailer!. apply dec_fresh_node. }
          Intros q v1 v2 v3 r'.
          forward. forward.
          forward_if True. { forward. entailer!. } { assert_PROP False by entailer!. contradiction. }
          Intros.
          forward. forward.
          assert_PROP (isptr q) as Pq by entailer!.
          sep_apply (dec_fresh_fold r' v1 v2 v3 p q ltac:(assumption) ltac:(auto)).
          Exists q r'. entailer!. all: try (apply isptr_not_null; auto). }
        { forward. Exists pr r. entailer!. }
        Intros pr' r'.
        forward.
        forward_if True. { forward. entailer!. } { assert_PROP False by entailer!. contradiction. }
        Intros.
        forward.
        sep_apply (dec_descend_one cs p c sym l r' pl pr' ltac:(assumption)).
        destruct (dec_facts true cs p c sym l r' pl pr' pr' ltac:(assumption)) as (Hok3 & Hpar3 & Htop3).
        Exists pr' (dec_frame_of true p (parent_of cs) c sym l r' pl pr' :: cs) r'.
        rewrite Hpar3. entailer!.
        match goal with Hn : ?x <> nullval, Hi : ?x = nullval <-> HNil = HNil |- _ =>
          apply Hn, Hi; reflexivity end. }
      { (* bit 0: the zero child *)
        forward_if True. { forward. entailer!. } { assert_PROP False by entailer!. contradiction. }
        Intros.
        forward.
        forward_if (EX pl' : val, EX l' : htree,
          PROP (pl' <> nullval)
          LOCAL (temp _p p; temp _curbit (Vint (Int.repr i));
                 temp _bytes bytes; temp _numbits (Vint (Int.repr rc2));
                 temp _symbol (Vint (Int.repr rc1)); temp _root root';
                 temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
                 temp _dataBytes (Vint db); lvar _b (tarray tuchar 4) v_b; gvars gv;
                 temp _in f; temp _rootOut ro; temp _dataBytesOut dbo)
          SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
               data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo;
               malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
               data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
               seg cs p; malloc_token Ews t_node p;
               data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (pl', (pr, sym))))) p;
               tree_rep l' p pl'; tree_rep r p pr))%assert.
        { assert_PROP (l = HNil) as Hl by (entailer!; tauto). subst l. simpl tree_rep. Intros.
          subst pl.
          forward_if (EX q : val, EX v1 : val, EX v2 : val, EX v3 : val, EX l' : htree,
            PROP (dec_fresh_ok l' v1 v2 v3)
            LOCAL (temp _t'19 q; temp _p p; temp _curbit (Vint (Int.repr i));
                   temp _bytes bytes; temp _numbits (Vint (Int.repr rc2));
                   temp _symbol (Vint (Int.repr rc1)); temp _root root';
                   temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
                   temp _dataBytes (Vint db); lvar _b (tarray tuchar 4) v_b; gvars gv;
                   temp _in f; temp _rootOut ro; temp _dataBytesOut dbo)
            SEP (data_at_ Tsh (tarray tuchar 4) v_b; fh own f; mem_mgr gv; oom gv;
                 data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo;
                 malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
                 data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
                 seg cs p; malloc_token Ews t_node p;
                 data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (nullval, (pr, sym))))) p;
                 tree_rep r p pr; malloc_token Ews t_node q;
                 data_at Ews t_node (v1, (v2, (nullval, (nullval, (nullval, v3))))) q))%assert.
          { forward_call (rc1, gv). Intros q. simpl tree_rep. Intros cq. forward.
            Exists q (Vint (Int.repr 1)) (Vlong cq) (Vint (Int.repr rc1)) (HLeaf rc1).
            entailer!. apply dec_fresh_leaf. rep_lia. }
          { forward_call (Int64.repr 0, nullval, nullval, gv). Intros q. forward.
            Exists q (Vint (Int.repr 0)) (Vlong (Int64.repr 0)) Vundef (HNode HNil HNil).
            entailer!. apply dec_fresh_node. }
          Intros q v1 v2 v3 l'.
          forward. forward.
          forward_if True. { forward. entailer!. } { assert_PROP False by entailer!. contradiction. }
          Intros.
          forward. forward.
          assert_PROP (isptr q) as Pq by entailer!.
          sep_apply (dec_fresh_fold l' v1 v2 v3 p q ltac:(assumption) ltac:(auto)).
          Exists q l'. entailer!. all: try (apply isptr_not_null; auto). }
        { forward. Exists pl l. entailer!. }
        Intros pl' l'.
        forward.
        forward_if True. { forward. entailer!. } { assert_PROP False by entailer!. contradiction. }
        Intros.
        forward.
        sep_apply (dec_descend_zero cs p c sym l' r pl' pr ltac:(assumption)).
        destruct (dec_facts false cs p c sym l' r pl' pr pl' ltac:(assumption)) as (Hok3 & Hpar3 & Htop3).
        Exists pl' (dec_frame_of false p (parent_of cs) c sym l' r pl' pr :: cs) l'.
        rewrite Hpar3. entailer!.
        match goal with Hn : ?x <> nullval, Hi : ?x = nullval <-> HNil = HNil |- _ =>
          apply Hn, Hi; reflexivity end. }
      Intros p2 cs2 t2. Exists p2 cs2 t2. entailer!. }
    Intros p cs t.
    forward_call (tarray tuchar (Zlength bs3), bytes, gv).
    { rewrite if_false by (apply isptr_not_null; auto).
      sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength bs3))). cancel. }
    sep_apply (dec_zip_up cs t p ltac:(assumption)).
    match goal with Ht : top cs p = _ |- _ => rewrite Ht end.
    Exists (cnt - 1) root' (plug cs t). entailer!. }
  Intros root T.
  forward. forward. forward.
  Exists true root T db. entailer!.
Qed.

Lemma dec_uchar1_ : forall sh p,
  data_at_ sh tuchar p = data_at_ sh (tarray tuchar 1) p.
Proof.
  intros. unfold data_at_, field_at_.
  change (default_val (tarray tuchar 1)) with [default_val tuchar].
  symmetry. apply (data_at_singleton_array_eq sh tuchar (default_val tuchar)). auto.
Qed.

Lemma dec_uchar1 : forall sh (bl : list byte) i p, 0 <= i < Zlength bl ->
  data_at sh (tarray tuchar 1) (map Vubyte (sublist i (i + 1) bl)) p =
  data_at sh tuchar (Vubyte (Znth i bl)) p.
Proof.
  intros. apply data_at_singleton_array_eq.
  rewrite sublist_len_1 by lia. reflexivity.
Qed.

Lemma body_read_code_table_from_memory :
  semax_body Vprog Gprog f_read_code_table_from_memory read_code_table_from_memory_spec.
Proof.
  start_function.
  forward_call (Int64.repr 0, nullval, nullval, gv).
  Intros root.
  assert_PROP (isptr root) as Proot by entailer!.
  sep_apply (dec_fresh_fold (HNode HNil HNil) (Vint (Int.repr 0)) (Vlong (Int64.repr 0)) Vundef
    nullval root (dec_fresh_node _ _) ltac:(simpl; auto)).
  forward_call (shb, buf, bl, tl, shi, pi, idx, Tsh, v_b, 4).
  destruct (zle (idx + 4) (Zlength bl)) as [Hle|Hgt]; cbv iota beta.
  2: { forward_if. 2: { exfalso. apply Int.one_not_zero. auto. }
       forward_call (HNode HNil HNil, nullval, root, gv).
       forward. Exists nullval HNil idx Vundef. simpl tree_rep. entailer!. }
  forward_if. { exfalso. match goal with Hn : _ <> _ |- _ => apply Hn; reflexivity end. }
  Intros.
  forward_call (Tsh, v_b, sublist idx (idx + 4) bl).
  { list_solve. }
  Intros r1.
  forward_call (shb, buf, bl, tl, shi, pi, idx + 4, Tsh, v_b, 4).
  destruct (zle (idx + 4 + 4) (Zlength bl)) as [Hle2|Hgt2]; cbv iota beta.
  2: { forward_if. 2: { exfalso. apply Int.one_not_zero. auto. }
       forward_call (HNode HNil HNil, nullval, root, gv).
       forward. Exists nullval HNil (idx + 4) Vundef. simpl tree_rep. entailer!. }
  forward_if. { exfalso. match goal with Hn : _ <> _ |- _ => apply Hn; reflexivity end. }
  Intros.
  forward_call (Tsh, v_b, sublist (idx + 4) (idx + 4 + 4) bl).
  { list_solve. }
  Intros db.
  forward.
  forward_if (EX v6 : int,
    PROP ()
    LOCAL (temp _t'6 (Vint v6); temp _count (Vint r1); temp _root root;
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
    SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (idx + 4 + 4))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b; tree_rep (HNode HNil HNil) nullval root;
         mem_mgr gv; oom gv; data_at_ Tsh tuchar v_numbits; data_at_ Tsh tuchar v_symbol;
         data_at shd tuint (Vint db) pd))%assert.
  { forward. forward.
    Exists (if Int.ltu (Int.repr 0) db then Int.one else Int.zero).
    entailer!. destruct (Int.ltu (Int.repr 0) db); reflexivity. }
  { forward. Exists Int.zero. entailer!. }
  Intros v6.
  forward_if.
  { forward_call (HNode HNil HNil, nullval, root, gv).
    forward. Exists nullval HNil (idx + 4 + 4) (Vint db). simpl tree_rep. entailer!. }
  forward_loop (EX cnt : Z, EX ix : Z, EX T : htree,
    PROP (0 <= cnt <= Int.max_unsigned; idx <= ix <= Zlength bl)
    LOCAL (temp _count (Vint (Int.repr cnt)); temp _root root;
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
    SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr ix)) pi;
         data_at_ Tsh (tarray tuchar 4) v_b; tree_rep T nullval root;
         mem_mgr gv; oom gv; data_at_ Tsh tuchar v_numbits; data_at_ Tsh tuchar v_symbol;
         data_at shd tuint (Vint db) pd))%assert
  break: (EX ix : Z, EX T : htree,
    PROP (idx <= ix <= Zlength bl)
    LOCAL (temp _root root;
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
    SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr ix)) pi;
         data_at_ Tsh (tarray tuchar 4) v_b; tree_rep T nullval root;
         mem_mgr gv; oom gv; data_at_ Tsh tuchar v_numbits; data_at_ Tsh tuchar v_symbol;
         data_at shd tuint (Vint db) pd))%assert.
  { Exists (Int.unsigned r1) (idx + 4 + 4) (HNode HNil HNil). entailer!.
    rewrite Int.repr_unsigned. auto. }
  { Intros cnt ix T.
    forward. forward.
    forward_if.
    2: { forward. Exists ix T. entailer!. }
    forward.
    rewrite (dec_uchar1_ Tsh v_symbol).
    forward_call (shb, buf, bl, tl, shi, pi, ix, Tsh, v_symbol, 1).
    destruct (zle (ix + 1) (Zlength bl)) as [Hs1|Hs1]; cbv iota beta.
    2: { forward_if. 2: { exfalso. apply Int.one_not_zero. auto. }
         forward_call (T, nullval, root, gv).
         forward. Exists nullval HNil ix (Vint db). simpl tree_rep.
         rewrite <- (dec_uchar1_ Tsh v_symbol). entailer!. }
    forward_if. { exfalso. match goal with Hn : _ <> _ |- _ => apply Hn; reflexivity end. }
    Intros.
    rewrite (dec_uchar1 Tsh bl ix v_symbol) by lia.
    rewrite (dec_uchar1_ Tsh v_numbits).
    forward_call (shb, buf, bl, tl, shi, pi, ix + 1, Tsh, v_numbits, 1).
    destruct (zle (ix + 1 + 1) (Zlength bl)) as [Hs2|Hs2]; cbv iota beta.
    2: { forward_if. 2: { exfalso. apply Int.one_not_zero. auto. }
         forward_call (T, nullval, root, gv).
         forward. Exists nullval HNil (ix + 1) (Vint db). simpl tree_rep.
         rewrite <- (dec_uchar1_ Tsh v_numbits). entailer!. }
    forward_if. { exfalso. match goal with Hn : _ <> _ |- _ => apply Hn; reflexivity end. }
    Intros.
    rewrite (dec_uchar1 Tsh bl (ix + 1) v_numbits) by lia.
    unfold Vubyte.
    assert (Hrc1 := Byte.unsigned_range_2 (Znth ix bl)).
    assert (Hrc2 := Byte.unsigned_range_2 (Znth (ix + 1) bl)).
    forget (Byte.unsigned (Znth ix bl)) as rc1.
    forget (Byte.unsigned (Znth (ix + 1) bl)) as rc2.
    fwd_u.
    forward_if.
    { forward_if (EX v : int,
        PROP ()
        LOCAL (temp _t'10 (Vint v); temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
        SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd; tree_rep T nullval root))%assert.
      { destruct T as [|s|l r].
        { simpl tree_rep. Intros. subst root. contradiction. }
        { simpl tree_rep. Intros c. forward. forward.
          first [ match goal with |- context [temp _t'10 (Vint ?v)] => Exists v end
                | match goal with |- context [temp _t'10 (bool2val ?b)] =>
                    Exists (if b then Int.one else Int.zero) end ].
          simpl tree_rep. Exists c. entailer!.
          all: try (match goal with |- bool2val ?b = _ => destruct b; reflexivity | |- _ = bool2val ?b => destruct b; reflexivity end). }
        { simpl tree_rep. Intros c sym pl pr.
          assert_PROP (is_pointer_or_null pl) as Hpn by entailer!.
          destruct (eq_dec pl nullval) as [Hn0|Hn0]; [ subst pl | destruct pl; try contradiction ];
          forward; forward;
          (first [ match goal with |- context [temp _t'10 (Vint ?v)] => Exists v end
                 | match goal with |- context [temp _t'10 (bool2val ?b)] =>
                     Exists (if b then Int.one else Int.zero) end ]);
          simpl tree_rep;
          (match goal with |- context [data_at Ews t_node (Vint (Int.repr 0),
               (Vlong c, (nullval, (?a, (?b, sym))))) root] => Exists c sym a b end);
          entailer!.
          all: try (match goal with |- bool2val ?b = _ => destruct b; reflexivity | |- _ = bool2val ?b => destruct b; reflexivity end). } }
      { forward. Exists Int.zero. entailer!. }
      Intros v10.
      forward_if (EX v : int,
        PROP ()
        LOCAL (temp _t'11 (Vint v); temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
        SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd; tree_rep T nullval root))%assert.
      { destruct T as [|s|l r].
        { simpl tree_rep. Intros. subst root. contradiction. }
        { simpl tree_rep. Intros c. forward. forward.
          first [ match goal with |- context [temp _t'11 (Vint ?v)] => Exists v end
                | match goal with |- context [temp _t'11 (bool2val ?b)] =>
                    Exists (if b then Int.one else Int.zero) end ].
          simpl tree_rep. Exists c. entailer!.
          all: try (match goal with |- bool2val ?b = _ => destruct b; reflexivity | |- _ = bool2val ?b => destruct b; reflexivity end). }
        { simpl tree_rep. Intros c sym pl pr.
          assert_PROP (is_pointer_or_null pr) as Hpn by entailer!.
          destruct (eq_dec pr nullval) as [Hn0|Hn0]; [ subst pr | destruct pr; try contradiction ];
          forward; forward;
          (first [ match goal with |- context [temp _t'11 (Vint ?v)] => Exists v end
                 | match goal with |- context [temp _t'11 (bool2val ?b)] =>
                     Exists (if b then Int.one else Int.zero) end ]);
          simpl tree_rep;
          (match goal with |- context [data_at Ews t_node (Vint (Int.repr 0),
               (Vlong c, (nullval, (?a, (?b, sym))))) root] => Exists c sym a b end);
          entailer!.
          all: try (match goal with |- bool2val ?b = _ => destruct b; reflexivity | |- _ = bool2val ?b => destruct b; reflexivity end). } }
      { forward. Exists Int.zero. entailer!. }
      Intros v11.
      forward.
      forward_call (T, nullval, root, gv).
      forward_if (EX q : val, EX t : htree,
        PROP ()
        LOCAL (temp _t'12 q; lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
        SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd; tree_rep t nullval q))%assert.
      { fwd_u. forward_call (rc1, gv). Intros q. forward.
        Exists q (HLeaf rc1). entailer!. }
      { forward. Exists nullval HNil. simpl tree_rep. entailer!. }
      Intros q t.
      forward.
      Exists q t (ix + 1 + 1) (Vint db). entailer!.
      all: try (eexists; reflexivity). }
    assert (Hnb : 1 <= rc2 <= 255).
    { destruct (zeq rc2 0); [subst; exfalso;
        first [ match goal with Hn : _ <> _ |- _ => apply Hn; reflexivity end
              | match goal with Hn : _ <> _ |- _ => apply Hn; vm_compute; reflexivity end ]
        | rep_lia]. }
    fwd_u.
    forward_call rc2.
    pose proof (dec_numbytes_small rc2 Hnb) as Hnby.
    forward.
    rewrite Int64.unsigned_repr by rep_lia. rewrite !zext8_repr by lia.
    forward_call (tarray tuchar (numbytes rc2), gv).
    all: try (simpl; rewrite Z.max_r by lia; rep_lia).
    Intros bytes.
    assert_PROP (isptr bytes) as Pb by entailer!.
    forward_call (shb, buf, bl, tl, shi, pi, ix + 1 + 1, Ews, bytes, numbytes rc2).
    destruct (zle (ix + 1 + 1 + numbytes rc2) (Zlength bl)) as [Hs3|Hs3]; cbv iota beta.
    2: { forward_if. 2: { exfalso. apply Int.one_not_zero. auto. }
         forward_call (tarray tuchar (numbytes rc2), bytes, gv).
         { rewrite if_false by (apply isptr_not_null; auto). cancel. }
         forward_call (T, nullval, root, gv).
         forward. Exists nullval HNil (ix + 1 + 1) (Vint db). simpl tree_rep. entailer!. }
    forward_if. { exfalso. match goal with Hn : _ <> _ |- _ => apply Hn; reflexivity end. }
    Intros.
    assert (Hbs3 : Zlength (sublist (ix + 1 + 1) (ix + 1 + 1 + numbytes rc2) bl) = numbytes rc2)
      by list_solve.
    forget (sublist (ix + 1 + 1) (ix + 1 + 1 + numbytes rc2) bl) as bs3.
    rewrite <- Hbs3.
    assert_PROP (T <> HNil) as HT.
    { entailer!. match goal with Hn : isptr ?x, Hi : ?x = nullval <-> HNil = HNil |- _ =>
        destruct Hi as [_ Hi]; specialize (Hi eq_refl); subst; contradiction end. }
    forward.
    forward_loop (EX i : Z, EX p : val, EX cs : list frame, EX t : htree,
      PROP (0 <= i <= rc2; ctx_ok cs; top cs p = root; t <> HNil)
      LOCAL (temp _curbit (Vint (Int.repr i)); temp _p p; temp _bytes bytes; temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
      SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1 + Zlength bs3))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd;
         malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
         data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes; seg cs p; tree_rep t (parent_of cs) p))%assert
    continue: (EX i : Z, EX p : val, EX cs : list frame, EX t : htree,
      PROP (0 <= i < rc2; ctx_ok cs; top cs p = root; t <> HNil)
      LOCAL (temp _curbit (Vint (Int.repr i)); temp _p p; temp _bytes bytes; temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
      SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1 + Zlength bs3))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd;
         malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
         data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes; seg cs p; tree_rep t (parent_of cs) p))%assert
    break: (EX p : val, EX cs : list frame, EX t : htree,
      PROP (ctx_ok cs; top cs p = root)
      LOCAL (temp _p p; temp _bytes bytes; temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
      SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1 + Zlength bs3))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd;
         malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
         data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes; seg cs p; tree_rep t (parent_of cs) p))%assert.
    { Exists 0 root (@nil frame) T. simpl seg. entailer!. apply derives_refl. }
    { Intros i p cs t.
      fwd_u.
      forward_if.
      2: { forward. Exists p cs t. entailer!. }
      destruct t as [|s|l r]; [contradiction| |].
      { simpl tree_rep. Intros c.
        forward.
        forward_if. 2: { exfalso. unfold typed_false in *. simpl in *. discriminate. }
        forward_call (tarray tuchar (Zlength bs3), bytes, gv).
        { rewrite if_false by (apply isptr_not_null; auto).
          sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength bs3))). cancel. }
        assert (Hfold : malloc_token Ews t_node p *
          data_at Ews t_node (Vint (Int.repr 1), (Vlong c, (parent_of cs, (nullval,
            (nullval, Vint (Int.repr s)))))) p
          |-- tree_rep (HLeaf s) (parent_of cs) p)
          by (simpl tree_rep; Exists c; entailer!).
        sep_apply Hfold.
        sep_apply (dec_zip_up cs (HLeaf s) p ltac:(assumption)).
        match goal with Ht : top cs p = _ |- _ => rewrite Ht end.
        forward_call (plug cs (HLeaf s), nullval, root, gv).
        forward. Exists nullval HNil (ix + 1 + 1 + Zlength bs3) (Vint db). simpl tree_rep. entailer!. }
      simpl tree_rep. Intros c sym pl pr.
      forward.
      forward_if. { exfalso. unfold typed_true in *. simpl in *. discriminate. }
      assert_PROP (isptr p) as Pp by entailer!.
      forward_call (Ews, bytes, bs3, i).
      { pose proof (numbytes_bound i rc2 ltac:(lia)). repeat split; rep_lia. }
      Intros bit.
      forward_if (EX p2 : val, EX cs2 : list frame, EX t2 : htree,
        PROP (ctx_ok cs2; top cs2 p2 = root; t2 <> HNil)
        LOCAL (temp _p p2; temp _curbit (Vint (Int.repr i)); temp _bytes bytes; temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
        SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1 + Zlength bs3))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd;
         malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
         data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes; seg cs2 p2; tree_rep t2 (parent_of cs2) p2))%assert.
      { forward.
        forward_if (EX pr' : val, EX r' : htree,
          PROP (pr' <> nullval)
          LOCAL (temp _p p; temp _curbit (Vint (Int.repr i)); temp _bytes bytes; temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
          SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1 + Zlength bs3))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd;
         malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
         data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
               seg cs p; malloc_token Ews t_node p;
               data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (pl, (pr', sym))))) p;
               tree_rep l p pl; tree_rep r' p pr'))%assert.
        { assert_PROP (r = HNil) as Hk by (entailer!; tauto). subst r. simpl tree_rep. Intros.
          subst pr.
          fwd_u.
          forward_if (EX q : val, EX v1 : val, EX v2 : val, EX v3 : val, EX r' : htree,
            PROP (dec_fresh_ok r' v1 v2 v3)
            LOCAL (temp _t'17 q; temp _p p; temp _curbit (Vint (Int.repr i)); temp _bytes bytes; temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
            SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1 + Zlength bs3))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd;
         malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
         data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
               seg cs p; malloc_token Ews t_node p;
               data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (pl, (nullval, sym))))) p;
                 tree_rep l p pl; malloc_token Ews t_node q;
                 data_at Ews t_node (v1, (v2, (nullval, (nullval, (nullval, v3))))) q))%assert.
          { fwd_u. forward_call (rc1, gv). Intros q. simpl tree_rep. Intros cq. forward.
            Exists q (Vint (Int.repr 1)) (Vlong cq) (Vint (Int.repr rc1)) (HLeaf rc1).
            entailer!. apply dec_fresh_leaf. rep_lia. }
          { forward_call (Int64.repr 0, nullval, nullval, gv). Intros q. forward.
            Exists q (Vint (Int.repr 0)) (Vlong (Int64.repr 0)) Vundef (HNode HNil HNil).
            entailer!. apply dec_fresh_node. }
          Intros q v1 v2 v3 r'.
          forward. forward. forward.
          assert_PROP (isptr q) as Pq by entailer!.
          sep_apply (dec_fresh_fold r' v1 v2 v3 p q ltac:(assumption) ltac:(auto)).
          Exists q r'. entailer!. all: try (apply isptr_not_null; auto). }
        { forward. Exists pr r. entailer!. }
        Intros pr' r'.
        forward.
        sep_apply (dec_descend_one cs p c sym l r' pl pr' ltac:(assumption)).
        destruct (dec_facts true cs p c sym l r' pl pr' pr' ltac:(assumption)) as (Hok3 & Hpar3 & Htop3).
        Exists pr' (dec_frame_of true p (parent_of cs) c sym l r' pl pr' :: cs) r'.
        rewrite Hpar3. entailer!.
        match goal with Hn : ?x <> nullval, Hi : ?x = nullval <-> HNil = HNil |- _ =>
          apply Hn, Hi; reflexivity end. }
      { forward.
        forward_if (EX pr' : val, EX r' : htree,
          PROP (pr' <> nullval)
          LOCAL (temp _p p; temp _curbit (Vint (Int.repr i)); temp _bytes bytes; temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
          SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1 + Zlength bs3))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd;
         malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
         data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
               seg cs p; malloc_token Ews t_node p;
               data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (pr', (pr, sym))))) p;
               tree_rep r' p pr'; tree_rep r p pr))%assert.
        { assert_PROP (l = HNil) as Hk by (entailer!; tauto). subst l. simpl tree_rep. Intros.
          subst pl.
          fwd_u.
          forward_if (EX q : val, EX v1 : val, EX v2 : val, EX v3 : val, EX r' : htree,
            PROP (dec_fresh_ok r' v1 v2 v3)
            LOCAL (temp _t'20 q; temp _p p; temp _curbit (Vint (Int.repr i)); temp _bytes bytes; temp _root root; temp _count (Vint (Int.sub (Int.repr cnt) (Int.repr 1)));
           lvar _numbits tuchar v_numbits; lvar _symbol tuchar v_symbol;
           lvar _b (tarray tuchar 4) v_b; gvars gv; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pindex pi; temp _pDataBytes pd)
            SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at shi tuint (Vint (Int.repr (ix + 1 + 1 + Zlength bs3))) pi;
         data_at_ Tsh (tarray tuchar 4) v_b;
         data_at Tsh tuchar (Vint (Int.repr rc1)) v_symbol; data_at Tsh tuchar (Vint (Int.repr rc2)) v_numbits;
         mem_mgr gv; oom gv; data_at shd tuint (Vint db) pd;
         malloc_token Ews (tarray tuchar (Zlength bs3)) bytes;
         data_at Ews (tarray tuchar (Zlength bs3)) (map Vubyte bs3) bytes;
               seg cs p; malloc_token Ews t_node p;
               data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (parent_of cs, (nullval, (pr, sym))))) p;
                 tree_rep r p pr; malloc_token Ews t_node q;
                 data_at Ews t_node (v1, (v2, (nullval, (nullval, (nullval, v3))))) q))%assert.
          { fwd_u. forward_call (rc1, gv). Intros q. simpl tree_rep. Intros cq. forward.
            Exists q (Vint (Int.repr 1)) (Vlong cq) (Vint (Int.repr rc1)) (HLeaf rc1).
            entailer!. apply dec_fresh_leaf. rep_lia. }
          { forward_call (Int64.repr 0, nullval, nullval, gv). Intros q. forward.
            Exists q (Vint (Int.repr 0)) (Vlong (Int64.repr 0)) Vundef (HNode HNil HNil).
            entailer!. apply dec_fresh_node. }
          Intros q v1 v2 v3 r'.
          forward. forward. forward.
          assert_PROP (isptr q) as Pq by entailer!.
          sep_apply (dec_fresh_fold r' v1 v2 v3 p q ltac:(assumption) ltac:(auto)).
          Exists q r'. entailer!. all: try (apply isptr_not_null; auto). }
        { forward. Exists pl l. entailer!. }
        Intros pr' r'.
        forward.
        sep_apply (dec_descend_zero cs p c sym r' r pr' pr ltac:(assumption)).
        destruct (dec_facts false cs p c sym r' r pr' pr pr' ltac:(assumption)) as (Hok3 & Hpar3 & Htop3).
        Exists pr' (dec_frame_of false p (parent_of cs) c sym r' r pr' pr :: cs) r'.
        rewrite Hpar3. entailer!.
        match goal with Hn : ?x <> nullval, Hi : ?x = nullval <-> HNil = HNil |- _ =>
          apply Hn, Hi; reflexivity end. }
      Intros p2 cs2 t2. Exists i p2 cs2 t2. entailer!. }
    { Intros i p cs t. forward. Exists (i + 1) p cs t. entailer!. }
    Intros p cs t.
    forward_call (tarray tuchar (Zlength bs3), bytes, gv).
    { rewrite if_false by (apply isptr_not_null; auto).
      sep_apply (data_at_data_at_ Ews (tarray tuchar (Zlength bs3))). cancel. }
    sep_apply (dec_zip_up cs t p ltac:(assumption)).
    match goal with Ht : top cs p = _ |- _ => rewrite Ht end.
    Exists (cnt - 1) (ix + 1 + 1 + Zlength bs3) (plug cs t). entailer!.
    }
  Intros ix T.
  forward.
  Exists root T ix (Vint db). entailer!.
  eexists; reflexivity.
Qed.

Lemma dec_undef : forall sh n p,
  data_at_ sh (tarray tuchar n) p =
  data_at sh (tarray tuchar n) (map Vubyte [] ++ Zrepeat Vundef (n - Zlength (@nil byte))) p.
Proof.
  intros. simpl. rewrite Z.sub_0_r. unfold data_at_, data_at, field_at_. reflexivity.
Qed.

Lemma dec_upd_ob : forall (ob : list byte) D s, 0 <= s <= Byte.max_unsigned -> Zlength ob < D ->
  upd_Znth (Zlength ob) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) (Vint (Int.repr s)) =
  map Vubyte (ob ++ [Byte.repr s]) ++ Zrepeat Vundef (D - Zlength (ob ++ [Byte.repr s])).
Proof.
  intros.
  replace (Vint (Int.repr s)) with (Vubyte (Byte.repr s))
    by (unfold Vubyte; rewrite Byte.unsigned_repr by rep_lia; auto).
  rewrite map_app. simpl map. list_solve.
Qed.

Lemma dec_ltu_pos : forall x, 0 <= x <= Int.max_unsigned ->
  Int.ltu (Int.repr 0) (Int.repr x) = true -> 0 < x.
Proof.
  intros. unfold Int.ltu in H0. destruct (zlt _ _); [|discriminate].
  rewrite !Int.unsigned_repr in l by rep_lia. lia.
Qed.

Lemma body_huffman_decode_memory :
  semax_body Vprog Gprog f_huffman_decode_memory huffman_decode_memory_spec.
Proof.
  start_function.
  assert_PROP (isptr pbo /\ isptr pbol) as Hpp by entailer!.
  destruct Hpp as [Hpbo Hpbol].
  forward. forward.
  forward_if (temp _t'1 (Vint Int.zero)).
  { assert_PROP False by entailer!. contradiction. }
  { forward. entailer!. destruct pbol; try contradiction; reflexivity. }
  forward_if. { exfalso. apply H1. reflexivity. }
  forward_call (shb, buf, bl, tl, Tsh, v_i, 0, Tsh, v_data_count, gv).
  Intros vret. destruct vret as [[[root T] ix0] dv]. simpl fst in *; simpl snd in *.
  forward_if.
  { subst root. assert_PROP (T = HNil) as HT by (entailer!; tauto). subst T.
    simpl tree_rep. Intros.
    forward. Exists false nullval 0 (@nil byte). entailer!. rewrite Zlength_nil. lia. }
  assert_PROP (is_pointer_or_null root) as Proot by entailer!.
  match goal with Hn : root <> nullval, Hd : root <> nullval -> exists d, _ |- _ =>
    destruct (Hd Hn) as [dcnt ->];
    assert (Pr : isptr root) by (destruct root; try contradiction; auto;
      simpl in Proot; subst; contradiction) end.
  assert (HD : 0 <= Int.unsigned dcnt <= Int.max_unsigned) by apply Int.unsigned_range_2.
  rewrite <- (Int.repr_unsigned dcnt).
  forget (Int.unsigned dcnt) as D.
  forward.
  forward_call (tarray tuchar D, gv).
  all: try (simpl; rewrite Z.max_r by lia; rep_lia).
  Intros bo.
  assert_PROP (isptr bo) as Pbo by entailer!.
  forward.
  rewrite dec_undef.
  destruct T as [|s|l0 r0].
  { simpl tree_rep. Intros. subst root. contradiction. }
  { (* the root is a leaf *)
    simpl tree_rep. Intros c0.
    forward.
    forward_if (EX ob : list byte,
      PROP (Zlength ob = D)
      LOCAL (temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
      SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix0)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; malloc_token Ews t_node root;
           data_at Ews t_node (Vint (Int.repr 1), (Vlong c0, (nullval, (nullval,
             (nullval, Vint (Int.repr s)))))) root))%assert.
    { forward_loop (EX ob : list byte,
        PROP (Zlength ob <= D)
        LOCAL (temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
        SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix0)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; malloc_token Ews t_node root;
           data_at Ews t_node (Vint (Int.repr 1), (Vlong c0, (nullval, (nullval,
             (nullval, Vint (Int.repr s)))))) root))%assert
      break: (EX ob : list byte,
        PROP (Zlength ob = D)
        LOCAL (temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
        SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix0)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; malloc_token Ews t_node root;
           data_at Ews t_node (Vint (Int.repr 1), (Vlong c0, (nullval, (nullval,
             (nullval, Vint (Int.repr s)))))) root))%assert.
      { Exists (@nil byte). rewrite !Zlength_nil, !Z.sub_0_r. entailer!. }
      { Intros ob. forward.
        forward_if.
        2: { forward. Exists ob. entailer!. }
        forward. forward.
        fwd_u.
        forward. { apply prop_right. pose proof (Zlength_nonneg ob). lia. }
        forward. forward.
        rewrite zext8_repr by rep_lia. rewrite dec_upd_ob by (auto; lia).
        Exists (ob ++ [Byte.repr s]). entailer!.
        { autorewrite with sublist. split; [lia | reflexivity]. }
        autorewrite with sublist.
        replace (D - (Zlength ob + Z.succ 0)) with (D - Zlength ob - 1) by lia.
        apply derives_refl. }
      }
    { exfalso. unfold typed_false in *. simpl in *. discriminate. }
    Intros ob.
    forward.
    assert (Hz0 : D - Zlength ob = 0) by lia.
    forward_loop (PROP ()
        LOCAL (temp _p root; temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
        SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix0)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; malloc_token Ews t_node root;
           data_at Ews t_node (Vint (Int.repr 1), (Vlong c0, (nullval, (nullval,
             (nullval, Vint (Int.repr s)))))) root))%assert
      continue: (PROP (False) LOCAL () SEP ())%assert
      break: (PROP ()
        LOCAL (temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
        SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix0)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; malloc_token Ews t_node root;
           data_at Ews t_node (Vint (Int.repr 1), (Vlong c0, (nullval, (nullval,
             (nullval, Vint (Int.repr s)))))) root))%assert.
    { entailer!. }
    { forward. rewrite Hz0.
      forward_if (temp _t'5 (Vint Int.zero)).
      { forward. forward. entailer!. }
      { forward. entailer!. }
      forward_if.
      { exfalso. match goal with Hn : Int.repr 0 <> _ |- _ => apply Hn; reflexivity end. }
      forward. rewrite Hz0. entailer!. }
    forward_call (HLeaf s, nullval, root, gv).
    { simpl tree_rep. Exists c0. entailer!. }
    forward. forward. forward.
    Exists true bo (Zlength ob) ob. entailer!. }
  (* the root is a node *)
  simpl tree_rep. Intros c0 sym0 pl0 pr0.
  forward.
  forward_if (PROP ()
    LOCAL (temp _bufcur (Vint (Int.repr 0)); temp _buf bo; temp _root root; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
           temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
           gvars gv)
    SEP (mem_mgr gv; oom gv;
         data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
         data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
         data_at Tsh tuint (Vint (Int.repr ix0)) v_i;
         data_at Tsh tuint (Vint (Int.repr D)) v_data_count;
         malloc_token Ews (tarray tuchar D) bo;
         data_at Ews (tarray tuchar D) (map Vubyte [] ++ Zrepeat Vundef (D - Zlength (@nil byte))) bo;
         malloc_token Ews t_node root;
         data_at Ews t_node (Vint (Int.repr 0), (Vlong c0, (nullval, (pl0, (pr0, sym0))))) root;
         tree_rep l0 root pl0; tree_rep r0 root pr0)).
  { exfalso. unfold typed_true in *. simpl in *. discriminate. }
  { forward. entailer!. }
  forward.
  forward_loop (EX ix : Z, EX ob : list byte, EX p : val, EX cs : list frame, EX l : htree, EX r : htree,
      PROP (isptr root; 0 <= ix <= Zlength bl; Zlength ob <= D; ctx_ok cs;
            plug cs (HNode l r) = HNode l0 r0; top cs p = root)
      LOCAL (temp _p p; temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
      SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert
  continue: (EX ix : Z, EX ob : list byte, EX p : val, EX cs : list frame, EX l : htree, EX r : htree,
      PROP (isptr root; 0 <= ix < Zlength bl; Zlength ob <= D; ctx_ok cs;
            plug cs (HNode l r) = HNode l0 r0; top cs p = root)
      LOCAL (temp _p p; temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
      SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert
  break: (EX ix : Z, EX ob : list byte, EX p : val, EX cs : list frame, EX l : htree, EX r : htree,
      PROP (isptr root; 0 <= ix <= Zlength bl; Zlength ob <= D; ctx_ok cs;
            plug cs (HNode l r) = HNode l0 r0; top cs p = root)
      LOCAL (temp _p p; temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
      SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert.
  { Exists ix0 (@nil byte) root (@nil frame) l0 r0. simpl seg. simpl tree_rep.
    rewrite !Zlength_nil, !Z.sub_0_r.
    Exists c0 sym0 pl0 pr0. entailer!. }
  { Intros ix ob p cs l r.
    forward.
    forward_if (EX v5 : int,
      PROP (v5 <> Int.zero -> ix < Zlength bl /\ Zlength ob < D)
      LOCAL (temp _t'5 (Vint v5); temp _p p; temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
      SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert.
    { forward. forward.
      Exists (if zlt 0 (D - Zlength ob) then Int.one else Int.zero).
      entailer!. split.
      { intros Hv. destruct (zlt 0 (D - Zlength ob)); [split; lia | contradiction]. }
      { destruct (zlt 0 (D - Zlength ob)); reflexivity. } }
    { forward. Exists Int.zero. entailer!. }
    Intros v5.
    forward_if.
    2: { forward. Exists ix ob p cs l r. entailer!. }
    match goal with Hv : v5 <> Int.zero -> _, Hn : v5 <> Int.zero |- _ =>
      destruct (Hv Hn) as [Hix Hob] end.
    assert (Hz : Znth ix (map Vubyte bl ++ tl) = Vubyte (Znth ix bl)) by list_solve.
    forward.
    forward.
    { apply prop_right. pose proof (Zlength_nonneg tl). lia. }
    { entailer!. rewrite Znth_app1 by list_solve. rewrite Znth_map by list_solve.
      apply tc_val_Vubyte. }
    rewrite Znth_app1 by list_solve. rewrite Znth_map by list_solve. unfold Vubyte.
    assert (Hbv := Byte.unsigned_range_2 (Znth ix bl)).
    forget (Byte.unsigned (Znth ix bl)) as bv.
    forward.
    forward.
    rewrite ?zext8_repr by rep_lia.
    forward_loop (EX ob : list byte, EX p : val, EX cs : list frame, EX l : htree, EX r : htree, EX m : Z,
      PROP (isptr root; Zlength ob <= D; ctx_ok cs;
            plug cs (HNode l r) = HNode l0 r0; top cs p = root; 0 <= m <= 255)
      LOCAL (temp _mask (Vint (Int.repr m)); temp _byte (Vint (Int.repr bv)); temp _p p;
             temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
      SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert
    break: (EX ix : Z, EX ob : list byte, EX p : val, EX cs : list frame, EX l : htree, EX r : htree,
      PROP (isptr root; 0 <= ix < Zlength bl; Zlength ob <= D; ctx_ok cs;
            plug cs (HNode l r) = HNode l0 r0; top cs p = root)
      LOCAL (temp _p p; temp _bufcur (Vint (Int.repr (Zlength ob))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
      SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) bo; seg cs p; tree_rep (HNode l r) (parent_of cs) p))%assert.
    { Exists ob p cs l r 1. entailer!. }
    { Intros ob2 p2 cs2 l2 r2 m.
      forward.
      forward_if (EX v6 : int,
        PROP (v6 <> Int.zero -> Zlength ob2 < D)
        LOCAL (temp _t'6 (Vint v6);  temp _mask (Vint (Int.repr m)); temp _byte (Vint (Int.repr bv)); temp _p p2; temp _bufcur (Vint (Int.repr (Zlength ob2))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
        SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob2))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob2 ++ Zrepeat Vundef (D - Zlength ob2)) bo; seg cs2 p2; tree_rep (HNode l2 r2) (parent_of cs2) p2))%assert.
      { forward. match goal with |- context [temp _t'6 (Vint ?v)] => Exists v end.
        entailer!. }
      { forward. Exists Int.zero. entailer!. }
      Intros v6.
      forward_if.
      2: { forward. Exists ix ob2 p2 cs2 l2 r2. entailer!. }
      match goal with Hv : v6 <> Int.zero -> _, Hn : v6 <> Int.zero |- _ =>
        specialize (Hv Hn) as Hob2 end.
      simpl tree_rep. Intros c2 sym2 pl2 pr2.
      forward_if (EX b : bool,
        PROP ()
        LOCAL (temp _t'7 (if b then pr2 else pl2);  temp _mask (Vint (Int.repr m)); temp _byte (Vint (Int.repr bv)); temp _p p2; temp _bufcur (Vint (Int.repr (Zlength ob2))); temp _buf bo; temp _root root; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); temp _pbufout pbo;
             temp _pbufoutlen pbol; lvar _i tuint v_i; lvar _data_count tuint v_data_count;
             gvars gv)
        SEP (mem_mgr gv; oom gv;
           data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
           data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol;
           data_at Tsh tuint (Vint (Int.repr ix)) v_i;
           data_at Tsh tuint (Vint (Int.repr (D - Zlength ob2))) v_data_count;
           malloc_token Ews (tarray tuchar D) bo;
           data_at Ews (tarray tuchar D) (map Vubyte ob2 ++ Zrepeat Vundef (D - Zlength ob2)) bo; seg cs2 p2; malloc_token Ews t_node p2;
             data_at Ews t_node (Vint (Int.repr 0), (Vlong c2, (parent_of cs2, (pl2, (pr2, sym2))))) p2;
             tree_rep l2 p2 pl2; tree_rep r2 p2 pr2))%assert.
      { forward. forward. Exists true. entailer!. }
      { forward. forward. Exists false. entailer!. }
      Intros b.
      forward.
      sep_apply (dec_descend b cs2 p2 c2 sym2 l2 r2 pl2 pr2 ltac:(assumption)). Intros.
      destruct (dec_descend_facts b cs2 p2 c2 sym2 l2 r2 pl2 pr2 ltac:(assumption))
        as (Hok3 & Hpar3 & Htop3 & Hplug3).
      revert Hok3 Hpar3 Htop3 Hplug3.
      generalize (dec_frame_of b p2 (parent_of cs2) c2 sym2 l2 r2 pl2 pr2 :: cs2) as cs3.
      generalize (if b then r2 else l2) as t3.
      generalize (if b then pr2 else pl2) as p3.
      intros p3 t3 cs3 Hok3 Hpar3 Htop3 Hplug3.
      rewrite <- Hpar3.
      match goal with Hp: plug cs2 _ = _ , Ht : top cs2 p2 = _ |- _ =>
        rewrite Hp in Hplug3; rewrite Ht in Htop3 end.
      forward_if.
      { forward_call (tarray tuchar D, bo, gv).
        { rewrite if_false by (apply isptr_not_null; auto).
          sep_apply (data_at_data_at_ Ews (tarray tuchar D)). cancel. }
        sep_apply (dec_zip_up cs3 t3 p3 Hok3).
        rewrite Hplug3, Htop3.
        forward_call (HNode l0 r0, nullval, root, gv).
        forward. Exists false nullval 0 (@nil byte). entailer!. rewrite Zlength_nil. lia. }
      forward.
      set (m' := Int.unsigned (Int.zero_ext 8 (Int.shl (Int.repr m) (Int.repr 1)))).
      assert (Hm' : 0 <= m' <= 255) by apply zext8_unsigned.
      destruct t3 as [|s3|l3 r3].
      { simpl tree_rep. Intros. contradiction. }
      { simpl tree_rep. Intros c3.
        forward.
        forward_if. 2: { exfalso. unfold typed_false in *. simpl in *. discriminate. }
        forward. forward.
        fwd_u.
        forward. { apply prop_right. pose proof (Zlength_nonneg ob2). lia. }
        forward. forward. forward.
        rewrite zext8_repr by rep_lia. rewrite dec_upd_ob by (auto; lia).
        assert (Hfold : malloc_token Ews t_node p3 *
          data_at Ews t_node (Vint (Int.repr 1), (Vlong c3, (parent_of cs3, (nullval,
            (nullval, Vint (Int.repr s3)))))) p3
          |-- tree_rep (HLeaf s3) (parent_of cs3) p3)
          by (simpl tree_rep; Exists c3; entailer!).
        sep_apply Hfold.
        sep_apply (dec_zip_up cs3 (HLeaf s3) p3 Hok3).
        rewrite Hplug3, Htop3.
        Exists (ob2 ++ [Byte.repr s3]) root (@nil frame) l0 r0 m'.
        simpl seg. entailer!.
        { autorewrite with sublist. unfold m'. rewrite Int.repr_unsigned.
          repeat split; auto; lia. }
        autorewrite with sublist.
        replace (D - (Zlength ob2 + Z.succ 0)) with (D - Zlength ob2 - 1) by lia.
        simpl parent_of. cancel. }
      { simpl tree_rep. Intros c3 sym3 pl3 pr3.
        forward.
        forward_if. { exfalso. unfold typed_true in *. simpl in *. discriminate. }
        forward.
        Exists ob2 p3 cs3 l3 r3 m'. simpl tree_rep. Exists c3 sym3 pl3 pr3. entailer!.
        unfold m'. rewrite Int.repr_unsigned. auto. } }
    }
  { Intros ix ob p cs l r.
    forward. forward.
    Exists (ix + 1) ob p cs l r. entailer!. }
  Intros ix ob p cs l r.
  sep_apply (dec_zip_up cs (HNode l r) p ltac:(assumption)).
  match goal with Hp: plug cs _ = _ , Ht : top cs p = _ |- _ => rewrite Hp, Ht end.
  forward_call (HNode l0 r0, nullval, root, gv).
  forward. forward. forward.
  Exists true bo D ob. entailer!.
Qed.
