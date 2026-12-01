Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Lemma body_get_symbol_frequencies : semax_body Vprog Gprog f_get_symbol_frequencies get_symbol_frequencies_spec.
Proof.
  start_function.
  forward.
  forward_call (sh, p).
  forward_loop (EX l : list val, EX tc : int,
    PROP (Zlength l = 256)
    LOCAL (temp _total_count (Vint tc); temp _pSF p; temp _in f; gvars gv)
    SEP (mem_mgr gv; oom gv; data_at sh t_sf l p; sf_rep l; fh own f))
  break: (EX l : list val, EX tc : int,
    PROP (Zlength l = 256)
    LOCAL (temp _total_count (Vint tc))
    SEP (mem_mgr gv; oom gv; data_at sh t_sf l p; sf_rep l; fh own f)).
  - Exists (Zrepeat nullval 256) Int.zero. rewrite sf_rep_nulls. entailer!.
  - Intros l tc.
    sep_apply (fh_pre gv own f H).
    forward_call (f, own, gv).
    Intros r.
    change (if own then FILE_handle f else emp) with (fh own f).
    forward.
    forward_if.
    assert (Hr : 0 <= r <= 255).
    { destruct H1; auto. subst. exfalso. apply H2. reflexivity. }
    forward.
    rewrite zext8_repr by lia.
    rewrite (sf_split l r) by lia. Intros.
    assert_PROP (is_pointer_or_null (Znth r l)) by entailer!.
    unfold t_sf.
    forward.
    unfold leaf_or_null at 1.
    forward_if (EX q : val,
      PROP ()
      LOCAL (temp _uc (Vint (Int.repr r)); temp _c (Vint (Int.repr r));
             temp _total_count (Vint tc); temp _pSF p; temp _in f; gvars gv)
      SEP (fh own f; mem_mgr gv; oom gv;
           data_at sh (tarray (tptr t_node) 256) (upd_Znth r l q) p;
           tree_rep (HLeaf r) nullval q;
           sf_from 0 (sublist 0 r l); sf_from (r + 1) (sublist (r + 1) (Zlength l) l))).
    + if_tac; ptr_test_tac.
    + rewrite if_true by nullv.
      forward_call (r, gv).
      Intros q.
      forward.
      Exists q. entailer!.
    + rewrite if_false by nullv.
      forward.
      Exists (Znth r l). rewrite upd_Znth_triv by first [lia | reflexivity]. entailer!.
    + Intros q.
      simpl tree_rep. Intros c.
      assert_PROP (isptr q) by entailer!.
      forward.
      all: try solve [entailer!; rewrite upd_Znth_same by lia; apply isptr_is_pointer_or_null; auto].
      forward.
      all: try solve [entailer!; rewrite upd_Znth_same by lia; apply isptr_is_pointer_or_null; auto].
      rewrite upd_Znth_same by lia.
      forward. forward. forward.
      Exists (upd_Znth r l q) (Int.add tc (Int.repr 1)).
      rewrite (sf_upd l r q) by lia.
      unfold leaf_or_null. rewrite if_false by (apply isptr_not_null; auto).
      simpl tree_rep. Exists (Int64.add c (Int64.repr 1)).
      entailer!.
    + forward. Exists l tc. entailer!.
  - Intros l tc. forward. Exists l tc. entailer!.
Qed.

Lemma body_huffman_encode_file : semax_body Vprog Gprog f_huffman_encode_file huffman_encode_file_spec.
Proof.
  start_function.
  forward.
  change (data_at_ Tsh (tarray (tptr (Tstruct _huffman_node_tag noattr)) 256) v_sf)
    with (data_at_ Tsh t_sf v_sf).
  forward_call (Tsh, v_sf, own_i, fi, gv).
  Intros vret. destruct vret as [l tc]. simpl fst in *. simpl snd in *.
  forward_call (Tsh, v_sf, l, gv).
  Intros vret. destruct vret as [[[pSE codes] l'] t]. simpl fst in *. simpl snd in *.
  unfold t_sf.
  forward.
  sep_apply (fh_pre gv own_i fi H).
  forward_call (0, 0, fi, own_i, gv).
  Intros r3.
  change (if own_i then FILE_handle fi else emp) with (fh own_i fi).
  forward.
  forward_if (EX rc : int,
    PROP ()
    LOCAL (temp _rc (Vint rc); temp _se pSE; temp _root (Znth 0 l'); temp _in fi;
           temp _out fo; gvars gv; lvar _sf (tarray (tptr (Tstruct _huffman_node_tag noattr)) 256) v_sf)
    SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
         data_at Tsh (tarray (tptr t_node) 256) l' v_sf;
         tree_rep t nullval (Znth 0 l'); enc_rep pSE codes)).
  - forward_call (own_o, fo, pSE, codes, tc, gv).
    Intros r4. forward. Exists r4. entailer!.
  - forward. Exists (Int.repr (Z.b2z (negb (Int.eq r3 (Int.repr 0))))). entailer!.
  - Intros rc.
    forward_if (EX rc : int,
      PROP ()
      LOCAL (temp _rc (Vint rc); temp _se pSE; temp _root (Znth 0 l'); temp _in fi;
             temp _out fo; gvars gv; lvar _sf (tarray (tptr (Tstruct _huffman_node_tag noattr)) 256) v_sf)
      SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo;
           data_at Tsh (tarray (tptr t_node) 256) l' v_sf;
           tree_rep t nullval (Znth 0 l'); enc_rep pSE codes)).
    + forward_call (own_i, fi, own_o, fo, pSE, codes, gv).
      Intros r5. forward. Exists r5. entailer!.
    + forward. Exists rc. entailer!.
    + Intros rc2.
      forward_call (t, nullval, Znth 0 l', gv).
      forward_call (pSE, codes, gv).
      forward. Exists rc2. entailer!.
Qed.
