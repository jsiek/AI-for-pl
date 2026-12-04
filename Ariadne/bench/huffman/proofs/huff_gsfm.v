Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Lemma body_get_symbol_frequencies_from_memory : semax_body Vprog Gprog
  f_get_symbol_frequencies_from_memory get_symbol_frequencies_from_memory_spec.
Proof.
  start_function.
  forward.
  forward_call (sh, p).
  forward_for_simple_bound (Zlength bl) (EX i : Z, EX l : list val,
    PROP (Zlength l = 256;
          Forall (fun b => Znth (Byte.unsigned b) l <> nullval) (sublist 0 i bl))
    LOCAL (temp _total_count (Vint (Int.repr i)); temp _pSF p; temp _bufin buf;
           temp _bufinlen (Vint (Int.repr (Zlength bl))); gvars gv)
    SEP (mem_mgr gv; oom gv; data_at sh t_sf l p; sf_rep l;
         data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf)).
  - Exists (Zrepeat nullval 256). rewrite sf_rep_nulls. entailer!.
  - fwd.
    forward.
    set (r := Byte.unsigned (Znth i bl)).
    assert (Hr : 0 <= r <= 255) by (subst r; rep_lia).
    rewrite ?Znth_map by lia. unfold Vubyte. fold r.
    replace (force_val (sem_cast tuchar tuchar (Vint (Int.repr r)))) with (Vint (Int.repr r))
      by (simpl; rewrite ?zext8_repr by lia; auto).
    rewrite (sf_split l r) by lia. Intros.
    assert_PROP (is_pointer_or_null (Znth r l)) by entailer!.
    unfold t_sf.
    forward.
    unfold leaf_or_null at 1.
    forward_if (EX q : val,
      PROP (q <> nullval)
      LOCAL (temp _uc (Vint (Int.repr r)); temp _i (Vint (Int.repr i));
             temp _total_count (Vint (Int.repr i)); temp _pSF p; temp _bufin buf;
             temp _bufinlen (Vint (Int.repr (Zlength bl))); gvars gv)
      SEP (mem_mgr gv; oom gv;
           data_at sh (tarray (tptr t_node) 256) (upd_Znth r l q) p;
           tree_rep (HLeaf r) nullval q;
           sf_from 0 (sublist 0 r l); sf_from (r + 1) (sublist (r + 1) (Zlength l) l);
           data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf)).
    + if_tac; ptr_test_tac.
    + rewrite if_true by nullv.
      forward_call (r, gv).
      Intros q.
      forward.
      Exists q. entailer!.
      all: try nullv.
      all: try (match goal with HH : nullval = nullval <-> _ |- _ =>
                  destruct HH as [Ha _]; discriminate (Ha eq_refl) end).
    + rewrite if_false by nullv.
      forward.
      Exists (Znth r l). rewrite upd_Znth_triv by first [lia | reflexivity]. entailer!.
      all: try nullv. Show.
    + Intros q.
      simpl tree_rep. Intros c.
      assert_PROP (isptr q) by entailer!.
      forward.
      all: try solve [entailer!; rewrite upd_Znth_same by lia; apply isptr_is_pointer_or_null; auto].
      forward.
      all: try solve [entailer!; rewrite upd_Znth_same by lia; apply isptr_is_pointer_or_null; auto].
      rewrite upd_Znth_same by lia.
      forward. forward. forward.
      Exists (upd_Znth r l q).
      rewrite (sf_upd l r q) by lia.
      unfold leaf_or_null. rewrite if_false by (apply isptr_not_null; auto).
      simpl tree_rep. Exists (Int64.add c (Int64.repr 1)).
      entailer!.
      rewrite (sublist_split 0 i (i+1)) by lia. rewrite sublist_len_1 by lia.
      apply Forall_app. split.
      * eapply Forall_impl; [ | eassumption]. intros a Ha.
        simpl in Ha |- *.
        destruct (Z.eq_dec (Byte.unsigned a) r).
        { rewrite e. rewrite upd_Znth_same by lia. auto. }
        rewrite upd_Znth_diff by (pose proof (Byte.unsigned_range_2 a); rep_lia). auto.
      * constructor; auto. fold r. rewrite upd_Znth_same by lia. auto.
  - Intros l. forward. Exists l. entailer!.
    rewrite sublist_same in H1 by lia. auto.
Qed.
