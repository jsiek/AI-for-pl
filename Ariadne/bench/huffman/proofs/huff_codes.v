(* Bodies of reverse_bits, new_code, build_symbol_encoder and
   calculate_huffman_codes. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

(* VST's simplify_remove_localdef_temp evaluates ident equality with simpl,
   which takes exponential time on identifiers with a long common prefix
   (numbits / numbytes).  Decide it with vm_compute instead. *)
Lemma rlt_ident_eq_false : forall a b (T : Type) (x y : T),
  Pos.eqb a b = false -> (if rlt_ident_eq a b then x else y) = y.
Proof.
  intros. destruct (rlt_ident_eq a b); auto. subst. rewrite Pos.eqb_refl in H. discriminate.
Qed.

Lemma rlt_ident_eq_true : forall a b (T : Type) (x y : T),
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
  repeat first [ rewrite rlt_ident_eq_false by (vm_compute; reflexivity)
               | rewrite rlt_ident_eq_true by (vm_compute; reflexivity) ].

(* ---------- reverse_bits ---------- *)

Lemma div8_step0 : forall i, 0 < i -> i mod 8 = 0 -> (i - 1) / 8 + 1 = i / 8.
Proof.
  intros. pose proof (Z.div_mod i 8 ltac:(lia)).
  assert ((i - 1) / 8 = i / 8 - 1) by (symmetry; apply Z.div_unique with 7; lia). lia.
Qed.

Lemma div8_step1 : forall i, 0 < i -> i mod 8 <> 0 -> (i - 1) / 8 = i / 8.
Proof.
  intros. pose proof (Z.div_mod i 8 ltac:(lia)). pose proof (Z.mod_pos_bound i 8 ltac:(lia)).
  symmetry. apply Z.div_unique with (i mod 8 - 1); lia.
Qed.

Lemma body_reverse_bits : semax_body Vprog Gprog f_reverse_bits reverse_bits_spec.
Proof.
  start_function.
  assert (Hnb := numbytes_range nb ltac:(lia)).
  assert (Hpos : 0 < numbytes nb) by (pose proof (numbytes_bound 0 nb ltac:(lia)); auto).
  unfold MAXBITS in *.
  forward_call nb.
  forward_call (tarray tuchar (numbytes nb), gv).
  { simpl. rewrite Z.max_r by lia. rep_lia. }
  Intros tmp.
  forward.
  forward_call (Ews, tmp, 0, numbytes nb).
  forward_for_simple_bound nb (EX i : Z, EX tl : list byte,
    PROP (Zlength tl = numbytes nb)
    LOCAL (temp _curbyte (Vlong (Int64.repr (if zeq i 0 then 0 else (i-1)/8)));
           temp _tmp tmp; temp _numbytes (Vlong (Int64.repr (numbytes nb)));
           temp _bits p; temp _numbits (Vlong (Int64.repr nb)); gvars gv)
    SEP (mem_mgr gv; oom gv; malloc_token Ews (tarray tuchar (numbytes nb)) tmp;
         data_at Ews (tarray tuchar (numbytes nb)) (map Vubyte tl) tmp;
         data_at Ews (tarray tuchar (numbytes nb)) (map Vubyte bl) p)).
  - Exists (Zrepeat (Byte.repr 0) (numbytes nb)). entailer!.
    { list_solve. }
    unfold Zrepeat. rewrite map_repeat. apply derives_refl.
  - Intros.
    forward.
    pose proof (Z.mod_pos_bound i 8 ltac:(lia)).
    change (Int.signed (Int.repr 8)) with 8.
    rewrite modu8 by rep_lia. rewrite Int64.unsigned_repr by rep_lia.
    forward_if (temp _t'3 (Vint (if zlt 0 i then if zeq (i mod 8) 0 then Int.one else Int.zero else Int.zero))).
    + forward. entailer!.
      match goal with HH : Int64.unsigned _ < Int64.unsigned _ |- _ =>
        rewrite !Int64.unsigned_repr in HH by rep_lia end.
      rewrite modu8 by rep_lia.
      destruct (zlt 0 i); [|lia].
      unfold bool2val; simpl. unfold Int64.eq. rewrite !Int64.unsigned_repr by rep_lia.
      destruct (zeq (i mod 8) 0); reflexivity.
    + forward. entailer!.
      match goal with HH : Int64.unsigned _ >= Int64.unsigned _ |- _ =>
        rewrite !Int64.unsigned_repr in HH by rep_lia end.
      destruct (zlt 0 i); [lia|]. reflexivity.
    + forward_if (temp _curbyte (Vlong (Int64.repr (i / 8)))).
      * destruct (zlt 0 i); [|dead_branch]. destruct (zeq (i mod 8) 0); [|dead_branch].
        destruct (zeq i 0); [lia|].
        assert (Hq : 0 <= (i-1)/8 <= 32)
          by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia).
        pose proof (div8_step0 i ltac:(lia) ltac:(auto)) as Hq'.
        remember ((i-1)/8) as q.
        forward. entailer!. rewrite Hq'. reflexivity.
      * forward. entailer!.
        destruct (zeq i 0). { subst. reflexivity. }
        destruct (zlt 0 i); [|lia]. destruct (zeq (i mod 8) 0); [dead_branch|].
        rewrite div8_step1 by lia. reflexivity.
      * assert (Hb : i / 8 < numbytes nb) by (apply numbytes_bound; lia).
        assert (0 <= i / 8) by (apply Z.div_pos; lia).
        forward_call (Ews, p, bl, nb - i - 1).
        { rewrite H0. entailer!. }
        { repeat split; auto; try rep_lia. rewrite H0. apply numbytes_bound. lia. }
        Intros r. rewrite H0.
        fwd.
        rewrite Znth_map by lia. unfold Vubyte at 1.
        forward.
        { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
        rewrite zext_ubyte.
        match goal with |- context [upd_Znth _ _ (Vubyte ?b)] => Exists (upd_Znth (i/8) tl b) end.
        rewrite upd_Znth_map.
        entailer!.
        all: try (destruct (zeq (i+1) 0); [lia|]; replace (i + 1 - 1) with i by lia).
        all: try list_solve.
        all: try apply derives_refl.
  - Intros tl.
    assert_PROP (isptr tmp) by entailer!.
    sep_apply (data_at_data_at_ Ews (tarray tuchar (numbytes nb)) (map Vubyte bl) p).
    rewrite <- memory_block_data_at__tarray_tuchar_eq by rep_lia.
    rewrite memory_block_data_at__tarray_tschar_eq by rep_lia.
    rewrite <- data_at_tarray_tschar_tuchar.
    forward_call (Ews, Ews, p, tmp, numbytes nb, tl).
    rewrite !data_at_tarray_tschar_tuchar.
    forward_call (tarray tuchar (numbytes nb), tmp, gv).
    { rewrite if_false by (apply isptr_not_null; auto).
      sep_apply (data_at_data_at_ Ews (tarray tuchar (numbytes nb)) (map Vubyte tl) tmp).
      cancel. }
    Exists tl. entailer!.
Qed.

(* ---------- walking from a leaf up to the root ---------- *)

(* The current node of new_code's walk, after passing the frames rd
   (the most recent first), starting at the leaf h. *)
Definition cur (h : val) (rd : list frame) : val :=
  match rd with [] => h | f :: _ => f_q f end.

Definition curv (c : int64) (par : val) (s : Z) (h : val) (rd : list frame)
    : reptype t_node :=
  match rd with
  | [] => (Vint (Int.repr 1), (Vlong c, (par, (nullval, (nullval, Vint (Int.repr s))))))
  | f :: rd' => (Vint (Int.repr 0), (Vlong (f_c f), (f_qpar f,
      (if f_dir f then f_sibp f else cur h rd',
       (if f_dir f then cur h rd' else f_sibp f, f_sym f)))))
  end.

(* Everything passed below the current node. *)
Fixpoint restp (c : int64) (par : val) (s : Z) (h : val) (rd : list frame) : mpred :=
  match rd with
  | [] => emp
  | f :: rd' => !! is_pointer_or_null (f_qpar f) &&
      (malloc_token Ews t_node (cur h rd') *
       data_at Ews t_node (curv c par s h rd') (cur h rd') *
       restp c par s h rd' * tree_rep (f_sib f) (f_q f) (f_sibp f))
  end.

Lemma ctx_ok_mid : forall l f up, ctx_ok (l ++ f :: up) -> f_qpar f = parent_of up.
Proof.
  induction l; simpl; intros.
  - destruct H; auto.
  - destruct H; eauto.
Qed.

Lemma curv_par : forall cs rd up c s h, cs = rev rd ++ up -> ctx_ok cs ->
  curv c (parent_of cs) s h rd =
  (fst (curv c (parent_of cs) s h rd),
   (fst (snd (curv c (parent_of cs) s h rd)),
    (parent_of up, snd (snd (snd (curv c (parent_of cs) s h rd)))))).
Proof.
  intros. subst cs. destruct rd as [|f rd]; simpl.
  - reflexivity.
  - assert (H1 : ctx_ok (rev rd ++ f :: up)).
    { replace (rev rd ++ f :: up) with (rev (f :: rd) ++ up). exact H0.
      simpl. rewrite <- List.app_assoc. reflexivity. }
    rewrite (ctx_ok_mid _ _ _ H1). reflexivity.
Qed.

Lemma curv_ex : forall cs rd up c s h, cs = rev rd ++ up -> ctx_ok cs ->
  exists a1 a2 a4 a5 a6 : val,
    curv c (parent_of cs) s h rd = (a1, (a2, (parent_of up, (a4, (a5, a6))))).
Proof.
  intros. pose proof (curv_par cs rd up c s h H H0) as E.
  destruct (curv c (parent_of cs) s h rd) as [x1 [x2 [x3 [x4 [x5 x6]]]]].
  simpl in E. inversion E. exists x1, x2, x4, x5, x6. reflexivity.
Qed.

Lemma walk_finish : forall rd up c par s h,
  malloc_token Ews t_node (cur h rd) * data_at Ews t_node (curv c par s h rd) (cur h rd) *
  restp c par s h rd * seg up (cur h rd)
  |-- malloc_token Ews t_node h * data_at Ews t_node (curv c par s h []) h *
      seg (rev rd ++ up) h.
Proof.
  induction rd as [|f rd IH]; intros.
  - simpl. entailer!.
  - replace (rev (f :: rd) ++ up) with (rev rd ++ f :: up)
      by (simpl; rewrite <- List.app_assoc; reflexivity).
    eapply derives_trans; [| apply (IH (f :: up))].
    cbn [restp cur seg curv]. unfold frame_rep. Intros. entailer!.
Qed.

Lemma numbytes_mod0 : forall k, 0 <= k -> k mod 8 = 0 ->
  numbytes k = k / 8 /\ numbytes (k + 1) = k / 8 + 1.
Proof.
  intros. unfold numbytes. rewrite H0.
  assert ((k + 1) mod 8 = 1).
  { rewrite Z.add_mod by lia. rewrite H0. reflexivity. }
  assert ((k + 1) / 8 = k / 8).
  { pose proof (Z.div_mod k 8 ltac:(lia)). pose proof (Z.div_mod (k+1) 8 ltac:(lia)). lia. }
  rewrite H1, H2. simpl. lia.
Qed.

Lemma numbytes_modne : forall k, 0 <= k -> k mod 8 <> 0 ->
  numbytes (k + 1) = numbytes k.
Proof.
  intros. unfold numbytes.
  pose proof (Z.div_mod k 8 ltac:(lia)). pose proof (Z.mod_pos_bound k 8 ltac:(lia)).
  pose proof (Z.div_mod (k+1) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (k+1) 8 ltac:(lia)).
  assert (k mod 8 < 7 \/ k mod 8 = 7) by lia.
  destruct H5.
  - assert ((k+1) / 8 = k / 8 /\ (k+1) mod 8 = k mod 8 + 1) as [A B].
    { split; symmetry; [apply Z.div_unique with (k mod 8 + 1) | apply Z.mod_unique with (k / 8)]; lia. }
    rewrite A, B. destruct (Z.eq_dec (k mod 8) 0); [lia|].
    destruct (Z.eq_dec (k mod 8 + 1) 0); lia.
  - assert ((k+1) / 8 = k / 8 + 1 /\ (k+1) mod 8 = 0) as [A B].
    { split; symmetry; [apply Z.div_unique with 0 | apply Z.mod_unique with (k / 8 + 1)]; lia. }
    rewrite A, B. destruct (Z.eq_dec (k mod 8) 0); [lia|]. simpl. lia.
Qed.

Arguments cur : simpl never.

Lemma bits_rep_realloc : forall nb bits bl, 0 <= nb -> Zlength bl = numbytes nb ->
  bits_rep nb bits bl |--
  !! (bits = nullval -> numbytes nb = 0 /\ map Vubyte bl = []) &&
  (if eq_dec bits nullval then emp
   else malloc_token Ews (tarray tuchar (numbytes nb)) bits *
        data_at Ews (tarray tuchar (numbytes nb)) (map Vubyte bl) bits).
Proof.
  intros. unfold bits_rep. if_tac.
  - Intros. subst nb.
    assert (bl = []).
    { destruct bl as [|b bl]; auto. rewrite Zlength_cons in H0.
      change (numbytes 0) with 0 in H0. pose proof (Zlength_nonneg bl). lia. }
    subst bl. entailer!.
  - entailer!.
Qed.

Lemma add64_repr : forall a b, Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  intros. rewrite Int64.add_unsigned. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym; apply Int64.eqm_unsigned_repr.
Qed.

Lemma body_new_code : semax_body Vprog Gprog f_new_code new_code_spec.
Proof.
  start_function.
  simpl tree_rep. Intros c.
  forward.
  forward.
  forward_loop (EX rd : list frame, EX up : list frame, EX bits : val, EX bl : list byte,
    PROP (cs = rev rd ++ up; Zlength bl = numbytes (Zlength rd);
          bits = nullval <-> rd = [])
    LOCAL (temp _leaf (cur h rd); temp _numbits (Vlong (Int64.repr (Zlength rd)));
           temp _bits bits; gvars gv)
    SEP (mem_mgr gv; oom gv; malloc_token Ews t_node (cur h rd);
         data_at Ews t_node (curv c (parent_of cs) s h rd) (cur h rd);
         restp c (parent_of cs) s h rd; seg up (cur h rd);
         bits_rep (Zlength rd) bits bl))
  break: (EX rd : list frame, EX up : list frame, EX bits : val, EX bl : list byte,
    PROP (cs = rev rd ++ up; Zlength bl = numbytes (Zlength rd);
          bits = nullval <-> rd = [])
    LOCAL (temp _numbits (Vlong (Int64.repr (Zlength rd))); temp _bits bits; gvars gv)
    SEP (mem_mgr gv; oom gv; malloc_token Ews t_node (cur h rd);
         data_at Ews t_node (curv c (parent_of cs) s h rd) (cur h rd);
         restp c (parent_of cs) s h rd; seg up (cur h rd);
         bits_rep (Zlength rd) bits bl)).
  - Exists (@nil frame) cs nullval (@nil byte).
    unfold bits_rep. rewrite if_true by auto.
    change (cur h []) with h. change (restp c (parent_of cs) s h []) with emp.
    change (curv c (parent_of cs) s h []) with
      (Vint (Int.repr 1), (Vlong c, (parent_of cs, (nullval, (nullval, Vint (Int.repr s)))))).
    entailer!. tauto.
  - Intros rd up bits bl.
    destruct (curv_ex cs rd up c s h H3 H) as (a1 & a2 & a4 & a5 & a6 & Ecv).
    rewrite Ecv.
    assert_PROP (isptr (cur h rd)) as Hcur by entailer!.
    assert (Hk : Zlength rd + Zlength up <= 256).
    { assert (Zlength cs = Zlength rd + Zlength up)
        by (subst cs; rewrite Zlength_app, Zlength_rev; auto).
      unfold MAXBITS in H0. lia. }
    destruct up as [|f up'].
    + unfold t_node. cbn [parent_of].
      forward_if (temp _t'1 (Vint Int.zero)).
      { forward. forward. entailer!. }
      { assert_PROP False by entailer!. contradiction. }
      forward_if.
      { dead_branch. }
      { forward. Exists rd (@nil frame) bits bl. rewrite Ecv. entailer!. }
    + cbn [parent_of seg] in *. unfold frame_rep. Intros. unfold t_node.
      
      assert_PROP (isptr (f_q f)) as Hq by entailer!.
      forward_if (temp _t'1 (Vint Int.one)).
      { forward. forward. entailer!.
        destruct (f_q f); try contradiction. reflexivity. }
      { exfalso. match goal with HH : _ = nullval |- _ => change (cur h rd = nullval) in HH;
          rewrite HH in Hcur; exact Hcur end. }
      forward_if.
      2: { dead_branch. }
      forward.
      forward.
      forward.
      set (k := Zlength rd) in *.
      assert (Hk0 : 0 <= k) by (unfold k; apply Zlength_nonneg).
      assert (Hk1 : k <= 255) by (rewrite Zlength_cons in Hk; pose proof (Zlength_nonneg up'); lia).
      pose proof (Z.mod_pos_bound k 8 ltac:(lia)) as Hm8.
      change (Int.signed (Int.repr 8)) with 8 in *.
      rewrite divu8, modu8 by rep_lia.
      rewrite Int64.unsigned_repr by rep_lia.
      rewrite !zext8_repr by lia.
      freeze [2;3;4;5;6;7;8] FR.
      forward_if (EX b2 : val, EX bl2 : list byte,
        PROP (isptr b2; Zlength bl2 = numbytes (k+1))
        LOCAL (temp _cur_byte (Vlong (Int64.repr (k/8))); temp _cur_bit (Vint (Int.repr (k mod 8)));
               temp _parent (f_q f); temp _t'1 (Vint Int.one); temp _leaf (cur h rd);
               temp _numbits (Vlong (Int64.repr k)); temp _bits b2; gvars gv)
        SEP (mem_mgr gv; oom gv; FRZL FR;
             malloc_token Ews (tarray tuchar (numbytes (k+1))) b2;
             data_at Ews (tarray tuchar (numbytes (k+1))) (map Vubyte bl2) b2)).
      * rename H8 into Hm.
        destruct (numbytes_mod0 k Hk0 Hm) as [N1 N2].
        forward.
        sep_apply (bits_rep_realloc k bits bl Hk0 H4). Intros.
        forward_call (bits, numbytes k, k/8+1, map Vubyte bl, gv).
        { assert (0 <= k / 8 <= 32) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia).
          rep_lia. }
        Intros q.
        change (Int.signed (Int.repr 1)) with 1. rewrite add64_repr.
        rewrite N1, Z.min_l by lia.
        replace (k / 8 + 1 - k / 8) with 1 by lia.
        assert_PROP (isptr q) as Hq2 by entailer!.
        assert (Hkb : 0 <= k / 8 <= 32)
          by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia).
        assert (Hbl : Zlength bl = k / 8) by lia.
        remember (k / 8) as kb.
        forward.
        Exists q (bl ++ [Byte.zero]).
        rewrite N2.
        entailer!.
        { list_solve. }
        apply derives_refl'. f_equal.
        rewrite sublist_same by list_solve.
        list_solve.
      * rename H8 into Hm.
        forward.
        assert (Hk2 : k <> 0) by (intro E; rewrite E in Hm; apply Hm; reflexivity).
        assert (Hb : bits <> nullval)
          by (intro E; apply H5 in E; apply Hk2; unfold k; rewrite E; reflexivity).
        unfold bits_rep. rewrite if_false by auto.
        Exists bits bl. rewrite numbytes_modne by lia.
        entailer!.
      * Intros b2 bl2. thaw FR.
        forward.
        { entailer!. destruct (f_dir f).
          - apply isptr_is_pointer_or_null; auto.
          - auto. }
        assert (Hb8 : k / 8 < numbytes (k + 1)) by (apply numbytes_bound; lia).
        assert (Hb0 : 0 <= k / 8) by (apply Z.div_pos; lia).
        forward_if ((EX bl3 : list byte,
          PROP (Zlength bl3 = numbytes (k+1))
          LOCAL (temp _cur_byte (Vlong (Int64.repr (k/8)));
                 temp _cur_bit (Vint (Int.repr (k mod 8)));
                 temp _parent (f_q f); temp _leaf (cur h rd);
                 temp _numbits (Vlong (Int64.repr k)); temp _bits b2; gvars gv)
          SEP (mem_mgr gv; oom gv;
               malloc_token Ews t_node (cur h rd);
               data_at Ews t_node
                 (a1, (a2, (f_q f, (a4, (a5, a6))))) (cur h rd);
               restp c (parent_of cs) s h rd;
               malloc_token Ews t_node (f_q f);
               data_at Ews t_node
                 (Vint (Int.repr 0), (Vlong (f_c f), (f_qpar f,
                   (if f_dir f then f_sibp f else cur h rd,
                    (if f_dir f then cur h rd else f_sibp f, f_sym f))))) (f_q f);
               tree_rep (f_sib f) (f_q f) (f_sibp f); seg up' (f_q f);
               malloc_token Ews (tarray tuchar (numbytes (k + 1))) b2;
               data_at Ews (tarray tuchar (numbytes (k + 1))) (map Vubyte bl3) b2))%assert : environ -> mpred).
        
        { destruct (f_dir f); ptr_test_tac. }
        
        { fwd. rewrite Znth_map by lia. unfold Vubyte at 1.
          forward.
          { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
          rewrite zext_ubyte.
          match goal with |- context [upd_Znth _ _ (Vubyte ?b)] =>
            Exists (upd_Znth (k/8) bl2 b) end.
          rewrite upd_Znth_map.
          entailer!.
          all: try list_solve. }
        { forward. Exists bl2. entailer!. }
        Intros bl3.
        forward.
        forward.
        Exists (f :: rd) up' b2 bl3.
        change (cur h (f :: rd)) with (f_q f).
        cbn [restp curv]. rewrite Ecv.
        unfold bits_rep. rewrite if_false by (apply isptr_not_null; auto).
        rewrite Zlength_cons. fold k.
        entailer!.
        split.
        { simpl. rewrite <- List.app_assoc. reflexivity. }
        split; intro E; [rewrite E in Pb2; contradiction | discriminate].
  - Intros rd up bits bl.
    sep_apply (walk_finish rd up c (parent_of cs) s h).
    rewrite <- H3.
    forward_if (EX bl' : list byte,
      PROP (Zlength bl' = numbytes (Zlength rd))
      LOCAL (temp _numbits (Vlong (Int64.repr (Zlength rd))); temp _bits bits; gvars gv)
      SEP (mem_mgr gv; oom gv; malloc_token Ews t_node h;
           data_at Ews t_node (curv c (parent_of cs) s h []) h; seg cs h;
           bits_rep (Zlength rd) bits bl')).
    + unfold bits_rep. if_tac; ptr_test_tac.
    + assert (Hb : bits <> nullval) by (intro E; subst; contradiction).
      assert (Hrd : rd <> []) by (intro E; apply H5 in E; contradiction).
      assert (Hk : 0 < Zlength rd <= 256).
      { assert (Zlength cs = Zlength rd + Zlength up)
          by (rewrite H3, Zlength_app, Zlength_rev; auto).
        destruct rd; [contradiction|]. rewrite Zlength_cons in *.
        pose proof (Zlength_nonneg rd). pose proof (Zlength_nonneg up).
        unfold MAXBITS in H0. lia. }
      unfold bits_rep. rewrite if_false by auto. Intros.
      forward_call (bits, Zlength rd, bl, gv).
      Intros bl'.
      Exists bl'. unfold bits_rep. rewrite if_false by auto. entailer!.
    + forward. Exists bl. entailer!.
    + Intros bl'.
      forward_call (t_code, gv).
      Intros q.
      unfold t_code.
      forward. forward. forward.
      Exists q. unfold code_rep. Exists (Zlength rd) bits bl'.
      simpl tree_rep. Exists c.
      entailer!.
      rewrite Zlength_app, Zlength_rev in H0.
      pose proof (Zlength_nonneg up). pose proof (Zlength_nonneg rd). lia.
Qed.

(* ---------- build_symbol_encoder ---------- *)

Lemma code_or_null_null : code_or_null nullval = emp.
Proof. unfold code_or_null. rewrite if_true by auto. auto. Qed.

Lemma code_or_null_ptr : forall q, isptr q -> code_or_null q = code_rep q.
Proof. intros. unfold code_or_null. rewrite if_false by (apply isptr_not_null; auto). auto. Qed.

Lemma iter_code_upd : forall codes s q, 0 <= s < Zlength codes -> Znth s codes = nullval ->
  code_rep q * iter_sepcon code_or_null codes |-- iter_sepcon code_or_null (upd_Znth s codes q).
Proof.
  intros.
  sep_apply code_rep_local_facts. Intros.
  replace (upd_Znth s codes q)
    with (sublist 0 s codes ++ q :: sublist (s+1) (Zlength codes) codes) by list_solve.
  replace (iter_sepcon code_or_null codes)
    with (iter_sepcon code_or_null
            (sublist 0 s codes ++ Znth s codes :: sublist (s+1) (Zlength codes) codes))
    by (f_equal; list_solve).
  rewrite !iter_sepcon_app. simpl iter_sepcon.
  rewrite H0, code_or_null_null, (code_or_null_ptr q) by auto. cancel.
Qed.

Lemma NoDup_app_split : forall (a b : list Z), NoDup (a ++ b) ->
  NoDup a /\ NoDup b /\ (forall x, In x a -> ~ In x b).
Proof.
  induction a; simpl; intros.
  - split; [constructor | split; auto].
  - inversion H; subst. destruct (IHa b H3) as (A & B & C).
    split; [constructor; auto; intro; apply H2; apply in_or_app; auto|].
    split; auto.
    intros x [<- | Hx]; auto.
    intro. apply H2. apply in_or_app; auto.
Qed.

Lemma Znth_null_range : forall (codes : list val) s, Zlength codes = 256 ->
  Znth s codes = nullval -> 0 <= s < 256.
Proof.
  intros. destruct (zlt s 0).
  - rewrite Znth_underflow in H0 by auto. discriminate.
  - destruct (zlt s 256); [lia|].
    rewrite Znth_overflow in H0 by lia. discriminate.
Qed.

Lemma body_build_symbol_encoder : semax_body Vprog Gprog f_build_symbol_encoder
  build_symbol_encoder_spec.
Proof.
  start_function.
  forward_if (PROP (h <> nullval)
    LOCAL (temp _subtree h; temp _pSF pSE; gvars gv)
    SEP (mem_mgr gv; oom gv; seg cs h; tree_rep t (parent_of cs) h;
         data_at Ews t_enc codes pSE; iter_sepcon code_or_null codes)).
  - forward. Exists codes.
    assert_PROP (t = HNil) as Ht.
    { sep_apply tree_rep_local_facts. entailer!. tauto. }
    subst t. entailer!.
  - forward. entailer!.
  - Intros.
    destruct t as [|s|l r].
    + simpl tree_rep. Intros. contradiction.
    + simpl tree_rep. Intros c0.
      forward.
      forward_if.
      2: { dead_branch. }
      forward_call (cs, h, s, gv).
      { simpl tree_rep. Exists c0. entailer!. }
      { simpl in H0. lia. }
      Intros q.
      simpl tree_rep. Intros c1.
      forward.
      { entailer!. rep_lia. }
      unfold t_enc.
      forward.
      { entailer!; rep_lia. }
      assert_PROP (isptr q) by entailer!.
      change (stackframe_of f_build_symbol_encoder) with (@emp (environ -> mpred) _ _).
      rewrite sepcon_emp.
      Exists (upd_Znth s codes q).
      simpl tree_rep. Exists c1.
      sep_apply (iter_code_upd codes s q). { rep_lia. }
      { inversion H2; auto. }
      entailer!.
      split.
      * intros s0 Hs0 Hn.
        rewrite upd_Znth_diff by (try rep_lia; intro; subst; apply Hn; simpl; auto). auto.
      * constructor; auto. rewrite upd_Znth_same by rep_lia. apply isptr_not_null; auto.
    + simpl tree_rep. Intros c0 sym pl pr.
      forward.
      forward_if.
      { dead_branch. }
      simpl leaves in *. simpl height in *.
      destruct (NoDup_app_split _ _ H1) as (Nl & Nr & Dlr).
      apply Forall_app in H2. destruct H2 as [Fl Fr].
      forward.
      forward_call (mkFrame false h (parent_of cs) c0 sym r pr :: cs, l, pl, pSE, codes, gv).
      { simpl seg. unfold frame_rep. simpl. entailer!. }
      { split. { simpl; auto. }
        rewrite Zlength_cons. pose proof (Z.le_max_l (height l) (height r)). lia. }
      Intros codes1.
      match goal with HH : forall s, _ -> ~ In s (leaves l) -> _ |- _ => rename HH into Hsame1 end.
      match goal with HH : Forall _ (leaves l) |- _ => rename HH into Hset1 end.
      simpl seg. unfold frame_rep. simpl. Intros.
      forward.
      forward_call (mkFrame true h (parent_of cs) c0 sym l pl :: cs, r, pr, pSE, codes1, gv).
      { simpl seg. unfold frame_rep. simpl. entailer!. }
      { repeat split; auto.
        all: try (rewrite Zlength_cons; pose proof (Z.le_max_r (height l) (height r)); lia).
        rewrite Forall_forall in Fr |- *. intros x Hx.
        pose proof (Fr x Hx).
        rewrite Hsame1; auto. apply Znth_null_range with codes; auto.
        intro Hl. exact (Dlr x Hl Hx). }
      Intros codes2.
      match goal with HH : forall s, _ -> ~ In s (leaves r) -> _ |- _ => rename HH into Hsame2 end.
      match goal with HH : Forall _ (leaves r) |- _ => rename HH into Hset2 end.
      simpl seg. unfold frame_rep. cbn [f_dir f_q f_qpar f_c f_sym f_sib f_sibp]. Intros.
      change (stackframe_of f_build_symbol_encoder) with (@emp (environ -> mpred) _ _).
      rewrite sepcon_emp.
      Exists codes2.
      simpl tree_rep. Exists c0 sym pl pr.
      entailer!.
      split.
      * intros s0 Hs0 Hn.
        rewrite Hsame2 by (auto; intro; apply Hn; apply in_or_app; auto).
        apply Hsame1; auto. intro; apply Hn; apply in_or_app; auto.
      * apply Forall_app. split; auto.
        rewrite Forall_forall in Hset1, Fl |- *. intros x Hx.
        assert (0 <= x < 256) by (apply Znth_null_range with codes; auto).
        rewrite Hsame2; auto.
Qed.

(* ---------- calculate_huffman_codes: a forest of trees ---------- *)

(* What a root owns besides its own cell (which qsort's comparator reads). *)
Definition troot (t : htree) (p : val) (v : reptype t_node) : mpred :=
  match t with
  | HNil => FF
  | HLeaf s => !! (0 <= s <= Byte.max_unsigned /\ fst v = Vint (Int.repr 1) /\
                   fst (snd (snd (snd v))) = nullval /\
                   fst (snd (snd (snd (snd v)))) = nullval /\
                   snd (snd (snd (snd (snd v)))) = Vint (Int.repr s)) &&
               malloc_token Ews t_node p
  | HNode l r => !! (fst v = Vint (Int.repr 0)) &&
      (malloc_token Ews t_node p * tree_rep l p (fst (snd (snd (snd v)))) *
       tree_rep r p (fst (snd (snd (snd (snd v))))))
  end.

Lemma tree_root_split : forall t par p, t <> HNil ->
  tree_rep t par p |-- EX v : reptype t_node,
    !! (fst (snd (snd v)) = par /\ is_pointer_or_null par /\ exists c, fst (snd v) = Vlong c) &&
    (data_at Ews t_node v p * troot t p v).
Proof.
  intros. destruct t as [|s|l r]; [congruence| |].
  - simpl tree_rep. Intros c.
    Exists (Vint (Int.repr 1), (Vlong c, (par, (nullval, (nullval, Vint (Int.repr s)))))).
    simpl troot. entailer!. eauto.
  - simpl tree_rep. Intros c sym pl pr.
    Exists (Vint (Int.repr 0), (Vlong c, (par, (pl, (pr, sym))))).
    simpl troot. entailer!. eauto.
Qed.

Lemma tree_root_fold : forall t par p (v : reptype t_node),
  is_pointer_or_null par -> fst (snd (snd v)) = par -> (exists c, fst (snd v) = Vlong c) ->
  data_at Ews t_node v p * troot t p v |-- tree_rep t par p.
Proof.
  intros t par p [a [b [c [d [e f]]]]] Hp Hpar [k Hk]. simpl in Hpar, Hk. subst.
  destruct t as [|s|l r]; simpl troot.
  - rewrite sepcon_FF. apply FF_left.
  - Intros. simpl in H0, H1, H2, H3. subst a d e f.
    simpl tree_rep. Exists k. entailer!.
  - Intros. simpl in H. subst. simpl tree_rep. Exists k f d e. entailer!.
Qed.

Fixpoint full (t : htree) : Prop :=
  match t with HNil => False | HLeaf _ => True | HNode l r => full l /\ full r end.

Lemma height_nonneg : forall t, 0 <= height t.
Proof. induction t; simpl; lia. Qed.

Lemma full_height : forall t, full t -> height t < Zlength (leaves t).
Proof.
  induction t; simpl; intros.
  - contradiction.
  - rewrite Zlength_cons, Zlength_nil. lia.
  - destruct H. rewrite Zlength_app.
    specialize (IHt1 H). specialize (IHt2 H0).
    pose proof (Z.max_spec (height t1) (height t2)).
    pose proof (height_nonneg t1). pose proof (height_nonneg t2). lia.
Qed.

Definition elt : Type := (htree * val * reptype t_node)%type.
Definition eptr (x : elt) : val := snd (fst x).
Definition item (x : elt) : mpred :=
  data_at Ews t_node (snd x) (eptr x) * troot (fst (fst x)) (eptr x) (snd x).
Definition forest (e : list elt) : mpred := iter_sepcon item e.
Definition eok (x : elt) : Prop :=
  isptr (eptr x) /\ full (fst (fst x)) /\ fst (snd (snd (snd x))) = nullval /\
  exists c, fst (snd (snd x)) = Vlong c.
Definition fleaves (e : list elt) : list Z := flat_map (fun x => leaves (fst (fst x))) e.

Fixpoint lookup (e : list elt) (x : val) : list qsort_cell :=
  match e with
  | [] => []
  | y :: e' => if eq_dec x (eptr y)
               then [(x, existT (fun t => reptype t) t_node (snd y))]
               else lookup e' x
  end.

Lemma lookup_null : forall e, Forall eok e -> lookup e nullval = [].
Proof.
  induction e; simpl; intros; auto. inversion H; subst.
  destruct H2 as (Hp & _).
  rewrite if_false by (intro E; rewrite <- E in Hp; contradiction). auto.
Qed.

Lemma lookup_ok : forall e x, Forall eok e -> (x = nullval \/ In x (map eptr e)) ->
  E_ok (lookup e) x.
Proof.
  induction e as [|y e IH]; simpl; intros x HF Hx.
  - destruct Hx as [Hx|[]]. left; auto.
  - inversion HF; subst. destruct H1 as (Hp & _ & _ & c & Hc).
    unfold E_ok. simpl lookup.
    destruct (eq_dec x (eptr y)) as [Ex|Nx].
    + right. exists (snd y), c. rewrite if_true by auto. split; auto.
    + rewrite if_false by auto. destruct Hx as [Hx | [Hx | Hx]].
      * left. split; auto. subst x. apply lookup_null; auto.
      * congruence.
      * exact (IH x H2 (or_intror Hx)).
Qed.

Lemma lookup_app_notin : forall e1 e2 x, ~ In x (map eptr e1) ->
  lookup (e1 ++ e2) x = lookup e2 x.
Proof.
  induction e1; simpl; intros; auto.
  rewrite if_false by (intro; apply H; left; auto). apply IHe1. tauto.
Qed.

Definition dpart (x : elt) : mpred := data_at Ews t_node (snd x) (eptr x).
Definition rpart (x : elt) : mpred := troot (fst (fst x)) (eptr x) (snd x).

Lemma qsort_elems_map : forall post pre, NoDup (map eptr (pre ++ post)) ->
  iter_sepcon (qsort_elem Ews (lookup (pre ++ post))) (map eptr post) = iter_sepcon dpart post.
Proof.
  induction post as [|y post IH]; intros pre ND; [reflexivity|].
  change (map eptr (y :: post)) with (eptr y :: map eptr post).
  change (iter_sepcon dpart (y :: post)) with (dpart y * iter_sepcon dpart post).
  change (iter_sepcon (qsort_elem Ews (lookup (pre ++ y :: post))) (eptr y :: map eptr post))
    with (qsort_elem Ews (lookup (pre ++ y :: post)) (eptr y) *
          iter_sepcon (qsort_elem Ews (lookup (pre ++ y :: post))) (map eptr post)).
  rewrite map_app in ND. simpl in ND.
  apply NoDup_remove_2 in ND as NI.
  unfold qsort_elem at 1.
  rewrite lookup_app_notin by (intro; apply NI; apply in_or_app; auto).
  unfold lookup at 1. rewrite if_true by auto.
  replace (pre ++ y :: post) with ((pre ++ [y]) ++ post) by (rewrite <- app_assoc; auto).
  rewrite IH.
  - unfold dpart. simpl. rewrite sepcon_emp. auto.
  - rewrite <- app_assoc. simpl. rewrite map_app. auto.
Qed.

Lemma iter_qsort_null : forall E k, E nullval = [] ->
  iter_sepcon (qsort_elem Ews E) (Zrepeat nullval k) = emp.
Proof.
  intros. unfold Zrepeat. generalize (Z.to_nat k). induction n; simpl; auto.
  rewrite IHn. unfold qsort_elem. rewrite H. simpl. rewrite sepcon_emp. auto.
Qed.

Lemma qsort_elems : forall e a k, Forall eok e -> NoDup (map eptr e) ->
  Permutation a (map eptr e ++ Zrepeat nullval k) ->
  iter_sepcon (qsort_elem Ews (lookup e)) a = iter_sepcon dpart e.
Proof.
  intros. rewrite (iter_sepcon_permutation _ H1).
  rewrite iter_sepcon_app. rewrite iter_qsort_null by (apply lookup_null; auto).
  rewrite sepcon_emp. apply (qsort_elems_map e []). auto.
Qed.

Lemma forest_split : forall e, forest e = iter_sepcon dpart e * iter_sepcon rpart e.
Proof.
  induction e; simpl; [rewrite sepcon_emp; auto|].
  unfold forest in *. simpl. rewrite IHe. unfold item, dpart, rpart.
  apply pred_ext; cancel.
Qed.

Lemma dpart_nodup : forall e, iter_sepcon dpart e |-- !! NoDup (map eptr e).
Proof.
  induction e as [|y e IH]; simpl; [entailer!; constructor|].
  sep_apply IH. Intros.
  assert_PROP (~ In (eptr y) (map eptr e)).
  { apply not_prop_right. intro HI. apply in_map_iff in HI. destruct HI as (z & Ez & Hz).
    apply in_split in Hz. destruct Hz as (e1 & e2 & ->).
    rewrite iter_sepcon_app. cbn [iter_sepcon]. unfold dpart. rewrite Ez.
    sep_apply (data_at_conflict Ews t_node (snd y) (snd z) (eptr y)
                 ltac:(auto with share) ltac:(simpl; lia)).
    normalize. }
  entailer!. constructor; auto.
Qed.

(* ---------- nonnull entries ---------- *)

Definition nzp (l : list val) : list val :=
  filter (fun p => if eq_dec p nullval then false else true) l.

Fixpoint nz_idx (i : Z) (l : list val) : list Z :=
  match l with
  | [] => []
  | p :: l' => (if eq_dec p nullval then [] else [i]) ++ nz_idx (i + 1) l'
  end.

Lemma nz_idx_cons : forall p l i,
  nz_idx i (p :: l) = (if eq_dec p nullval then [] else [i]) ++ nz_idx (i + 1) l.
Proof. reflexivity. Qed.

Lemma nz_idx_range : forall l i, Forall (fun s => i <= s < i + Zlength l) (nz_idx i l).
Proof.
  induction l as [|a l IHl]; intros; [constructor|].
  rewrite nz_idx_cons. apply Forall_app. split.
  - pose proof (Zlength_nonneg l).
    destruct (eq_dec a nullval); constructor; auto. rewrite Zlength_cons. lia.
  - eapply Forall_impl; [|apply IHl]. intros. simpl in H. rewrite Zlength_cons. lia.
Qed.

Lemma nz_idx_nodup : forall l i, NoDup (nz_idx i l).
Proof.
  induction l as [|a l IHl]; intros; [constructor|].
  rewrite nz_idx_cons. destruct (eq_dec a nullval); simpl; auto.
  constructor; auto. intro HI. pose proof (nz_idx_range l (i+1)).
  rewrite Forall_forall in H. apply H in HI. lia.
Qed.

Lemma nz_idx_in : forall l i s, 0 <= s < Zlength l -> Znth s l <> nullval ->
  In (i + s) (nz_idx i l).
Proof.
  induction l as [|a l IHl]; intros.
  - rewrite Zlength_nil in H. lia.
  - rewrite nz_idx_cons. rewrite Zlength_cons in H. apply in_or_app.
    destruct (zeq s 0).
    + subst. rewrite Znth_0_cons in H0. left. rewrite if_false by auto. left. lia.
    + right. rewrite Znth_pos_cons in H0 by lia.
      replace (i + s) with (i + 1 + (s - 1)) by lia. apply IHl; auto. lia.
Qed.

Lemma nz_idx_len : forall l i, Zlength (nz_idx i l) <= Zlength l.
Proof.
  induction l as [|a l IHl]; intros; [simpl; rewrite !Zlength_nil; lia|].
  rewrite nz_idx_cons, Zlength_app, Zlength_cons. specialize (IHl (i+1)).
  destruct (eq_dec a nullval); simpl; rewrite ?Zlength_cons, ?Zlength_nil; lia.
Qed.

Lemma nzp_cons : forall a l, nzp (a :: l) = if eq_dec a nullval then nzp l else a :: nzp l.
Proof. intros. unfold nzp. cbn [filter]. destruct (eq_dec a nullval); auto. Qed.

Lemma nzp_len : forall l, 0 <= Zlength (nzp l) <= Zlength l.
Proof.
  intros. unfold nzp. split. apply Zlength_nonneg.
  rewrite !Zlength_correct. apply inj_le. apply filter_length_le.
Qed.

Lemma nzp_perm : forall l, Permutation l (nzp l ++ Zrepeat nullval (Zlength l - Zlength (nzp l))).
Proof.
  induction l as [|a l IH]; [constructor|].
  rewrite nzp_cons, Zlength_cons. pose proof (nzp_len l).
  destruct (eq_dec a nullval).
  - subst. replace (Z.succ (Zlength l) - Zlength (nzp l)) with (1 + (Zlength l - Zlength (nzp l)))
      by lia.
    rewrite <- Zrepeat_app by lia. change (Zrepeat nullval 1) with [nullval].
    eapply Permutation_trans; [constructor; apply IH|].
    simpl. apply Permutation_middle.
  - rewrite Zlength_cons.
    replace (Z.succ (Zlength l) - Z.succ (Zlength (nzp l))) with (Zlength l - Zlength (nzp l))
      by lia.
    simpl. constructor. auto.
Qed.

Lemma nzp_in : forall l x, In x (nzp l) <-> In x l /\ x <> nullval.
Proof.
  intros. unfold nzp. rewrite filter_In. destruct (eq_dec x nullval); split; intros [? ?]; auto;
  try discriminate; try contradiction.
Qed.

Lemma nzp_all : forall l, Forall (fun x => x <> nullval) l -> nzp l = l.
Proof.
  induction l as [|a l IH]; intros; auto. inversion H; subst. rewrite nzp_cons.
  rewrite if_false by auto. f_equal. auto.
Qed.

Lemma sf_forest : forall l i, sf_from i l |--
  EX e : list elt, !! (map eptr e = nzp l /\ Forall eok e /\ fleaves e = nz_idx i l) && forest e.
Proof.
  induction l as [|p l IH]; intros.
  - Exists (@nil elt). unfold forest. simpl. entailer!.
  - change (sf_from i (p :: l)) with (leaf_or_null i p * sf_from (i + 1) l).
    rewrite nzp_cons, nz_idx_cons.
    sep_apply (IH (i + 1)). Intros e. unfold leaf_or_null.
    destruct (eq_dec p nullval).
    + Exists e. entailer!.
    + sep_apply (tree_root_split (HLeaf i) nullval p ltac:(discriminate)). Intros v.
      assert_PROP (isptr p) by entailer!.
      Exists ((HLeaf i, p, v) :: e). unfold forest. simpl iter_sepcon.
      unfold item at 1. unfold eptr at 1 2 3. simpl fst. simpl snd. entailer!.
      split.
      * f_equal; auto.
      * split; auto. constructor; auto. unfold eok, eptr; simpl. repeat split; auto.
        change (fleaves ((HLeaf i, p, v) :: e)) with ([i] ++ fleaves e). rewrite H1. auto.
      * unfold item, eptr. simpl fst. simpl snd. cancel.
Qed.

Lemma sfcomp_sub : forall she E, readable_share she ->
  funspec_sub (snd SFComp_spec) (qsort_cmp_spec she E (E_ok E)).
Proof.
  intros. do_funspec_sub.
  destruct w as [[[[shc p] q] x] y]. simpl. Intros.
  Exists (she, E, shc, p, q, x, y) emp. simpl. entailer!.
  intros rho _ Hr. Exists x1. entailer!.
Qed.

Lemma troot_parent : forall t p (v : reptype t_node) c',
  troot t p v = troot t p (fst v, (fst (snd v), (c', snd (snd (snd v))))).
Proof. intros. destruct t; reflexivity. Qed.

Lemma perm_reorder : forall e a, Permutation (map eptr e) a ->
  exists e', map eptr e' = a /\ Permutation e e'.
Proof.
  intros. apply Permutation_sym in H. destruct (Permutation_map_inv _ _ H) as (e' & E & P).
  exists e'. auto.
Qed.

Lemma eok_perm : forall e e', Permutation e e' -> Forall eok e -> Forall eok e'.
Proof.
  intros. rewrite Forall_forall in *. intros. apply H0.
  apply (Permutation_in x (Permutation_sym H)). auto.
Qed.

Lemma fleaves_perm : forall e e', Permutation e e' -> Permutation (fleaves e) (fleaves e').
Proof. intros. unfold fleaves. apply Permutation_flat_map. auto. Qed.

Lemma ok_all : forall e l, Forall eok e -> (forall x, In x l -> x = nullval \/ In x (map eptr e)) ->
  Forall (E_ok (lookup e)) l /\ Forall is_pointer_or_null l.
Proof.
  intros. split; rewrite Forall_forall; intros x Hx.
  - apply lookup_ok; auto.
  - destruct (H0 x Hx) as [-> | Hi]; [simpl; auto|].
    apply in_map_iff in Hi. destruct Hi as (y & <- & Hy).
    rewrite Forall_forall in H. destruct (H y Hy) as (Hp & _). apply isptr_is_pointer_or_null; auto.
Qed.

Lemma nzp_app : forall a b, nzp (a ++ b) = nzp a ++ nzp b.
Proof. intros. unfold nzp. apply filter_app. Qed.

Lemma nzp_one : forall x, nzp [x] = if eq_dec x nullval then [] else [x].
Proof. intros. rewrite nzp_cons. destruct (eq_dec x nullval); reflexivity. Qed.

Lemma nzp_snoc : forall a i, 0 <= i < Zlength a ->
  nzp (sublist 0 (i + 1) a) =
  nzp (sublist 0 i a) ++ (if eq_dec (Znth i a) nullval then [] else [Znth i a]).
Proof.
  intros. rewrite (sublist_split 0 i (i+1)) by lia. rewrite sublist_len_1 by lia.
  rewrite nzp_app, nzp_one. auto.
Qed.

Lemma dpart_valid : forall e x, In x (map eptr e) -> iter_sepcon dpart e |-- valid_pointer x.
Proof.
  intros. apply in_map_iff in H as (y & <- & Hy). apply in_split in Hy as (e1 & e2 & ->).
  rewrite iter_sepcon_app. simpl. apply sepcon_valid_pointer2. apply sepcon_valid_pointer1.
  unfold dpart. auto 50 with valid_pointer.
Qed.

(* The frequency array while calculate_huffman_codes shifts entries
   2..n-1 down by one after a merge (q is the merged node). *)
Definition shc (q : val) (A : list val) (n i : Z) : list val :=
  q :: sublist 2 (i + 1) A ++ sublist i n A ++ Zrepeat nullval (256 - n).

Lemma shc_init : forall q A n, Zlength A = n -> 2 <= n <= 256 ->
  upd_Znth 0 (A ++ Zrepeat nullval (256 - n)) q = shc q A n 1.
Proof. intros. unfold shc. list_solve. Qed.

Lemma shc_znth : forall q A n i, Zlength A = n -> 1 <= i -> i + 1 < n -> n <= 256 ->
  Znth (i + 1) (shc q A n i) = Znth (i + 1) A.
Proof. intros. unfold shc. list_solve. Qed.

Lemma shc_step : forall q A n i, Zlength A = n -> 1 <= i -> i + 1 < n -> n <= 256 ->
  upd_Znth i (shc q A n i) (Znth (i + 1) A) = shc q A n (i + 1).
Proof. intros. unfold shc. list_solve. Qed.

Lemma shc_end : forall q A n, Zlength A = n -> 2 <= n <= 256 ->
  upd_Znth (n - 1) (shc q A n (n - 1)) nullval =
  (q :: sublist 2 n A) ++ Zrepeat nullval (256 - (n - 1)).
Proof. intros. unfold shc. list_solve. Qed.

Definition ftree (e : list elt) : htree := match e with [] => HNil | x :: _ => fst (fst x) end.

Lemma forest_final : forall e k, Zlength e <= 1 -> Forall eok e -> 0 < k ->
  iter_sepcon dpart e * iter_sepcon rpart e |--
  tree_rep (ftree e) nullval (Znth 0 (map eptr e ++ Zrepeat nullval k)).
Proof.
  intros. destruct e as [|x [|y r]].
  - simpl map. rewrite app_nil_l. rewrite Znth_Zrepeat by lia. simpl. entailer!.
  - simpl map. simpl app. rewrite Znth_0_cons.
    inversion H0; subst. destruct H4 as (Hp & _ & Hpar & Hc).
    simpl iter_sepcon. rewrite !sepcon_emp. unfold dpart, rpart. simpl ftree.
    apply tree_root_fold; [simpl; auto | exact Hpar | exact Hc].
  - rewrite !Zlength_cons in H. pose proof (Zlength_nonneg r). lia.
Qed.

Lemma ftree_leaves : forall e, Zlength e <= 1 -> leaves (ftree e) = fleaves e.
Proof.
  intros. destruct e as [|x [|y r]]; simpl; auto.
  - rewrite app_nil_r. auto.
  - rewrite !Zlength_cons in H. pose proof (Zlength_nonneg r). lia.
Qed.

Lemma ftree_height : forall e, Zlength e <= 1 -> Forall eok e ->
  height (ftree e) <= Zlength (fleaves e).
Proof.
  intros. rewrite <- ftree_leaves by auto. destruct e as [|x r]; simpl; [rewrite Zlength_nil; lia|].
  inversion H0 as [|? ? Hx]; subst. destruct Hx as (_ & Hf & _). pose proof (full_height _ Hf). lia.
Qed.

Lemma iter_code_nulls : forall n, iter_sepcon code_or_null (Zrepeat nullval n) = emp.
Proof.
  intros. unfold Zrepeat. induction (Z.to_nat n); simpl; auto.
  rewrite IHn0. unfold code_or_null. rewrite if_true by auto. apply emp_sepcon.
Qed.

Lemma fold_child : forall t p q (w u : reptype t_node),
  is_pointer_or_null q -> fst (snd (snd w)) = q -> (exists c, fst (snd w) = Vlong c) ->
  u = (fst w, (fst (snd w), (nullval, snd (snd (snd w))))) ->
  data_at Ews t_node w p * troot t p u |-- tree_rep t q p.
Proof.
  intros. subst u. rewrite <- troot_parent. apply tree_root_fold; auto.
Qed.

Definition mkvq (c : int64) (p0 p1 : val) : reptype t_node :=
  (Vint (Int.repr 0), (Vlong c, (nullval, (p0, (p1, Vundef))))).

Lemma fold_child' : forall t p q (a d g f : val) k, is_pointer_or_null q ->
  data_at Ews t_node (a, (Vlong k, (q, (d, (g, f))))) p *
  troot t p (a, (Vlong k, (nullval, (d, (g, f))))) |-- tree_rep t q p.
Proof.
  intros. apply (fold_child t p q (a, (Vlong k, (q, (d, (g, f)))))); simpl; eauto.
Qed.

Lemma dpart_fresh : forall (v : reptype t_node) q e,
  data_at Ews t_node v q * iter_sepcon dpart e |-- !! (~ In q (map eptr e)).
Proof.
  intros. apply not_prop_right. intro HI. apply in_map_iff in HI. destruct HI as (z & Ez & Hz).
  apply in_split in Hz. destruct Hz as (e1 & e2 & ->).
  rewrite iter_sepcon_app. cbn [iter_sepcon]. unfold dpart. rewrite Ez.
  sep_apply (data_at_conflict Ews t_node v (snd z) q
               ltac:(auto with share) ltac:(simpl; lia)).
  normalize.
Qed.

Lemma join_arr : forall sh t n mid (v1 v2 : list (reptype t)) p,
  Zlength v1 = mid -> Zlength v2 = n - mid ->
  data_at sh (tarray t mid) v1 p *
  data_at sh (tarray t (n - mid)) v2 (field_address0 (tarray t n) [ArraySubsc mid] p)
  |-- data_at sh (tarray t n) (v1 ++ v2) p.
Proof. intros. rewrite (split2_data_at_Tarray_app mid n); auto. Qed.

(* The frequency array while calculate_huffman_codes moves the nonnull
   entries of a to the front: i entries done. *)
Definition comp (a : list val) (i : Z) : list val :=
  nzp (sublist 0 i a) ++ Zrepeat nullval (i - Zlength (nzp (sublist 0 i a))) ++
  sublist i (Zlength a) a.

Lemma comp_len : forall a i, 0 <= i <= Zlength a -> Zlength (comp a i) = Zlength a.
Proof.
  intros. unfold comp. pose proof (nzp_len (sublist 0 i a)).
  rewrite Zlength_sublist in H0 by lia. list_solve.
Qed.

Lemma comp_znth : forall a i, 0 <= i < Zlength a -> Znth i (comp a i) = Znth i a.
Proof.
  intros. unfold comp. pose proof (nzp_len (sublist 0 i a)).
  rewrite Zlength_sublist in H0 by lia.
  set (N := nzp (sublist 0 i a)) in *.
  rewrite app_assoc, Znth_app2 by (rewrite Zlength_app, Zlength_Zrepeat by lia; lia).
  rewrite Zlength_app, Zlength_Zrepeat by lia.
  replace (i - (Zlength N + (i - Zlength N))) with 0 by lia.
  rewrite Znth_sublist by lia. f_equal; lia.
Qed.

Lemma comp_null : forall a i, 0 <= i < Zlength a -> Znth i a = nullval ->
  comp a (i + 1) = comp a i.
Proof.
  intros. unfold comp. rewrite nzp_snoc by lia. rewrite if_true by auto. rewrite app_nil_r.
  pose proof (nzp_len (sublist 0 i a)). rewrite Zlength_sublist in H1 by lia.
  set (N := nzp (sublist 0 i a)) in *.
  rewrite (sublist_split i (i+1) (Zlength a) a) by lia. rewrite sublist_len_1 by lia.
  rewrite H0.
  replace (i + 1 - Zlength N) with ((i - Zlength N) + 1) by lia.
  rewrite <- Zrepeat_app by lia. change (Zrepeat nullval 1) with [nullval].
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma comp_nonnull : forall a i, 0 <= i < Zlength a -> Znth i a <> nullval ->
  upd_Znth (Zlength (nzp (sublist 0 i a))) (upd_Znth i (comp a i) nullval) (Znth i a) =
  comp a (i + 1).
Proof.
  intros. unfold comp. rewrite nzp_snoc by lia. rewrite if_false by auto.
  pose proof (nzp_len (sublist 0 i a)). rewrite Zlength_sublist in H1 by lia.
  set (N := nzp (sublist 0 i a)) in *.
  rewrite (sublist_split i (i+1) (Zlength a) a) by lia. rewrite sublist_len_1 by lia.
  list_solve.
Qed.

(* ---------- arrays of node pointers as arrays of void pointers ---------- *)

Lemma sf_void : forall sh n l p,
  data_at sh (tarray (tptr t_node) n) l p = data_at sh (tarray (tptr tvoid) n) l p.
Proof.
  intros. unfold data_at, field_at, at_offset.
  f_equal.
  - f_equal. unfold field_compatible. apply prop_ext. simpl.
    split; intros (A & B & C & D & F); repeat split; auto;
    unfold align_compatible in *; destruct p; auto;
    (apply align_compatible_rec_Tarray; intros;
     eapply align_compatible_rec_Tarray_inv in D; [|eassumption];
     eapply align_compatible_rec_by_value_inv in D; [|reflexivity];
     eapply align_compatible_rec_by_value; [reflexivity|]; auto).
Qed.

Lemma eptr_eq : forall t p (v : reptype t_node), eptr (t, p, v) = p.
Proof. reflexivity. Qed.

Lemma body_calculate_huffman_codes : semax_body Vprog Gprog f_calculate_huffman_codes
  calculate_huffman_codes_spec.
Proof.
  start_function.
  unfold sf_rep.
  sep_apply (sf_forest l 0). Intros e0.
  rename H0 into He0, H1 into Hok0, H2 into Hlv0, H into H0.
  forward. forward. forward. forward. forward.
  unfold forest. rewrite forest_split.
  assert_PROP (NoDup (map eptr e0)) as ND0.
  { sep_apply (dpart_nodup e0). entailer!. }
  assert (Hlen0 : Zlength (map eptr e0) = Zlength (nzp l)) by (rewrite He0; auto).
  rewrite Zlength_map in Hlen0.
  assert (Hperm0 : Permutation l (map eptr e0 ++ Zrepeat nullval (256 - Zlength e0))).
  { rewrite He0, Hlen0, <- H0. apply nzp_perm. }
  destruct (ok_all e0 l Hok0) as [Fok0 Fpn0].
  { intros x Hx. destruct (eq_dec x nullval); [left; auto | right].
    rewrite He0. apply nzp_in. auto. }
  rewrite <- (qsort_elems e0 l (256 - Zlength e0)) by auto.
  make_func_ptr _SFComp.
  replace_SEP 0 (func_ptr' (qsort_cmp_spec Ews (lookup e0) (E_ok (lookup e0))) (gv _SFComp)).
  { entailer!. apply func_ptr'_mono. apply sfcomp_sub. auto with share. }
  unfold t_sf. rewrite sf_void.
  forward_call (sh, p, l, Ews, lookup e0, E_ok (lookup e0), gv _SFComp, gv).
  { rewrite H0. entailer!. }
  { rewrite H0. cancel. }
  Intros a1. rename H into Hp1.
  sep_apply (func_ptr'_emp (qsort_cmp_spec Ews (lookup e0) (E_ok (lookup e0))) (gv _SFComp)).
  rewrite (qsort_elems e0 l (256 - Zlength e0)) by auto.
  rewrite H0, <- sf_void.
  assert (Ha1 : Zlength a1 = 256)
    by (rewrite <- H0; symmetry; apply Permutation_Zlength; auto).
  assert (Hin1 : forall x, In x a1 -> x = nullval \/ In x (map eptr e0)).
  { intros x Hx. apply (Permutation_in x (Permutation_sym Hp1)) in Hx.
    destruct (eq_dec x nullval); [left; auto | right]. rewrite He0. apply nzp_in. auto. }
  assert (Fpn1 : Forall is_pointer_or_null a1).
  { rewrite Forall_forall in Fpn0 |- *. intros x Hx. apply Fpn0. apply (Permutation_in x (Permutation_sym Hp1)). auto. }
  freeze FR := (mem_mgr gv) (oom gv) (iter_sepcon rpart e0).
  forward. forward.
  forward_loop (EX i : Z,
    PROP (0 <= i <= 256)
    LOCAL (temp _i (Vint (Int.repr i));
           temp _n (Vint (Int.repr (Zlength (nzp (sublist 0 i a1)))));
           temp _pSF p; gvars gv)
    SEP (FRZL FR; iter_sepcon dpart e0;
         data_at sh (tarray (tptr t_node) 256) (comp a1 i) p))
  continue: (EX i : Z,
    PROP (0 <= i < 256)
    LOCAL (temp _i (Vint (Int.repr i));
           temp _n (Vint (Int.repr (Zlength (nzp (sublist 0 (i+1) a1)))));
           temp _pSF p; gvars gv)
    SEP (FRZL FR; iter_sepcon dpart e0;
         data_at sh (tarray (tptr t_node) 256) (comp a1 (i+1)) p))
  break: (PROP ()
    LOCAL (temp _n (Vint (Int.repr (Zlength (nzp a1)))); temp _pSF p; gvars gv)
    SEP (FRZL FR; iter_sepcon dpart e0;
         data_at sh (tarray (tptr t_node) 256)
           (nzp a1 ++ Zrepeat nullval (256 - Zlength (nzp a1))) p)).
  - Exists 0. unfold comp. rewrite sublist_nil. change (nzp []) with (@nil val).
    rewrite Ha1, sublist_same by lia. entailer!.
  - Intros i.
    assert (Hn := nzp_len (sublist 0 i a1)). rewrite Zlength_sublist in Hn by lia.
    forward_if.
    + forward.
      { entailer!. rewrite comp_znth by lia. rewrite Forall_forall in Fpn1. apply Fpn1. apply Znth_In. lia. }
      rewrite comp_znth by lia.
      forward_if (PROP ()
        LOCAL (temp _i (Vint (Int.repr i));
               temp _n (Vint (Int.repr (Zlength (nzp (sublist 0 (i+1) a1)))));
               temp _pSF p; gvars gv)
        SEP (FRZL FR; iter_sepcon dpart e0;
             data_at sh (tarray (tptr t_node) 256) (comp a1 (i+1)) p)).
      * assert (Hi : In (Znth i a1) a1) by (apply Znth_In; lia).
        destruct (Hin1 _ Hi) as [E|E].
        { rewrite E. apply tc_test_null. reflexivity. }
        apply denote_tc_test_eq_split; [|apply valid_pointer_null].
        apply sepcon_valid_pointer1. apply sepcon_valid_pointer2. apply dpart_valid. auto.
      * forward.
        { entailer!. rewrite comp_znth by lia. rewrite Forall_forall in Fpn1. apply Fpn1.
          apply Znth_In. lia. }
        rewrite comp_znth by lia.
        forward. forward. forward.
        forward.
        entailer!.
        { assert (Hnz : Znth i a1 <> nullval) by (apply isptr_not_null; exact H2).
          rewrite nzp_snoc by lia. rewrite if_false by auto. rewrite Zlength_app, Zlength_cons, Zlength_nil. reflexivity. }
        rewrite <- comp_nonnull by (try lia; apply isptr_not_null; exact H2). apply derives_refl.
      * forward. entailer!.
        { rewrite nzp_snoc by lia. rewrite if_true by auto. rewrite app_nil_r. auto. }
        rewrite comp_null by (auto; lia). apply derives_refl.
      * Exists i. entailer!.
    + forward. assert (i = 256) by lia. subst i.
      unfold comp. rewrite Ha1, sublist_same, sublist_nil, app_nil_r by lia.
      entailer!.
  - Intros i. forward. Exists (i + 1). entailer!.
  - thaw FR.
    assert (Hpz : Permutation (map eptr e0) (nzp a1))
      by (rewrite He0; unfold nzp; apply Permutation_filter; auto).
    destruct (perm_reorder e0 (nzp a1) Hpz) as (e1 & He1 & Pe1).
    rewrite <- He1.
    rewrite (iter_sepcon_permutation dpart Pe1), (iter_sepcon_permutation rpart Pe1).
    forward_while (EX e : list elt,
      PROP (Forall eok e; Zlength e <= 256; Permutation (fleaves e) (nz_idx 0 l);
            NoDup (map eptr e))
      LOCAL (temp _n (Vint (Int.repr (Zlength e))); temp _pSF p; gvars gv)
      SEP (mem_mgr gv; oom gv; iter_sepcon dpart e; iter_sepcon rpart e;
           data_at sh (tarray (tptr t_node) 256)
             (map eptr e ++ Zrepeat nullval (256 - Zlength e)) p)).
    + Exists e1.
      assert (Zlength e1 = Zlength e0) by (symmetry; apply Permutation_Zlength; auto).
      rewrite <- (Zlength_map _ _ eptr e1), He1.
      entailer!.
      split; [eapply eok_perm; eauto|]. split.
      * pose proof (nzp_len a1). lia.
      * split; [rewrite <- Hlv0; apply Permutation_sym; apply fleaves_perm; auto|].
        apply (Permutation_NoDup Hpz ND0).
    + entailer!.
    + destruct e as [|x0 [|x1 rest]];
        [rewrite Zlength_nil in HRE; lia | rewrite Zlength_cons, Zlength_nil in HRE; lia |].
      inversion H as [|? ? E0 HF1]; subst. inversion HF1 as [|? ? E1 HFr]; subst.
      destruct x0 as [[t0 p0] v0], x1 as [[t1 p1] v1].
      destruct E0 as (Pp0 & Fu0 & Pa0 & k0 & Hk0). destruct E1 as (Pp1 & Fu1 & Pa1 & k1 & Hk1).
      unfold eptr in Pp0, Pp1. simpl in Pp0, Pp1, Fu0, Fu1, Pa0, Pa1, Hk0, Hk1.
      rewrite !Zlength_cons in *.
      replace (Z.succ (Z.succ (Zlength rest))) with (Zlength rest + 2) in * by lia.
      cbn [iter_sepcon map].
      unfold dpart at 1 2. unfold rpart at 1 2. simpl eptr. simpl fst. simpl snd.
      destruct v0 as [a0 [b0 [c0 [d0 [g0 f0]]]]]. destruct v1 as [a1' [b1 [c1 [d1 [g1 f1]]]]].
      simpl in Pa0, Hk0, Pa1, Hk1. subst b0 c0 b1 c1.
      rewrite !eptr_eq. Intros.
      forward. forward.
      unfold t_node.
      forward. forward.
      forward_call (Int64.add k0 k1, p0, p1, gv).
      Intros q.
      forward. forward. forward. forward. forward.
      change (Tstruct _huffman_node_tag noattr) with t_node.
      assert_PROP (isptr q) as Pq by entailer!.
      assert_PROP (~ In q (map eptr rest)) as Fq.
      { sep_apply (dpart_fresh (Vint (Int.repr 0), (Vlong (Int64.add k0 k1),
          (nullval, (p0, (p1, Vundef))))) q rest). entailer!. }
      sep_apply (fold_child' t0 p0 q a0 d0 g0 f0 k0 (isptr_is_pointer_or_null _ Pq)).
      sep_apply (fold_child' t1 p1 q a1' d1 g1 f1 k1 (isptr_is_pointer_or_null _ Pq)).
      set (A := p0 :: p1 :: map eptr rest).
      set (nn := Zlength rest + 2) in *.
      assert (HA : Zlength A = nn) by (unfold A, nn; list_solve).
      assert (Hnn : 2 <= nn <= 256) by (unfold nn; pose proof (Zlength_nonneg rest); lia).
      assert (FA : Forall is_pointer_or_null A).
      { unfold A. constructor; [apply isptr_is_pointer_or_null; auto|].
        constructor; [apply isptr_is_pointer_or_null; auto|].
        rewrite Forall_forall in HFr |- *. intros x Hx. apply in_map_iff in Hx.
        destruct Hx as (y & <- & Hy). destruct (HFr y Hy) as (Hp & _).
        apply isptr_is_pointer_or_null; auto. }
      rewrite (shc_init q A nn HA Hnn).
      freeze FR2 := (tree_rep t1 q p1) (tree_rep t0 q p0) (mem_mgr gv) (oom gv)
        (malloc_token Ews t_node q) (data_at Ews t_node _ q)
        (iter_sepcon dpart rest) (iter_sepcon rpart rest).
      forward_loop (EX i : Z,
        PROP (1 <= i <= nn - 1)
        LOCAL (temp _i (Vint (Int.repr i)); temp _n (Vint (Int.repr nn)); temp _pSF p; gvars gv)
        SEP (FRZL FR2; data_at sh (tarray (tptr t_node) 256) (shc q A nn i) p))
      continue: (EX i : Z,
        PROP (1 <= i < nn - 1)
        LOCAL (temp _i (Vint (Int.repr i)); temp _n (Vint (Int.repr nn)); temp _pSF p; gvars gv)
        SEP (FRZL FR2; data_at sh (tarray (tptr t_node) 256) (shc q A nn (i + 1)) p))
      break: (PROP ()
        LOCAL (temp _n (Vint (Int.repr nn)); temp _pSF p; gvars gv)
        SEP (FRZL FR2; data_at sh (tarray (tptr t_node) 256) (shc q A nn (nn - 1)) p)).
      * forward. Exists 1. entailer!.
      * Intros i. forward_if.
        -- forward.
           { entailer!. rewrite shc_znth by lia. rewrite Forall_forall in FA. apply FA.
             apply Znth_In. lia. }
           rewrite shc_znth by lia.
           forward.
           rewrite shc_step by lia.
           Exists i. entailer!.
        -- forward. assert (i = nn - 1) by lia. subst i. entailer!.
      * Intros i. forward. Exists (i + 1). entailer!.
      * forward.
        rewrite shc_end by lia.
        forward.
        thaw FR2.
        pose (vq := mkvq (Int64.add k0 k1) p0 p1).
        set (e' := (HNode t0 t1, q, vq) :: rest).
        assert (HB : q :: sublist 2 nn A = map eptr e').
        { unfold e', A. simpl map. rewrite eptr_eq. f_equal. unfold nn. list_solve. }
        rewrite HB.
        replace (Int.sub (Int.repr nn) (Int.repr 1)) with (Int.repr (nn - 1))
          by (rewrite sub_repr; auto).
        assert (Hne : Zlength (map eptr e') = nn - 1).
        { unfold e', nn. simpl map. rewrite Zlength_cons, Zlength_map. lia. }
        assert (NDe : NoDup (map eptr e')).
        { unfold e'. simpl map. rewrite eptr_eq. simpl map in H3. rewrite !eptr_eq in H3.
          inversion H3 as [|? ? _ ND1]. inversion ND1 as [|? ? _ ND2]. constructor; auto. }
        assert (OKe : Forall eok e').
        { unfold e'. constructor; auto. unfold eok, eptr. simpl. repeat split; auto.
          eauto. }
        destruct (ok_all e' (map eptr e') OKe) as [Fok2 Fpn2].
        { intros; right; auto. }
        make_func_ptr _SFComp.
        replace_SEP 0 (func_ptr' (qsort_cmp_spec Ews (lookup e') (E_ok (lookup e'))) (gv _SFComp)).
        { entailer!. apply func_ptr'_mono. apply sfcomp_sub. auto with share. }
        forward_call (sh, p, map eptr e', Ews, lookup e', E_ok (lookup e'), gv _SFComp, gv).
        { rewrite Hne. entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. reflexivity. }
        { rewrite (qsort_elems e' (map eptr e') 0)
            by (first [assumption | change (Zrepeat nullval 0) with (@nil val);
                        rewrite app_nil_r; apply Permutation_refl]).
          rewrite Hne.
          rewrite (split2_data_at_Tarray_app (nn - 1) 256 sh (tptr t_node) (map eptr e')
                     (Zrepeat nullval (256 - (nn - 1))) p)
            by (first [exact Hne | rewrite Zlength_Zrepeat by lia; lia]).
          rewrite (sf_void sh (nn - 1) (map eptr e') p).
          change (iter_sepcon dpart e') with (dpart (HNode t0 t1, q, vq) * iter_sepcon dpart rest).
          change (dpart (HNode t0 t1, q, vq)) with (data_at Ews t_node vq q). unfold vq, mkvq.
          cancel. }
        Intros a2.
        match goal with HH : Permutation (map eptr e') a2 |- _ => rename HH into Hp2 end.
        sep_apply (func_ptr'_emp (qsort_cmp_spec Ews (lookup e') (E_ok (lookup e'))) (gv _SFComp)).
        rewrite (qsort_elems e' (map eptr e') 0)
          by (first [assumption | change (Zrepeat nullval 0) with (@nil val);
                      rewrite app_nil_r; apply Permutation_refl]).
        rewrite Hne, <- sf_void.
        assert (Ha2 : Zlength a2 = nn - 1)
          by (rewrite <- Hne; symmetry; apply Permutation_Zlength; auto).
        sep_apply (join_arr sh (tptr t_node) 256 (nn - 1) a2 (Zrepeat nullval (256 - (nn - 1))) p
                     Ha2 ltac:(rewrite Zlength_Zrepeat; lia)).
        destruct (perm_reorder e' a2 Hp2) as (e2 & He2 & Pe2).
        assert (Ze2 : Zlength e2 = nn - 1)
          by (rewrite <- (Zlength_map _ _ eptr e2), He2; auto).
        Exists e2. rewrite Ze2, <- He2.
        rewrite <- (iter_sepcon_permutation dpart Pe2), <- (iter_sepcon_permutation rpart Pe2).
        change (iter_sepcon dpart e') with (dpart (HNode t0 t1, q, vq) * iter_sepcon dpart rest).
        change (iter_sepcon rpart e') with (rpart (HNode t0 t1, q, vq) * iter_sepcon rpart rest).
        change (dpart (HNode t0 t1, q, vq)) with (data_at Ews t_node vq q).
        change (rpart (HNode t0 t1, q, vq)) with (troot (HNode t0 t1) q vq).
        unfold vq, mkvq. simpl troot.
        entailer!.
        split; [apply (eok_perm e' e2 Pe2 OKe)|]. split.
        -- eapply Permutation_trans; [apply Permutation_sym, fleaves_perm, Pe2|].
           match goal with HH : Permutation (fleaves _) (nz_idx 0 l) |- _ =>
             unfold e'; unfold fleaves in HH |- *; simpl in HH |- *;
             rewrite <- app_assoc; exact HH end.
        -- apply (Permutation_NoDup Hp2 NDe).
    + assert (Hfin : 0 < 256 - Zlength e) by lia.
      sep_apply (forest_final e (256 - Zlength e) ltac:(lia) H Hfin).
      set (C := map eptr e ++ Zrepeat nullval (256 - Zlength e)).
      assert (HL : Zlength (nz_idx 0 l) <= 256) by (pose proof (nz_idx_len l 0); lia).
      assert (Hlv : Permutation (leaves (ftree e)) (nz_idx 0 l))
        by (rewrite ftree_leaves by lia; auto).
      assert (Hht : height (ftree e) <= 256).
      { pose proof (ftree_height e ltac:(lia) H) as Hh.
        rewrite (Permutation_Zlength _ _ H2) in Hh. lia. }
      assert (Hrng : forall s, In s (leaves (ftree e)) -> 0 <= s < 256).
      { intros s Hs. apply (Permutation_in s Hlv) in Hs.
        pose proof (nz_idx_range l 0) as Hr. rewrite Forall_forall in Hr. apply Hr in Hs. lia. }
      forward_call (t_enc, gv).
      { malloc_side. }
      Intros pSE.
      forward_for_simple_bound 256 (EX i : Z,
        PROP () LOCAL (temp _pSE pSE; temp _pSF p; gvars gv)
        SEP (mem_mgr gv; oom gv; malloc_token Ews t_enc pSE;
             data_at Ews t_enc (Zrepeat nullval i ++ Zrepeat Vundef (256 - i)) pSE;
             tree_rep (ftree e) nullval (Znth 0 C);
             data_at sh (tarray (tptr t_node) 256) C p)).
      * entailer!.
      * unfold t_enc. forward. entailer!. apply derives_refl'. f_equal. list_solve.
      * forward.
        forward_call (@nil frame, ftree e, Znth 0 C, pSE, Zrepeat nullval 256, gv).
        { simpl seg. rewrite iter_code_nulls. entailer!. change (parent_of []) with nullval. cancel. }
        { simpl. repeat split; auto.
          - apply (Permutation_NoDup (Permutation_sym Hlv)). apply nz_idx_nodup.
          - rewrite Forall_forall. intros s Hs. apply Hrng in Hs. apply Znth_Zrepeat. lia. }
        Intros codes.
        forward.
        Exists pSE codes C (ftree e).
        unfold enc_rep. simpl seg. entailer!.
        { intros s Hs Hnz Hc.
          assert (Hin : In s (leaves (ftree e))).
          { apply (Permutation_in s (Permutation_sym Hlv)).
            replace s with (0 + s) by lia. apply nz_idx_in; auto. lia. }
          match goal with HH : Forall (fun s => Znth s codes <> nullval) _ |- _ =>
            rewrite Forall_forall in HH; exact (HH s Hin Hc) end. }
        change (parent_of []) with nullval. auto.
Qed.
