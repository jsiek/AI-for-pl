(* Bodies of reverse_bits, new_code and build_symbol_encoder. *)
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
