(* advance (owner-approved spec changes of 2026-12-18: the parser's
   tokens exposed through cstate_ps). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Definition m76 : list byte :=
  bytes_of [85;110;116;101;114;109;105;110;97;116;101;100;32;115;116;114;105;110;103;46].
Definition m77 : list byte :=
  bytes_of [85;110;101;120;112;101;99;116;101;100;32;99;104;97;114;97;99;116;101;114;46].

(* the literals scanToken reads, taken out of lits *)
Lemma lits_scan : forall gv, lits gv |--
  (kw_lits gv * cstring Ers m76 (gv ___stringlit_76) * cstring Ers m77 (gv ___stringlit_77)) *
  (kw_lits gv * cstring Ers m76 (gv ___stringlit_76) * cstring Ers m77 (gv ___stringlit_77) -*
   lits gv).
Proof.
  intros. unfold lits, kw_lits, m76, m77. unfold lit_table. unfold bytes_of. simpl map. simpl fold_right.
  cancel. rewrite <- wand_sepcon_adjoint. cancel.
Qed.

(* the compiler chain's bound only grows *)
Lemma compilers_mono_i : forall gv U s base i i' cs p, i <= i' ->
  compilers gv U s base i cs p |-- compilers gv U s base i' cs p.
Proof.
  intros gv U s base i i' cs. induction cs as [|[[c h] [f n]] cs IH]; intros p Hi; simpl.
  - apply derives_refl.
  - Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
    Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr.
    sep_apply (IH (head_ptr (map (fun e => (fst (fst e), 0)) cs)) Hi).
    entailer!.
Qed.

(* the parser after advance: previous the old current, current the new token *)
Lemma advance_parser_in : forall gv s base pv cv i j i2 j2 line cur prev he pm tv he1 pm1,
  scanner_ok s i j line -> parser_in gv s base pv cv i j (cur, (prev, (he, pm))) ->
  j <= i2 -> tok_at gv base i2 j2 tv -> tok_typed tv ->
  tc_val tbool he1 -> tc_val tbool pm1 ->
  parser_in gv s base cv true i2 j2 (tv, (cur, (he1, pm1))).
Proof.
  intros gv s base pv cv i j i2 j2 line cur prev he pm tv he1 pm1 Hs Hp Hj Ht Htt Hh Hm.
  unfold parser_in in Hp |- *. destruct Hp as [_ [_ [Hct [_ [_ Hcv]]]]].
  split; [auto | split; [auto | split; [auto | split; [auto | split; [| auto]]]]].
  destruct cv; [| auto].
  destruct cur as [cty [cst [clen cln]]]. unfold tok_at in Hcv. unfold scanner_ok in Hs.
  destruct Hcv as [Hln [[-> [[-> ->] | [-> ->]]] | [k [-> [Hk [Hk38 [-> [-> [Hk39 _]]]]]]]]].
  - exists None. split.
    + simpl. split; [exists 38; split; [reflexivity | lia] |]. split; [auto |].
      exists 20. split; [reflexivity | split; [lia |]]. unfold lit_tok. tauto.
    + intros off l E; discriminate.
  - exists None. split.
    + simpl. split; [exists 38; split; [reflexivity | lia] |]. split; [auto |].
      exists 21. split; [reflexivity | split; [lia |]]. unfold lit_tok. tauto.
    + intros off l E; discriminate.
  - exists (Some i). split.
    + simpl. split; [exists k; split; [reflexivity | lia] |]. split; [auto |].
      exists (j - i). split; [reflexivity | split; [lia | split; [reflexivity | lia]]].
    + intros off l E Hl Hlr. inv E. unfold tok_len in Hl. simpl in Hl.
      apply (f_equal (fun v => match v with Vint x => Int.signed x | _ => 0 end)) in Hl.
      cbv beta iota in Hl. rewrite !Int.signed_repr in Hl by rep_lia. subst l.
      split; [lia |]. intros Hn. assert (k <> 39) by (intro; subst; apply Hn; reflexivity). lia.
Qed.

Lemma tok_at_typed : forall gv base i j tv, tok_at gv base i j tv -> isptr base ->
  (forall id s', In (id, s') lit_table -> isptr (gv id)) -> tok_typed tv.
Proof.
  intros gv base i j [ty [st [len ln]]] Ht Hb Hl. unfold tok_at in Ht. unfold tok_typed.
  destruct Ht as [Hln [[-> [[-> ->] | [-> ->]]] | [k [-> [_ [_ [-> [-> _]]]]]]]].
  - split; [simpl; auto |]. split; [| split; [simpl; auto | auto]].
    assert (Hp : isptr (gv ___stringlit_76))
      by (apply (Hl _ m76); vm_compute; repeat (first [left; reflexivity | right])).
    destruct (gv ___stringlit_76); try contradiction; simpl; auto.
  - split; [simpl; auto |]. split; [| split; [simpl; auto | auto]].
    assert (Hp : isptr (gv ___stringlit_77))
      by (apply (Hl _ m77); vm_compute; repeat (first [left; reflexivity | right])).
    destruct (gv ___stringlit_77); try contradiction; simpl; auto.
  - split; [simpl; auto |]. split; [| split; [simpl; auto | auto]].
    destruct base; try contradiction; simpl; auto.
Qed.

Lemma prev_fold : forall (v : reptype tToken) p,
  data_at Ews tToken v (field_address tParser (DOT _previous) p) |--
  field_at Ews tParser (DOT _previous) v p.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma vint_inj : forall a b, repable_signed a -> repable_signed b -> vint a = vint b -> a = b.
Proof.
  intros a b Ha Hb E.
  apply (f_equal (fun v => match v with Vint x => Int.signed x | _ => 0 end)) in E.
  cbv beta iota in E. rewrite !Int.signed_repr in E by rep_lia. exact E.
Qed.

Lemma cur_eq : forall (v : reptype tToken) p,
  field_at Ews tParser (DOT _current) v p =
  data_at Ews tToken v (field_address tParser (DOT _current) p).
Proof. intros. rewrite field_at_data_at. reflexivity. Qed.

Lemma parser_fold_cur : forall (cur prev : @reptype CompSpecs tToken) (he pm p : val),
  data_at Ews tToken cur (field_address tParser (DOT _current) p) *
  field_at Ews tParser (DOT _previous) prev p *
  field_at Ews tParser (DOT _hadError) he p * field_at Ews tParser (DOT _panicMode) pm p *
  spacer Ews 50 56 p |-- data_at Ews tParser (parv cur prev he pm) p.
Proof. intros. unfold parv. rewrite (parser_split true). simpl. cancel. Qed.

Lemma vmw_fold_l : forall gv U L js t stk,
  vm_state gv U L js t stk * lits gv * stdio gv * mem_mgr gv |-- vmw gv U L js t stk.
Proof. intros. unfold vmw. cancel. Qed.

Ltac fold_parser :=
  match goal with |- context [data_at Ews tToken ?v (field_address tParser (DOT _current) ?p)] =>
  match goal with |- context [field_at Ews tParser (DOT _previous) ?pr p] =>
  match goal with |- context [field_at Ews tParser (DOT _hadError) ?h p] =>
  match goal with |- context [field_at Ews tParser (DOT _panicMode) ?m p] =>
    sep_apply (parser_fold_cur v pr h m p); unfold parv end end end end.

Lemma body_advance : semax_body Vprog Gprog f_advance advance_spec.
Proof.
  start_function.
  unfold cstate_ps. Intros j line t stk.
  assert (Eps : exists (cur prev : @reptype CompSpecs tToken) (he pm : val),
            ps = parv cur prev he pm)
    by (destruct ps as [c0 [p0 [h0 m0]]]; exists c0, p0, h0, m0; reflexivity).
  destruct Eps as [cur [prev [he [pm ->]]]]. unfold parv in *.
  match goal with Hp : parser_in _ _ _ _ _ _ _ _ |- _ =>
    assert (Hp' := Hp); unfold parser_in in Hp';
    destruct Hp' as [Hhe [Hpm [Htc [Htp _]]]] end.
  assert_PROP (isptr base) as Hb.
  { unfold cstring. Intros.
    sep_apply (data_at_local_facts sh (tarray tschar (Zlength s + 1))). Intros.
    match goal with H : field_compatible _ _ base |- _ => destruct H end.
    entailer!. }
  assert_PROP (forall id s', In (id, s') lit_table -> isptr (gv id)) as Hlits
    by (sep_apply vmw_lits_isptr; entailer!).
  assert_PROP (field_compatible tParser [] (gv _parser)) as Hfp by entailer!.
  rewrite (parser_split true _ _ _ _ (gv _parser)). simpl.
  rewrite (field_at_data_at Ews tParser (DOT _previous)). simpl nested_field_type.
  sep_apply (data_at_data_at_ Ews tToken prev).
  forward_call (Ews, field_address tParser (DOT _previous) (gv _parser),
                field_address tParser (DOT _current) (gv _parser), cur).
  { entailer!. simpl. unfold field_address.
    rewrite !if_true by auto with field_compatible. auto. }
  sep_apply (prev_fold cur (gv _parser)).
  pose (INV := (EX i1 : Z, EX j1 : Z, EX line1 : Z, EX tv : reptype tToken,
      EX he1 : val, EX pm1 : val, EX t1 : Z, EX stk1 : list (reptype tValue),
     PROP (scanner_ok s i1 j1 line1; i <= i1; j <= j1; tok_typed tv;
           tc_val tbool he1; tc_val tbool pm1)
     LOCAL (gvars gv)
     SEP (data_at Ews tToken tv (field_address tParser [StructField _current] (gv _parser));
          @field_at CompSpecs Ews tParser (DOT _previous) cur (gv _parser);
          @field_at CompSpecs Ews tParser (DOT _hadError) he1 (gv _parser);
          @field_at CompSpecs Ews tParser (DOT _panicMode) pm1 (gv _parser);
          spacer Ews 50 56 (gv _parser);
          scanner_at gv base i1 j1 line1; cstring sh s base;
          data_at Ews (tptr tCompiler) (cur_ptr cs) (gv _current);
          compilers gv U s base i1 cs (cur_ptr cs);
          data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass);
          classes ccs (cls_ptr ccs);
          data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules);
          vmw gv U (fns cs ++ L) [] t1 stk1)) : environ -> mpred).
  pose (BRK := (EX i1 : Z, EX j1 : Z, EX line1 : Z, EX tv : reptype tToken,
      EX he1 : val, EX pm1 : val, EX t1 : Z, EX stk1 : list (reptype tValue),
     PROP (scanner_ok s i1 j1 line1; i <= i1; j <= i1; tok_at gv base i1 j1 tv; tok_typed tv;
           tc_val tbool he1; tc_val tbool pm1)
     LOCAL (gvars gv)
     SEP (data_at Ews tToken tv (field_address tParser [StructField _current] (gv _parser));
          @field_at CompSpecs Ews tParser (DOT _previous) cur (gv _parser);
          @field_at CompSpecs Ews tParser (DOT _hadError) he1 (gv _parser);
          @field_at CompSpecs Ews tParser (DOT _panicMode) pm1 (gv _parser);
          spacer Ews 50 56 (gv _parser);
          scanner_at gv base i1 j1 line1; cstring sh s base;
          data_at Ews (tptr tCompiler) (cur_ptr cs) (gv _current);
          compilers gv U s base i1 cs (cur_ptr cs);
          data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass);
          classes ccs (cls_ptr ccs);
          data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules);
          vmw gv U (fns cs ++ L) [] t1 stk1)) : environ -> mpred).
  forward_loop INV break: BRK; subst INV BRK.
  { Exists i j line cur he pm t stk. entailer!. }
  { Intros i1 j1 line1 tv he1 pm1 t1 stk1.
    unfold vmw. Intros.
    replace_SEP 13 ((kw_lits gv * cstring Ers m76 (gv ___stringlit_76) * cstring Ers m77 (gv ___stringlit_77)) *
      (kw_lits gv * cstring Ers m76 (gv ___stringlit_76) * cstring Ers m77 (gv ___stringlit_77) -* lits gv)).
    { go_lower. apply lits_scan. }
    Intros.
    sep_apply (data_at_data_at_ Ews tToken tv).
    forward_call (gv, sh, s, base, i1, j1, line1,
                  field_address tParser [StructField _current] (gv _parser), Ers, m76, Ers, m77).
    { entailer!. simpl. unfold field_address.
      rewrite !if_true by auto with field_compatible. auto. }
    all: try solve [repeat split; auto; try apply readable_Ers;
      try (match goal with |- Zlength _ <= _ => unfold m76, m77, bytes_of; rewrite Zlength_map; cbv; discriminate end)].
    Intros vr. destruct vr as [[[i2 j2] line2] tv2]. cbn [fst snd] in *.
    match goal with H : m76 = _ -> m77 = _ -> tok_at _ _ _ _ _ |- _ =>
      specialize (H eq_refl eq_refl) end.
    sep_apply (modus_ponens_wand (kw_lits gv * cstring Ers m76 (gv ___stringlit_76) *
                                  cstring Ers m77 (gv ___stringlit_77)) (lits gv)).
    assert (Htv2 : tok_typed tv2) by (eapply tok_at_typed; eauto).
    assert (Hi12 : i1 <= i2) by (unfold scanner_ok in *; lia).
    sep_apply (compilers_mono_i gv U s base i1 i2 cs (cur_ptr cs) Hi12).
    destruct tv2 as [ty2 [st2 [len2 ln2]]].
    assert (Hty2 : exists k, ty2 = vint k /\ 0 <= k < 40).
    { match goal with H : tok_at _ _ _ _ _ |- _ => unfold tok_at in H;
        destruct H as [_ [[-> _] | [k [-> [Hk _]]]]] end;
      [exists 38; split; [reflexivity | lia] | exists k; split; [reflexivity | lia]]. }
    destruct Hty2 as [k [-> Hk]].
    rewrite <- cur_eq.
    forward.
    rewrite cur_eq.
    forward_if.
    - forward.
      Exists i2 j2 line2 (vint k, (st2, (len2, ln2))) he1 pm1 t1 stk1.
      unfold vmw. entailer!.
    - assert (k = 38).
      { destruct (zeq k 38) as [| Hn]; [auto |]. exfalso.
        lia. }
      subst k.
      assert (Hst : st2 = gv ___stringlit_76 /\ len2 = vint 20 \/ st2 = gv ___stringlit_77 /\ len2 = vint 21).
      { match goal with H : tok_at _ _ _ _ _ |- _ => unfold tok_at in H;
          destruct H as [_ [[_ Hs2] | [k' [Ek [Hk1 [Hk2 _]]]]]] end; [exact Hs2 |].
        exfalso. apply vint_inj in Ek; rep_lia. }
      assert (Hst_ptr : isptr st2).
      { destruct Hst as [[-> _] | [-> _]]; [apply (Hlits _ m76) | apply (Hlits _ m77)];
          vm_compute; repeat (first [left; reflexivity | right]). }
      rewrite <- cur_eq.
      forward.
      all: try solve [entailer!; destruct st2; try contradiction; simpl; auto].
      rewrite cur_eq.
      assert (Hpi2 : parser_in gv s base cv true i2 j2 (vint 38, (st2, (len2, ln2)), (cur, (he1, pm1)))).
      { eapply (advance_parser_in gv s base pv cv i j i2 j2 line cur prev he pm); eauto.
        all: lia. }
      fold_parser.
      sep_apply (vmw_fold_l gv U (fns cs ++ L) [] t1 stk1).
      match goal with |- context [data_at Ews tParser ?ps (gv _parser)] =>
        sep_apply (cstate_ps_fold gv U sh s base cs ccs L cv true i2 j2 line2 ps t1 stk1) end; auto.
      destruct Hst as [[Est _] | [Est _]]; subst st2.
      + match goal with |- context [cstate_ps _ _ _ _ _ _ _ _ _ _ _ ?ps] =>
          forward_call (gv, U, sh, s, base, cs, ccs, L, cv, i2, gv ___stringlit_76, m76, ps) end.
        { exists ___stringlit_76. split; [vm_compute; repeat (first [left; reflexivity | right]) | auto]. }
        Intros vr. destruct vr as [he2 pm2]. cbn [fst snd] in *.
        unfold cstate_ps. Intros j3 line3 t3 stk3. cbn [fst snd] in *.
        rewrite (parser_split true _ _ _ _ (gv _parser)).
        match goal with H : parser_in _ _ _ _ _ _ _ (_, (_, (?h, _))) |- _ => constr_eq h he2;
          assert (Hf := H); unfold parser_in in Hf; destruct Hf as [Hhe2 [Hpm2 _]] end.
        Exists i2 j3 line3 (vint 38, (gv ___stringlit_76, (len2, ln2))) he2 pm2 t3 stk3.
        entailer!. unfold scanner_ok in *. lia.
      + match goal with |- context [cstate_ps _ _ _ _ _ _ _ _ _ _ _ ?ps] =>
          forward_call (gv, U, sh, s, base, cs, ccs, L, cv, i2, gv ___stringlit_77, m77, ps) end.
        { exists ___stringlit_77. split; [vm_compute; repeat (first [left; reflexivity | right]) | auto]. }
        Intros vr. destruct vr as [he2 pm2]. cbn [fst snd] in *.
        unfold cstate_ps. Intros j3 line3 t3 stk3. cbn [fst snd] in *.
        rewrite (parser_split true _ _ _ _ (gv _parser)).
        match goal with H : parser_in _ _ _ _ _ _ _ (_, (_, (?h, _))) |- _ => constr_eq h he2;
          assert (Hf := H); unfold parser_in in Hf; destruct Hf as [Hhe2 [Hpm2 _]] end.
        Exists i2 j3 line3 (vint 38, (gv ___stringlit_77, (len2, ln2))) he2 pm2 t3 stk3.
        entailer!. unfold scanner_ok in *. lia. }
  Intros i1 j1 line1 tv he1 pm1 t1 stk1.
  fold_parser.
  assert (Hpi : parser_in gv s base cv true i1 j1 (tv, (cur, (he1, pm1)))).
  { eapply (advance_parser_in gv s base pv cv i j i1 j1 line cur prev he pm); eauto. all: lia. }
  match goal with |- context [data_at Ews tParser ?ps (gv _parser)] =>
    sep_apply (cstate_ps_fold gv U sh s base cs ccs L cv true i1 j1 line1 ps t1 stk1) end; auto.
  match goal with |- context [cstate_ps _ _ _ _ _ _ _ _ _ _ _ ?ps] => Exists i1 ps end.
  entailer!.
  intros k Hk40 Hk Hk38 Hk39.
      match goal with H : parser_in _ _ _ _ _ _ _ (?c, _) |- _ => constr_eq c cur;
        unfold parser_in in H; destruct H as [_ [_ [_ [_ [_ Hc]]]]] end.
      destruct cur as [cty [cst [clen cln]]]. unfold tok_at in Hc. cbv beta iota in Hc.
      unfold tok_type in Hk. simpl in Hk.
      destruct Hc as [_ [[E _] | [k' [E [Hk' [_ [_ [_ [Hn _]]]]]]]]]; subst cty.
      * exfalso. apply Hk38. symmetry. apply vint_inj; [rep_lia | rep_lia | exact Hk].
      * assert (k' = k) by (apply vint_inj; [rep_lia | rep_lia | exact Hk]). subst k'.
        specialize (Hn Hk39). lia.
Qed.
