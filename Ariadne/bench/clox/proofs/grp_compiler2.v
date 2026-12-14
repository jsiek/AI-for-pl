(* Proofs of the compiler group, continued from grp_compiler.v (split
   for the build's time limit): errorAt, endCompiler, compile, method,
   addUpvalue, addLocal. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* ---------- errorAt ---------- *)

Lemma text_at : forall sh s base off l, 0 <= off -> 0 <= l -> off + l <= Zlength s ->
  cstring sh s base |-- EX v : list val, !! (Zlength v = l) &&
    (data_at sh (tarray tuchar l) v (offset_val off base) *
     (data_at sh (tarray tuchar l) v (offset_val off base) -* cstring sh s base)).
Proof.
  intros sh s base off l H1 H2 H3.
  assert_PROP (~ In Byte.zero s /\ field_compatible (tarray tschar (Zlength s + 1)) [] base) as F
    by (sep_apply cstring_facts; entailer!).
  destruct F as [Fz Ffc].
  sep_apply (cstring_suffix_split sh s base off ltac:(lia)).
  assert (HZ : Zlength (sublist off (Zlength s) s) = Zlength s - off) by list_solve.
  assert_PROP (~ In Byte.zero (sublist off (Zlength s) s) /\
     field_compatible (tarray tschar (Zlength (sublist off (Zlength s) s) + 1)) [] (offset_val off base)) as G
    by (sep_apply (cstring_facts sh (sublist off (Zlength s) s)); entailer!).
  destruct G as [Gz Gfc].
  sep_apply (cstring_suffix_split sh (sublist off (Zlength s) s) (offset_val off base) l ltac:(lia)).
  rewrite data_at_tarray_tschar_tuchar.
  Exists (map Vubyte (sublist 0 l (sublist off (Zlength s) s))).
  apply andp_right; [apply prop_right; list_solve |].
  cancel.
  rewrite <- wand_sepcon_adjoint.
  rewrite <- data_at_tarray_tschar_tuchar.
  sep_apply (cstring_suffix_join sh (sublist off (Zlength s) s) (offset_val off base) l
               ltac:(lia) Gz Gfc).
  sep_apply (cstring_suffix_join sh s base off ltac:(lia) Fz Ffc).
  cancel.
Qed.

Lemma text_whole : forall sh s p l, Zlength s = l ->
  cstring sh s p |-- EX v : list val, !! (Zlength v = l) &&
    (data_at sh (tarray tuchar l) v p *
     (data_at sh (tarray tuchar l) v p -* cstring sh s p)).
Proof.
  intros.
  assert_PROP (isptr p) as Pp by (unfold cstring; entailer!).
  pose proof (Zlength_nonneg s).
  assert (E := text_at sh s p 0 l ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite (isptr_offset_val_zero p Pp) in E. exact E.
Qed.

(* the token errorAt reports: its type, line, and (unless EOF or an
   error token) text in the source or a literal *)
Definition tok_ok (gv : globals) (s : list byte) (base : val) (t : reptype tToken) : Prop :=
  match t with (ty, (st, (len, ln))) =>
   (exists k, ty = vint k /\ 0 <= k < 40) /\ (exists x, ln = Vint x) /\
   (ty <> vint 38 -> ty <> vint 39 -> exists l, len = vint l /\ 0 <= l /\
      ((exists off, st = offset_val off base /\ 0 <= off /\ off + l <= Zlength s) \/ lit_tok gv st l))
  end.

Lemma tok_ok_cur : forall gv s base i j line t, scanner_ok s i j line -> tok_at gv base i j t ->
  tok_ok gv s base t.
Proof.
  intros gv s base i j line [ty [st [len ln]]] Hs Ht. unfold tok_at in Ht. unfold tok_ok.
  destruct Ht as [Hln Ht]. destruct ln; try contradiction.
  unfold scanner_ok in Hs.
  destruct Ht as [[-> _] | [k [-> [Hk [Hk38 [-> [-> _]]]]]]].
  - split; [exists 38; split; [reflexivity | lia] |]. split; [eauto |].
    intros H _; contradiction.
  - split; [exists k; split; [reflexivity | lia] |]. split; [eauto |].
    intros _ _. exists (j - i). split; [reflexivity |]. split; [lia |].
    left. exists i. split; [reflexivity | lia].
Qed.

Lemma tok_ok_prev : forall gv s base t o, tok_src gv s base t o -> tok_ok gv s base t.
Proof.
  intros gv s base [ty [st [len ln]]] o Ht. unfold tok_src in Ht. unfold tok_ok.
  destruct Ht as [[k [-> Hk]] [Hln [l [-> [Hl Ho]]]]].
  destruct ln; try contradiction.
  split; [exists k; split; [reflexivity | lia] |]. split; [eauto |].
  intros _ _. exists l. split; [reflexivity |]. split; [lia |].
  destruct o as [off|].
  - left. exists off. tauto.
  - right. auto.
Qed.

Ltac sep_index R x :=
  match R with
  | x :: _ => constr:(O)
  | _ :: ?R' => let n := sep_index R' x in constr:(S n)
  end.

(* replace the SEP item x by the right side of the entailment lemma E *)
Ltac sep_rw x E :=
  match goal with |- semax _ (PROPx _ (LOCALx _ (SEPx ?R))) _ _ =>
    let n := sep_index R x in
    let z := eval compute in (Z.of_nat n) in
    match type of E with _ |-- ?y => replace_SEP z y; [ go_lower; apply E | Intros ] end
  end.

Lemma parser_in_flags : forall gv s base pv cv i j cur prev he pm,
  parser_in gv s base pv cv i j (cur, (prev, (he, pm))) ->
  parser_in gv s base pv cv i j (cur, (prev, (Vint Int.one, Vint Int.one))).
Proof.
  unfold parser_in. intros. destruct H as [_ [_ R]].
  split; [hnf; auto | split; [hnf; auto | exact R]].
Qed.

Ltac ea_lit_in := vm_compute; repeat (first [left; reflexivity | right]).

(* fputs(literal id, stderr), lits exposed *)
Ltac ea_puts gv id :=
  let Hin := fresh "Hin" in
  assert (Hin : In (id, lit_of id) lit_table) by ea_lit_in;
  sep_rw (lits gv) (lits_focus gv id (lit_of id) Hin);
  forward;
  forward_call (Ers, gv id, lit_of id, gv ___stderr_FILE, false, gv);
  [ rewrite prop_true_andp by (right; right; reflexivity); cancel | ];
  try (let r := fresh "r" in Intros r);
  sep_apply (modus_ponens_wand (cstring Ers (lit_of id) (gv id)) (lits gv)).


Ltac keep_post :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
  match Q with context [temp _token ?tp] =>
  match Q with context [temp _message ?m] =>
  match Q with context [gvars ?gv] =>
    forward_if (PROPx P (LOCALx [temp _token tp; temp _message m; gvars gv] (SEPx R)))
  end end end end.

Lemma parser_split : forall (which : bool) (cur prev : reptype tToken) (he pm p : val),
  data_at Ews tParser ((cur, (prev, (he, pm))) : reptype tParser) p =
  data_at Ews tToken (if which then cur else prev)
    (field_address tParser (if which then [StructField _current] else [StructField _previous]) p) *
  (if which then field_at Ews tParser (DOT _previous) prev p
   else field_at Ews tParser (DOT _current) cur p) *
  field_at Ews tParser (DOT _hadError) he p * field_at Ews tParser (DOT _panicMode) pm p *
  spacer Ews 50 56 p.
Proof.
  intros. unfold_data_at (data_at _ tParser _ _).
  destruct which.
  - rewrite (field_at_data_at Ews tParser (DOT _current)).
    change (nested_field_type tParser (DOT _current)) with tToken.
    apply pred_ext; cancel.
  - rewrite (field_at_data_at Ews tParser (DOT _previous)).
    change (nested_field_type tParser (DOT _previous)) with tToken.
    apply pred_ext; cancel.
Qed.

Lemma lit_tok_info : forall gv st l, lit_tok gv st l ->
  exists id bs, In (id, bs) lit_table /\ st = gv id /\ Zlength bs = l.
Proof.
  intros. unfold lit_tok in H.
  destruct H as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]];
  [ exists ___stringlit_11, (lit_of ___stringlit_11) | exists ___stringlit_12, (lit_of ___stringlit_12)
  | exists ___stringlit_25, (lit_of ___stringlit_25) | exists ___stringlit_76, (lit_of ___stringlit_76)
  | exists ___stringlit_77, (lit_of ___stringlit_77) ];
  (split; [ea_lit_in | split; [reflexivity | vm_compute; reflexivity]]).
Qed.

Lemma tok_ok_which : forall gv s base pv cv i j line cur prev he pm (which : bool),
  scanner_ok s i j line -> parser_in gv s base pv cv i j (cur, (prev, (he, pm))) ->
  (if which then cv = true else pv = true) ->
  tok_ok gv s base (if which then cur else prev).
Proof.
  intros. unfold parser_in in H0. destruct H0 as [_ [_ [_ [_ [Hp Hc]]]]].
  destruct which; subst.
  - eapply tok_ok_cur; eauto.
  - destruct Hp as [o [Ho _]]. eapply tok_ok_prev; eauto.
Qed.

(* the token's two cases (current / previous) share one proof *)
Lemma body_errorAt : semax_body Vprog Gprog f_errorAt errorAt_spec.
Proof.
  start_function.
  destruct H as [id0 [Hin0 Hm]].
  open_cstate.
  forward.
  keep_post.
  { forward. close_cstate. entailer!. }
  { forward. entailer!. }
  forward.
  unfold vmw, stdio. Intros.
  match goal with Hs : scanner_ok _ _ _ _, Hp : parser_in _ _ _ _ _ _ _ _ |- _ =>
    assert (Htok := tok_ok_which _ _ _ _ _ _ _ _ _ _ _ _ which Hs Hp H0) end.
  rewrite (parser_split which).
  remember (field_address tParser (if which then [StructField _current] else [StructField _previous])
              (gv _parser)) as tp eqn:Etp.
  assert (Etp2 : (fun _ : unit => tp = field_address tParser
     (if which then [StructField _current] else [StructField _previous]) (gv _parser)) tt) by exact Etp.
  clear Etp.
  assert (exists ty p len ln : val,
    ((if which then (cty, (cst, (clen, cln))) else (pty, (pst, (plen, pln)))) : reptype tToken)
      = ((ty, (p, (len, ln))) : reptype tToken))
    as [ty [p [len [ln Etv]]]] by (destruct which; eauto).
  assert (Htok' : tok_ok gv s base (ty, (p, (len, ln)))) by (rewrite <- Etv; exact Htok).
  clear Htok. rename Htok' into Htok.
  match goal with |- context [data_at Ews tToken ?T _] =>
    replace T with ((ty, (p, (len, ln))) : reptype tToken) by (symmetry; exact Etv) end.
  assert (Etv2 : (fun _ : unit =>
    ((if which then (cty, (cst, (clen, cln))) else (pty, (pst, (plen, pln)))) : reptype tToken)
      = ((ty, (p, (len, ln))) : reptype tToken)) tt)
    by exact Etv.
  clear Etv.
  destruct Htok as [[k [-> Hk]] [[x ->] Htxt]].
  ea_puts gv ___stringlit_1.
  forward.
  assert_PROP (field_compatible tToken [] tp) as FCt by entailer!.
  forward.
  forward_call (gv, gv ___stderr_FILE, Int.signed x).
  { entailer!. simpl. rewrite Int.repr_signed. reflexivity. }
  { right; right; reflexivity. }
  ea_puts gv ___stringlit_2.
  forward.
  keep_post.
  { ea_puts gv ___stringlit_5. entailer!. }
  { forward. keep_post.
    { forward. entailer!. }
    { assert (Hk38 : k <> 38) by (intro; subst; dead_br).
      assert (Hk39 : k <> 39) by (intro; subst; dead_br).
      destruct (Htxt ltac:(intro Hc'; apply Hk38; apply repr_inj_signed; [rep_lia | rep_lia | congruence])
                     ltac:(intro Hc'; apply Hk39; apply repr_inj_signed; [rep_lia | rep_lia | congruence]))
        as [l [-> [Hl Hsrc]]].
      ea_puts gv ___stringlit_3.
      match goal with Hs : scanner_ok _ _ _ _ |- _ => assert (Hs' := Hs); unfold scanner_ok in Hs' end.
      destruct Hsrc as [[off [-> [Hoff Hle]]] | Hlit].
      - sep_rw (cstring sh s base) (text_at sh s base off l Hoff Hl Hle).
        Intros v.
        forward. forward. forward.
        forward_call (sh, offset_val off base, 1, l, v, gv ___stderr_FILE, false, gv).
        { rewrite ?Z.mul_1_l. rewrite prop_true_andp by (right; right; reflexivity). cancel. }
        Intros vr. rewrite ?Z.mul_1_l.
        sep_apply (modus_ponens_wand (data_at sh (tarray tuchar l) v (offset_val off base)) (cstring sh s base)).
        ea_puts gv ___stringlit_4.
        entailer!.
      - assert (Hl21 : l <= 21) by
          (unfold lit_tok in Hlit; destruct Hlit as [[_ ->]|[[_ ->]|[[_ ->]|[[_ ->]|[_ ->]]]]]; lia).
        destruct (lit_tok_info _ _ _ Hlit) as [id [bs [Hinl [Hst Hlen]]]].
        assert (HL := lits_focus gv id bs Hinl). rewrite <- Hst in HL.
        sep_rw (lits gv) HL.
        sep_rw (cstring Ers bs p) (text_whole Ers bs p l Hlen).
        Intros v.
        forward. forward. forward.
        forward_call (Ers, p, 1, l, v, gv ___stderr_FILE, false, gv).
        { rewrite ?Z.mul_1_l. rewrite prop_true_andp by (right; right; reflexivity). cancel. }
        Intros vr. rewrite ?Z.mul_1_l.
        sep_apply (modus_ponens_wand (data_at Ers (tarray tuchar l) v p) (cstring Ers bs p)).
        sep_apply (modus_ponens_wand (cstring Ers bs p) (lits gv)).
        ea_puts gv ___stringlit_4.
        entailer!. } }
  ea_puts gv ___stringlit_6.
  assert (HL := lits_focus gv id0 ms Hin0). rewrite <- Hm in HL.
  sep_rw (lits gv) HL.
  forward.
  forward_call (Ers, m, ms, gv ___stderr_FILE, false, gv).
  { rewrite prop_true_andp by (right; right; reflexivity). cancel. }
  try (let r := fresh "r" in Intros r).
  sep_apply (modus_ponens_wand (cstring Ers ms m) (lits gv)).
  ea_puts gv ___stringlit_7.
  forward.
  simpl in Etp2. subst tp. simpl in Etv2.
  unfold cstate, vmw, stdio.
  Exists j line ((cty, (cst, (clen, cln))), ((pty, (pst, (plen, pln))), (Vint Int.one, Vint Int.one))) t stk.
  entailer!.
  { eapply parser_in_flags; eauto. }
  rewrite (parser_split which).
  match goal with |- _ |-- ?RHS => match RHS with context [data_at Ews tToken ?T _] =>
    replace T with ((vint k, (p, (len, Vint x))) : reptype tToken) by (symmetry; exact Etv2) end end.
  cancel.
Qed.


(* ===================== endCompiler, compile, method ===================== *)

Local Open Scope logic.

(* ---------- lending: the order of the lent list does not matter ---------- *)

Lemma objlist_l_ext : forall gv U A B l, (forall q, In q A <-> In q B) ->
  objlist_l gv U A l = objlist_l gv U B l.
Proof.
  intros gv U A B l H. induction l as [|[q k] l IH]; [reflexivity|].
  cbn [objlist_l]. rewrite IH. f_equal.
  destruct (in_dec Val.eq q A) as [Ha|Ha]; destruct (in_dec Val.eq q B) as [Hb|Hb]; auto;
    exfalso; [apply Hb, H, Ha | apply Ha, H, Hb].
Qed.

Lemma Forall_perm' {A} (P : A -> Prop) : forall l1 l2, Forall P l1 -> Permutation l1 l2 -> Forall P l2.
Proof.
  intros l1 l2 H HP. rewrite Forall_forall in *. intros x Hx.
  apply H. apply (Permutation_in _ (Permutation_sym HP)); auto.
Qed.

Lemma vmw_perm :forall gv U L1 L2 js t stk, Permutation L1 L2 ->
  vmw gv U L1 js t stk |-- vmw gv U L2 js t stk.
Proof.
  intros gv U L1 L2 js t stk HP. unfold vmw.
  apply sepcon_derives; [|apply derives_refl]. apply sepcon_derives; [|apply derives_refl].
  apply sepcon_derives; [|apply derives_refl].
  unfold vm_state. Intros frs gl st ini os. Exists frs gl st ini os.
  rewrite (objlist_l_ext gv U (L1 ++ map fst os) (L2 ++ map fst os) U).
  2: { intros q. rewrite !in_app_iff. split; intros [Hq|Hq]; auto; left;
       [apply (Permutation_in _ HP) | apply (Permutation_in _ (Permutation_sym HP))]; auto. }
  match goal with H : _ /\ _ |- _ => decompose [and] H end.
  assert (lent_ok U L2).
  { match goal with H : lent_ok _ _ |- _ => destruct H as [Hn Hf] end.
    split; [eapply Permutation_NoDup; eauto | eapply Forall_perm'; eauto]. }
  assert (Forall (fun q : val => ~ In q (map fst os)) L2) by (eapply Forall_perm'; eauto).
  entailer!.
Qed.

(* ---------- endCompiler ---------- *)

Lemma compilers_ptr : forall gv U s base i cs,
  compilers gv U s base i cs (cur_ptr cs) |--
  !! is_pointer_or_null (cur_ptr cs) && compilers gv U s base i cs (cur_ptr cs).
Proof.
  intros. apply andp_right; [|apply derives_refl].
  destruct cs as [|[c' [f' n']] cs']; unfold cur_ptr; simpl head_ptr; simpl compilers.
  - entailer!.
  - Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
    entailer!.
Qed.

Lemma body_endCompiler : semax_body Vprog Gprog f_endCompiler endCompiler_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, c, f, n, cs, ccs, L, i).
  Intros n'.
  sep_apply cstate_open1.
  Intros j line ps t stk ty locs lc ups sd. Intros ar uc nm bs ls cap code lines vals vcap varr.
  unfold cpieces. Intros.
  forward. forward. { unfold fun_node. entailer!. } forward.
  sep_apply (compilers_ptr gv U s base i cs). Intros.
  forward. forward. forward.
  Exists ar uc nm bs ls cap code lines vals vcap varr.
  Exists (cur_ptr cs) ty locs lc ups sd.
  unfold chead_ok in *.
  entailer!.
  { match goal with H : _ /\ _ /\ _ |- _ => decompose [and] H end. auto. }
  sep_apply (vmw_perm gv U (f :: fns cs ++ L) (fns cs ++ f :: L) [] t stk).
  { apply Permutation_middle. }
  sep_apply (cstate_fold gv U sh s base cs ccs (f :: L) true true i j line ps t stk); auto.
Qed.

(* ---------- compile ---------- *)

Lemma cstringn_cstring : forall sh s n p,
  cstringn sh s n p |-- cstring sh s p * (cstring sh s p -* cstringn sh s n p).
Proof.
  intros. assert_PROP (isptr p /\ Zlength s + 1 <= n <= Ptrofs.max_unsigned) as Hn
    by (sep_apply cstringn_local_facts; entailer!).
  unfold cstringn, cstring. Intros.
  assert_PROP (field_compatible (tarray tschar n) [] p) by entailer!.
  rewrite (split2_data_at_Tarray_app (Zlength s + 1) n sh tschar
    (map Vbyte (s ++ [Byte.zero])) (Zrepeat Vundef (n - (Zlength s + 1)))) by list_solve.
  entailer!.
  rewrite <- wand_sepcon_adjoint. entailer!.
Qed.

Lemma cstate_init : forall gv U sh s base ps t stk,
  readable_share sh -> Zlength s < Int.max_signed ->
  parser_in gv s base false false 0 0 ps ->
  data_at Ews tParser ps (gv _parser) * scanner_at gv base 0 0 1 * cstring sh s base *
  data_at Ews (tptr tCompiler) nullval (gv _current) *
  data_at Ews (tptr tClassCompiler) nullval (gv _currentClass) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) * vmw gv U [] [] t stk
  |-- cstate gv U sh s base [] [] [] false false 0.
Proof.
  intros gv U sh s base ps t stk Hsh Hs Hp.
  assert (Hso : scanner_ok s 0 0 1) by (unfold scanner_ok; pose proof (Zlength_nonneg s); lia).
  unfold cstate. Exists 0 1 ps t stk.
  simpl compilers. simpl classes. unfold cur_ptr, cls_ptr. simpl head_ptr. simpl fns.
  entailer!.
Qed.

Lemma vmw_return : forall gv U f js t stk ar uc nm bs ls cap code lines vals vcap varr,
  In (f, 3) U ->
  vmw gv U [f] js t stk * fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr
  |-- vmw gv U [] js t stk.
Proof.
  intros. unfold vmw, vm_state. Intros frs gl st ini os. Exists frs gl st ini os.
  match goal with H : _ /\ _ |- _ => decompose [and] H end.
  match goal with H : Forall (fun q => ~ In q (map fst os)) [f] |- _ =>
    inv H end.
  match goal with H : U_ok U |- _ => assert (Hnd := proj1 H) end.
  simpl app.
  rewrite (objlist_l_lend gv U (map fst os) U f 3) by auto.
  unfold node, fun_node. simpl obj_type. simpl obj_body.
  Exists ar uc nm bs ls cap code lines vals vcap varr.
  entailer!.
  split; constructor.
Qed.

Lemma world_close : forall gv U (ps : reptype tParser) t stk,
  (match ps with (cur, (prev, (he, pm))) =>
     tok_typed cur /\ tok_typed prev /\ tc_val tbool he /\ tc_val tbool pm end) ->
  data_at Ews tParser ps (gv _parser) * data_at_ Ews tScanner (gv _scanner) *
  data_at Ews (tptr tCompiler) nullval (gv _current) *
  data_at Ews (tptr tClassCompiler) nullval (gv _currentClass) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) * vmw gv U [] [] t stk
  |-- world gv U.
Proof.
  intros. unfold world, cidle. Exists ps t stk. entailer!.
Qed.

Lemma body_compile : semax_body Vprog Gprog f_compile compile_spec.
Proof.
  start_function.
  assert_PROP (isptr src) by (sep_apply cstringn_local_facts; entailer!).
  sep_apply cstringn_cstring.
  unfold world, cidle. Intros ps t stk.
  forward_call (gv, src).
  assert (Hpi0 : parser_in gv s src false false 0 0 ps).
  { unfold parser_in. destruct ps as [? [? [? ?]]]. cbv beta iota in *. tauto. }
  sep_apply (cstate_init gv U sh s src ps t stk); auto.
  forward_call (gv, U, sh, s, src, @nil (val * (val * Z)), @nil val, @nil val, false, false, 0,
                v_compiler, 3).
  Intros vr. destruct vr as [U1 f]. cbn [fst snd] in *.
  open_cstate. forward. forward.
  match goal with H : parser_in _ _ _ _ _ _ _ _ |- context [data_at Ews tParser ?ps' (?gv _parser)] =>
    assert (parser_in gv s src false false 0 j ps')
      by (revert H; unfold parser_in; simpl; intros [? [? ?]]; split; [|split]; auto; simpl; auto) end.
  close_cstate.
  forward_call (gv, U1, sh, s, src, [(v_compiler, (f, 0))], @nil val, @nil val, false, false, 0).
  Intros i1.
  forward_loop (EX U2 : universe, EX cs2 : list (val * (val * Z)), EX i2 : Z, EX pv2 : bool,
      PROP (grows U U2; cs_ext [(v_compiler, (f, 0))] cs2)
      LOCAL (gvars gv; lvar _compiler (Tstruct _Compiler noattr) v_compiler; temp _source src)
      SEP (cstate gv U2 sh s src cs2 [] [] pv2 true i2; cstring sh s src -* cstringn sh s n src))
    break: (EX U2 : universe, EX cs2 : list (val * (val * Z)), EX i2 : Z,
      PROP (grows U U2; cs_ext [(v_compiler, (f, 0))] cs2)
      LOCAL (gvars gv; lvar _compiler (Tstruct _Compiler noattr) v_compiler; temp _source src)
      SEP (cstate gv U2 sh s src cs2 [] [] true true i2; cstring sh s src -* cstringn sh s n src)).
  { Exists U1 [(v_compiler, (f, 0))] i1 false. entailer!. split; [auto | repeat split; auto; lia]. }
  { Intros U2 cs2 i2 pv2.
    forward_call (gv, U2, sh, s, src, cs2, @nil val, @nil val, pv2, i2, 39).
    Intros vr. destruct vr as [b i3]. cbn [fst snd] in *.
    forward_if.
    - case_bool.
      assert (cs2 <> []) by (eapply cs_ext_nil; eauto; discriminate).
      forward_call (gv, U2, sh, s, src, cs2, @nil val, @nil val, pv2, i3).
      unfold cpost. Intros U3 cs3 i4.
      Exists U3 cs3 i4 true. entailer!.
      split; [eapply grows_trans; eauto | eapply cs_ext_trans; eauto].
    - case_bool. forward. Exists U2 cs2 i3. entailer!. }
  Intros U2 cs2 i2.
  match goal with H : cs_ext _ cs2 |- _ =>
    destruct cs2 as [|[c2 [f2 n2]] r2]; [contradiction H|];
    simpl in H; destruct H as [-> [-> [? ->]]] end.
  forward_call (gv, U2, sh, s, src, v_compiler, f, n2, @nil (val * (val * Z)), @nil val, @nil val, i2).
  Intros vr.
  destruct vr as [[[[[[[[[[[[[[[[ar uc] nm] bs] ls] cap] code] lines] vals] vcap] varr] enc] ty] locs] lc] ups] sd].
  cbn [fst snd] in *.
  unfold cstate. Intros j2 line2 ps2 t2 stk2.
  freeze FR := - (data_at Ews tParser ps2 (gv _parser)).
  destruct ps2 as [kcur [kprev [khe kpm]]].
  match goal with H : parser_in _ _ _ _ _ _ _ _ |- _ => assert (Hpi := H) end.
  unfold parser_in in Hpi. destruct Hpi as [Hhe [Hpm [Hcur [Hprev _]]]].
  forward.
  match goal with |- semax _ (PROPx _ (LOCALx _ (SEPx ?R))) _ _ =>
  forward_if (EX r : val, PROPx [r = nullval \/ r = f]
      (LOCALx [temp _t'3 r; temp _function__1 f; gvars gv; lvar _compiler (Tstruct _Compiler noattr) v_compiler]
      (SEPx R)))%assert end.
  - forward. Exists nullval. entailer!.
  - forward. Exists f. entailer!.
  - Intros r. thaw FR.
    simpl compilers. simpl classes. unfold cur_ptr, cls_ptr. simpl head_ptr. simpl fns. simpl app.
    Intros.
    sep_apply (vmw_return gv U2 f [] t2 stk2 ar uc nm bs ls cap code lines vals vcap varr); auto.
    sep_apply (modus_ponens_wand (cstring sh s src) (cstringn sh s n src)).
    unfold scanner_at. sep_apply (data_at_data_at_ Ews tScanner).
    forward.
    Exists U2 r.
    sep_apply (world_close gv U2 (kcur, (kprev, (khe, kpm))) t2 stk2); [exact (conj Hcur (conj Hprev (conj Hhe Hpm)))|].
    assert (null_or U2 3 r).
    { unfold null_or. match goal with H : r = nullval \/ r = f |- _ =>
        destruct H as [Hr | Hr]; subst r; [left; auto | right; auto] end. }
    apply andp_right; [apply prop_right; split; [auto | split; auto] |].
    sep_apply (data_at_data_at_ Tsh tCompiler). cancel.
Qed.

(* ---------- method: the text of a token, read beside a literal ---------- *)

Lemma cstring_mid : forall sh s p off n, 0 <= off -> 0 <= n -> off + n <= Zlength s ->
  cstring sh s p |--
  data_at sh (tarray tschar n) (map Vbyte (sublist off (off + n) s)) (offset_val off p) *
  (data_at sh (tarray tschar n) (map Vbyte (sublist off (off + n) s)) (offset_val off p) -*
   cstring sh s p).
Proof.
  intros sh s p off n H1 H2 H3. unfold cstring. Intros.
  assert_PROP (field_compatible (tarray tschar (Zlength s + 1)) [] p) as Hfc by entailer!.
  assert (E1 : sublist off (off + n) (map Vbyte (s ++ [Byte.zero])) = map Vbyte (sublist off (off + n) s))
    by (rewrite sublist_map, sublist_app1 by lia; reflexivity).
  rewrite (split3_data_at_Tarray_tschar sh (Zlength s + 1) off (off + n)) by (autorewrite with sublist; lia).
  rewrite E1.
  rewrite !field_address0_offset by auto with field_compatible.
  simpl nested_field_offset.
  replace (off + n - off) with n by lia.
  replace (0 + 1 * off) with off by lia.
  cancel.
  rewrite <- wand_sepcon_adjoint.
  apply andp_right; [apply prop_right; auto |].
  cancel.
Qed.

Lemma cstring_whole : forall sh s p,
  cstring sh s p |-- data_at sh (tarray tschar (Zlength s)) (map Vbyte s) p *
    (data_at sh (tarray tschar (Zlength s)) (map Vbyte s) p -* cstring sh s p).
Proof.
  intros.
  apply derives_trans with (!! isptr p && cstring sh s p).
  { apply andp_right; [unfold cstring; entailer! | auto]. }
  Intros.
  sep_apply (cstring_mid sh s p 0 (Zlength s)); try (pose proof (Zlength_nonneg s); lia).
  rewrite isptr_offset_val_zero by auto. rewrite Z.add_0_l, sublist_same by lia.
  auto.
Qed.

Definition init_b : list byte := bytes_of [105;110;105;116].

Lemma In36 : In (___stringlit_36, init_b) lit_table.
Proof. vm_compute; repeat (first [left; reflexivity | right]). Qed.

Definition lits_sh (shl : share) (gv : globals) : mpred :=
  fold_right sepcon emp (map (fun e => cstring shl (snd e) (gv (fst e))) lit_table).

Lemma cstring_share_join : forall sh1 sh2 sh s p, sepalg.join sh1 sh2 sh ->
  cstring sh1 s p * cstring sh2 s p = cstring sh s p.
Proof.
  intros. unfold cstring. rewrite <- (data_at_share_join sh1 sh2 sh) by auto.
  apply pred_ext; entailer!.
Qed.

Lemma lits_sh_join : forall sh1 sh2 sh gv, sepalg.join sh1 sh2 sh ->
  lits_sh sh1 gv * lits_sh sh2 gv = lits_sh sh gv.
Proof.
  intros. unfold lits_sh. generalize lit_table as l. induction l as [|e l IH]; simpl.
  - apply emp_sepcon.
  - rewrite <- IH, <- (cstring_share_join sh1 sh2 sh) by auto. apply pred_ext; cancel.
Qed.

Lemma lits_sh_focus : forall shl gv id s, In (id, s) lit_table ->
  lits_sh shl gv |-- cstring shl s (gv id) * (cstring shl s (gv id) -* lits_sh shl gv).
Proof.
  intros. unfold lits_sh.
  apply (fold_focus (fun e => cstring shl (snd e) (gv (fst e))) lit_table (id, s)). auto.
Qed.

Definition tok_start (t : reptype tToken) : val := fst (snd t).

(* the text of a token: in the source (share shs) or a literal (share shl) *)
Lemma tok_chars : forall gv shs shl s base t o, Zlength s < Int.max_signed ->
  tok_src gv s base t o ->
  exists l bs shx, tok_len t = vint l /\ Zlength bs = l /\ 0 <= l < Int.max_signed /\
    (shx = shs \/ shx = shl) /\
    (cstring shs s base * lits_sh shl gv |--
     data_at shx (tarray tschar l) (map Vbyte bs) (tok_start t) *
     (data_at shx (tarray tschar l) (map Vbyte bs) (tok_start t) -* cstring shs s base * lits_sh shl gv)).
Proof.
  intros gv shs shl s base [ty [st [len ln]]] o Hs [_ [_ [l [-> [Hl Ho]]]]].
  unfold tok_len, tok_start; cbn [fst snd].
  destruct o as [off|].
  - destruct Ho as [-> [Hoff Hoffl]].
    exists l, (sublist off (off + l) s), shs. split; [auto|]. split; [list_solve|].
    split; [lia|]. split; [auto|].
    sep_apply (cstring_mid shs s base off l); try lia.
    cancel. rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at shs (tarray tschar l) (map Vbyte (sublist off (off + l) s))
                                  (offset_val off base))).
    cancel.
  - assert (LIT : forall id bs, In (id, bs) lit_table -> st = gv id -> l = Zlength bs ->
      exists l0 bs0 shx, vint l = vint l0 /\ Zlength bs0 = l0 /\ 0 <= l0 < Int.max_signed /\
        (shx = shs \/ shx = shl) /\
        (cstring shs s base * lits_sh shl gv |--
         data_at shx (tarray tschar l0) (map Vbyte bs0) st *
         (data_at shx (tarray tschar l0) (map Vbyte bs0) st -* cstring shs s base * lits_sh shl gv))).
    { intros id bs Hin -> ->. exists (Zlength bs), bs, shl.
      assert (Zlength bs < Int.max_signed).
      { clear - Hin.
        assert (HF : forallb (fun e : ident * list byte => Zlength (snd e) <? 100) lit_table = true)
          by (vm_compute; reflexivity).
        rewrite forallb_forall in HF. specialize (HF _ Hin). simpl in HF.
        apply Z.ltb_lt in HF. rep_lia. }
      split; [auto|]. split; [auto|]. split; [pose proof (Zlength_nonneg bs); lia|]. split; [auto|].
      sep_apply (lits_sh_focus shl gv id bs Hin).
      sep_apply (cstring_whole shl bs (gv id)).
      cancel.
      rewrite <- wand_sepcon_adjoint.
      sep_apply (modus_ponens_wand (data_at shl (tarray tschar (Zlength bs)) (map Vbyte bs) (gv id))).
      sep_apply (modus_ponens_wand (cstring shl bs (gv id))). cancel. }
    unfold lit_tok in Ho.
    destruct Ho as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]];
    match goal with |- context [gv ?id] =>
      apply (LIT id (lit_of id)); [vm_compute; repeat (first [left; reflexivity | right]) | reflexivity
                                  | vm_compute; reflexivity] end.
Qed.

Lemma body_method : semax_body Vprog Gprog f_method method_spec.
Proof.
  start_function. cstart.
  call_consume. call_idconst.
  forward.
  open_cstate.
  forward.
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (EX b : bool, PROPx P (LOCALx (temp _t'2 (Val.of_bool b) :: Q) (SEPx R))) end.
  - match goal with H : parser_in _ _ _ true _ _ _ _ |- _ =>
      assert (Hp := H); unfold parser_in in Hp; destruct Hp as [_ [_ [_ [_ [[o [Hsrc _]] _]]]]] end.
    match goal with H : scanner_ok _ _ _ _ |- _ =>
      assert (Hsl : Zlength s < Int.max_signed) by (unfold scanner_ok in H; tauto) end.
    destruct (VST.veric.slice.split_readable_share Ers readable_Ers) as [sh1 [sh2 [R1 [R2 J]]]].
    destruct (tok_chars gv sh sh1 s base _ o Hsl Hsrc) as [l [bs [shx [Hl [Hbs [Hlr [Hshx Hent]]]]]]].
    unfold tok_len, tok_start in Hl, Hent. cbn [fst snd] in Hl, Hent. subst plen.
    assert (Hl4 : l = 4).
    { match goal with H : typed_true tint _ |- _ =>
        unfold typed_true in H; simpl in H;
        destruct (Int.eq (Int.repr l) (Int.repr 4)) eqn:E;
        [| exfalso; revert H; compute; discriminate] end.
      apply int_eq_e in E. apply repr_inj_signed in E; rep_lia. }
    rewrite Hl4 in *.
    assert (Rx : readable_share shx) by (destruct Hshx as [-> | ->]; auto).
    unfold vmw. Intros.
    change (lits gv) with (lits_sh Ers gv).
    rewrite <- (lits_sh_join sh1 sh2 Ers gv J).
    Intros.
    sep_apply Hent.
    sep_apply (lits_sh_focus sh2 gv ___stringlit_36 init_b In36).
    sep_apply (cstring_whole sh2 init_b (gv ___stringlit_36)).
    change (Zlength init_b) with 4.
    Intros.
    forward.
    forward_call (shx, sh2, pst, gv ___stringlit_36, 4, bs, init_b).
    all: try solve [repeat split; auto; rep_lia].
    Intros r0.
    forward.
    sep_apply (modus_ponens_wand (data_at sh2 (tarray tschar 4) (map Vbyte init_b) (gv ___stringlit_36))).
    sep_apply (modus_ponens_wand (cstring sh2 init_b (gv ___stringlit_36))).
    sep_apply (modus_ponens_wand (data_at shx (tarray tschar 4) (map Vbyte bs) pst)).
    Exists (Int.eq r0 Int.zero). unfold vmw.
    change (lits gv) with (lits_sh Ers gv).
    rewrite <- (lits_sh_join sh1 sh2 Ers gv J).
    entailer!.
    change (Int.repr 0) with Int.zero. destruct (Int.eq r0 Int.zero); reflexivity.
  - forward. Exists false. entailer!.
  - Intros b.
    close_cstate.
    match goal with |- context [temp _constant ?kv] =>
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
      forward_if (EX ty : Z, PROP (0 <= ty <= 2)
        LOCAL (temp _type (vint ty); temp _constant kv; gvars gv)
        SEP (cstate gv U sh s base cs ccs L true true i)) end end.
    + forward. Exists 1. entailer!.
    + forward. Exists 2. entailer!.
    + Intros ty.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
        forward_call (gv, U, sh, s, base, cs, ccs, L, i, ty) end.
      all: try solve [split; [discriminate | lia] | discriminate | lia].
      open_cpost.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
      match goal with |- context [temp _constant (vint ?k)] =>
        forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, 36, k) end end.
      cbranch.
Qed.

(* ---------- addUpvalue and addLocal ----------
   Values of the Compiler, Parser and Local structs are built with cvalv,
   parv and locv (definitions typed once at their reptype): elaborating
   such a tuple directly against data_at costs 70-100 s each time. *)

Local Open Scope logic.

(* ---------- a compiler of the chain: the segment before it ---------- *)

Definition seg_next (cs : list (val * (val * Z))) (q : val) : val :=
  match cs with nil => q | (c, _) :: _ => c end.

(* a Compiler struct's value, typed once (elaborating such a tuple against
   data_at's reptype costs about 100 s each time) *)
Definition cvalv (en f ty : val) (locs : list (reptype tLocal)) (lc : val)
    (ups : list (reptype tUpv)) (sd : val) : @reptype CompSpecs tCompiler :=
  (en, (f, (ty, (locs, (lc, (ups, sd)))))).

Fixpoint cseg (gv : globals) (U : universe) (s : list byte) (base : val) (i : Z)
    (cs : list (val * (val * Z))) (p q : val) : mpred :=
  match cs with
  | nil => !! (p = q) && emp
  | (c, (f, n)) :: cs' =>
      EX ty : Z, EX locs : list (reptype tLocal), EX lc : Z,
      EX ups : list (reptype tUpv), EX sd : Z,
      EX ar : Z, EX uc : Z, EX nm : val, EX bs : list Z, EX ls : list Z, EX cap : Z,
      EX code : val, EX lines : val, EX vals : list (reptype tValue), EX vcap : Z,
      EX varr : val,
        !! (p = c /\ chead_ok gv U s base i n f ty locs lc ups sd ar uc bs) &&
        data_at Tsh tCompiler (cvalv (seg_next cs' q) f (vint ty) locs (vint lc) ups (vint sd)) c *
        fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr *
        cseg gv U s base i cs' (seg_next cs' q) q
  end.

Lemma cur_ptr_app : forall cs1 cs2, cur_ptr (cs1 ++ cs2) = seg_next cs1 (cur_ptr cs2).
Proof. intros [|[c x] cs1] cs2; reflexivity. Qed.

Lemma compilers_cons_open : forall gv U s base i c f n cs,
  compilers gv U s base i ((c, (f, n)) :: cs) c =
  EX ty : Z, EX locs : list (reptype tLocal), EX lc : Z,
  EX ups : list (reptype tUpv), EX sd : Z,
  EX ar : Z, EX uc : Z, EX nm : val, EX bs : list Z, EX ls : list Z, EX cap : Z,
  EX code : val, EX lines : val, EX vals : list (reptype tValue), EX vcap : Z,
  EX varr : val,
    !! (chead_ok gv U s base i n f ty locs lc ups sd ar uc bs) &&
    data_at Tsh tCompiler (cvalv (cur_ptr cs) f (vint ty) locs (vint lc) ups (vint sd)) c *
    fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr *
    compilers gv U s base i cs (cur_ptr cs).
Proof.
  intros. simpl compilers. fold (cur_ptr cs). unfold chead_ok, cvalv.
  apply pred_ext.
  - Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
    Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr. entailer!.
  - Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
    Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr. entailer!.
Qed.

Lemma compilers_split : forall gv U s base i cs1 cs2,
  compilers gv U s base i (cs1 ++ cs2) (cur_ptr (cs1 ++ cs2)) =
  cseg gv U s base i cs1 (cur_ptr (cs1 ++ cs2)) (cur_ptr cs2) *
  compilers gv U s base i cs2 (cur_ptr cs2).
Proof.
  intros. induction cs1 as [|[c [f n]] cs1 IH].
  - simpl cseg. simpl app. rewrite prop_true_andp by auto. rewrite emp_sepcon. auto.
  - simpl app. change (cur_ptr ((c, (f, n)) :: cs1 ++ cs2)) with c.
    rewrite compilers_cons_open. simpl cseg.
    rewrite <- cur_ptr_app. rewrite IH.
    apply pred_ext.
    + Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
      Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr. entailer!.
    + Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
      Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr. entailer!.
Qed.

Lemma in_cs_split : forall (c : val) (cs : list (val * (val * Z))), In c (map fst cs) ->
  exists cs1 f n cs2, cs = cs1 ++ (c, (f, n)) :: cs2.
Proof.
  induction cs as [|[c0 [f0 n0]] cs IH]; simpl; intros H; [contradiction|].
  destruct H as [<-|H].
  - exists [], f0, n0, cs. auto.
  - destruct (IH H) as [cs1 [f [n [cs2 ->]]]].
    exists ((c0, (f0, n0)) :: cs1), f, n, cs2. auto.
Qed.

(* everything of cstate but the focused compiler and its function *)
Definition cfocus (gv : globals) (U : universe) (sh : share) (s : list byte) (base : val)
    (cs1 : list (val * (val * Z))) (c f : val) (n : Z) (cs2 : list (val * (val * Z)))
    (ccs L : list val) (i j line : Z) (ps : reptype tParser) (t : Z)
    (stk : list (reptype tValue)) : mpred :=
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) (cur_ptr (cs1 ++ (c, (f, n)) :: cs2)) (gv _current) *
  cseg gv U s base i cs1 (cur_ptr (cs1 ++ (c, (f, n)) :: cs2)) c *
  compilers gv U s base i cs2 (cur_ptr cs2) *
  data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) * classes ccs (cls_ptr ccs) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
  vmw gv U (fns (cs1 ++ (c, (f, n)) :: cs2) ++ L) [] t stk.

Lemma cstate_focus : forall gv U sh s base cs1 c f n cs2 ccs L i,
  cstate gv U sh s base (cs1 ++ (c, (f, n)) :: cs2) ccs L true true i |--
  EX j : Z, EX line : Z, EX ps : reptype tParser, EX t : Z, EX stk : list (reptype tValue),
  EX ty : Z, EX locs : list (reptype tLocal), EX lc : Z, EX ups : list (reptype tUpv), EX sd : Z,
  EX ar : Z, EX uc : Z, EX nm : val, EX bs : list Z, EX ls : list Z, EX cap : Z,
  EX code : val, EX lines : val, EX vals : list (reptype tValue), EX vcap : Z, EX varr : val,
  !! (readable_share sh /\ scanner_ok s i j line /\ parser_in gv s base true true i j ps /\
      chead_ok gv U s base i n f ty locs lc ups sd ar uc bs) &&
  (cfocus gv U sh s base cs1 c f n cs2 ccs L i j line ps t stk *
   data_at Tsh tCompiler (cvalv (cur_ptr cs2) f (vint ty) locs (vint lc) ups (vint sd)) c *
   fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr).
Proof.
  intros. unfold cstate. Intros j line ps t stk.
  rewrite compilers_split. change (cur_ptr ((c, (f, n)) :: cs2)) with c.
  rewrite compilers_cons_open.
  Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
  Exists j line ps t stk ty locs lc ups sd.
  Exists ar uc nm bs ls cap code lines vals vcap varr.
  unfold cfocus. entailer!.
Qed.

Lemma cstate_unfocus : forall (gv : globals) (U : universe) (sh : share) (s : list byte) (base : val)
    (cs1 : list (val * (val * Z))) (c f : val) (n : Z) (cs2 : list (val * (val * Z)))
    (ccs L : list val) (i j line : Z) (ps : reptype tParser) (t : Z) (stk : list (reptype tValue))
    (ty : Z) (locs : list (reptype tLocal)) (lc : Z) (ups : list (reptype tUpv)) (sd : Z)
    (ar uc : Z) (nm : val) (bs ls : list Z) (cap : Z) (code lines : val)
    (vals : list (reptype tValue)) (vcap : Z) (varr : val),
  (readable_share sh /\ scanner_ok s i j line /\ parser_in gv s base true true i j ps /\
   chead_ok gv U s base i n f ty locs lc ups sd ar uc bs) ->
  cfocus gv U sh s base cs1 c f n cs2 ccs L i j line ps t stk *
  data_at Tsh tCompiler (cvalv (cur_ptr cs2) f (vint ty) locs (vint lc) ups (vint sd)) c *
  fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr
  |-- cstate gv U sh s base (cs1 ++ (c, (f, n)) :: cs2) ccs L true true i.
Proof.
  intros. destruct H as [? [? [? ?]]]. unfold cstate, cfocus. Exists j line ps t stk.
  rewrite compilers_split. change (cur_ptr ((c, (f, n)) :: cs2)) with c.
  rewrite compilers_cons_open.
  Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr.
  rewrite !prop_true_andp by tauto.
  cancel.
Qed.

Lemma fun_node_fold : forall gv U f ar uc nm bs ls cap code lines vals vcap varr,
  fb_ok U ar uc nm vals cap vcap ->
  malloc_token Ews (tarray tFunction 1) f * data_at Ews tObj (vint 3, next_of f U) f *
  field_at Ews tFunction (DOT _arity) (vint ar) f *
  field_at Ews tFunction (DOT _upvalueCount) (vint uc) f *
  field_at Ews tFunction (DOT _name) nm f *
  field_at Ews tFunction (DOT _chunk) (chunk_val bs ls cap code lines vals vcap varr) f *
  chunk_heap bs ls cap code lines vals vcap varr
  |-- fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr.
Proof.
  intros. unfold fb_ok in H. unfold fun_node, fun_body.
  rewrite prop_true_andp by (decompose [and] H; repeat split; auto). cancel.
Qed.

Lemma comp_fc : forall (v : @reptype CompSpecs tCompiler) (c : val),
  data_at Tsh tCompiler v c |--
  !! (field_compatible tCompiler [] c /\
      field_compatible (tarray tLocal 256) [] (field_address tCompiler (DOT _locals) c) /\
      field_compatible (tarray tUpv 256) [] (field_address tCompiler (DOT _upvalues) c)).
Proof.
  intros. assert_PROP (field_compatible tCompiler [] c) as FC by entailer!.
  unfold_data_at (data_at Tsh tCompiler v c).
  rewrite (field_at_data_at Tsh tCompiler (DOT _locals)).
  rewrite (field_at_data_at Tsh tCompiler (DOT _upvalues)).
  entailer!.
Qed.

Definition upv_addr (c : val) (k : Z) : val :=
  field_address (tarray tUpv 256) (SUB k) (field_address tCompiler (DOT _upvalues) c).

Lemma upv_focus : forall (en f ty : val) (locs : list (reptype tLocal)) (lc : val)
    (ups : list (reptype tUpv)) (sd c : val) (k : Z),
  0 <= k < 256 -> Zlength ups = 256 ->
  data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c |--
  data_at Tsh tUpv (Znth k ups) (upv_addr c k) *
  (data_at Tsh tUpv (Znth k ups) (upv_addr c k) -*
   data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c).
Proof.
  intros. unfold upv_addr.
  assert_PROP (field_compatible tCompiler [] c) as FC by entailer!.
  unfold_data_at (data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c).
  rewrite (field_at_data_at Tsh tCompiler (DOT _upvalues)).
  assert_PROP (field_compatible (tarray tUpv 256) [] (field_address tCompiler (DOT _upvalues) c))
    as FCu by entailer!.
  rewrite (focus_elem Tsh tUpv 256 k ups) by (auto; lia).
  cancel.
  repeat rewrite <- wand_sepcon_adjoint.
  cancel.
Qed.

Ltac upv_close gv U sh s base cs1 c f n cs2 ccs L i j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr :=
  sep_apply (fun_node_fold gv U f ar uc nm bs ls cap code lines vals vcap varr
    ltac:(unfold fb_ok; repeat split; auto; lia));
  sep_apply (cstate_unfocus gv U sh s base cs1 c f n cs2 ccs L i j line ps t stk
       ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr ltac:(repeat split; auto));
  cancel.
Ltac fbok := unfold fb_ok; split; [lia | split; [lia | tauto]].
Ltac upre := split; [eassumption | split; [eassumption | split; [eassumption | eassumption]]].

Lemma body_addUpvalue : semax_body Vprog Gprog f_addUpvalue addUpvalue_spec.
Proof.
  start_function.
  destruct (in_cs_split c cs H) as [cs1 [f [n [cs2 ->]]]].
  sep_apply cstate_focus.
  Intros j line ps t stk ty locs lc ups sd. Intros ar uc nm bs ls cap code lines vals vcap varr.
  sep_apply (comp_fc (cvalv (cur_ptr cs2) f (vint ty) locs (vint lc) ups (vint sd)) c).
  Intros.
  unfold cvalv.
  chead_facts.
  unfold fun_node, fun_body. Intros.
  forward. forward.
  match goal with |- semax _ (PROPx _ (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_for_simple_bound uc (EX k : Z, PROPx [] (LOCALx Q (SEPx R)))%assert end.
  - entailer!.
  - cbv beta. rename i0 into k. forward.
    sep_apply (upv_focus (cur_ptr cs2) f (vint ty) locs (vint lc) ups (vint sd) c k
      ltac:(lia) ltac:(assumption)). Intros.
    match goal with |- context [temp _upvalue ?v] => assert_PROP (v = upv_addr c k) as Ev end.
    { entailer!. unfold upv_addr.
      rewrite arr_field_address by (auto; lia).
      rewrite field_address_offset by auto with field_compatible.
      destruct c; try contradiction. simpl. f_equal. rewrite Ptrofs.add_assoc. f_equal.
      rewrite ptrofs_add_repr. reflexivity. }
    rewrite Ev.
    match goal with H : forall a, 0 <= a < uc -> upv_in (Znth a ups) |- _ =>
      assert (Hu := H k ltac:(lia)) end.
    remember (Znth k ups) as u eqn:Hequ. destruct u as [uix uisl].
    unfold upv_in in Hu. destruct Hu as [Hu1 Hu2].
    forward.
    match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
      forward_if (EX v : val, PROPx (tc_val tbool v :: P) (LOCALx (temp _t'1 v :: Q) (SEPx R)))%assert end.
    + forward. forward.
      match goal with |- context [temp _t'1 ?v] => Exists v end.
      entailer!.
      destruct isl; simpl; repeat (destruct (Int.eq _ _); simpl); first [left; reflexivity | right; reflexivity | auto].
    + forward. Exists (Vint (Int.repr 0)). entailer!.
    + Intros v.
      match goal with |- context [(?P -* ?Q)] => sep_apply (modus_ponens_wand P Q) end.
      unfold cvalv.
      forward_if.
      * forward. Exists k. entailer!.
        sep_apply (fun_node_fold gv U f ar uc nm bs ls cap code lines vals vcap varr ltac:(fbok)).
        sep_apply (cstate_unfocus gv U sh s base cs1 c f _ cs2 ccs L i j line ps t stk
           ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr ltac:(upre)).
        cancel.
      * forward. entailer!.
  - forward_if.
    + sep_apply (fun_node_fold gv U f ar uc nm bs ls cap code lines vals vcap varr ltac:(fbok)).
      sep_apply (cstate_unfocus gv U sh s base cs1 c f _ cs2 ccs L i j line ps t stk
         ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr ltac:(upre)).
      call_error. forward. Exists 0. entailer!.
    + assert (Huc : uc < 256) by (assert (uc <> 256) by (intro; subst; contradiction); lia).
      forward. forward. forward. forward. forward. forward. forward.
      Exists uc. entailer!.
      idtac.
      match goal with |- context [data_at Tsh tCompiler (_, (_, (_, (_, (_, (?u, _)))))) c] =>
        set (ups' := u) end.
      assert (Hups' : Zlength ups' = 256 /\ forall a, 0 <= a < uc + 1 -> upv_in (Znth a ups')).
      { assert (HZ : @Zlength (val * val) ups = 256) by exact H12. subst ups'. split; [rewrite ?Zlength_upd_Znth; auto |].
        intros a Ha. destruct (zeq a uc) as [-> | Hne].
        - repeat (rewrite upd_Znth_same by (rewrite ?Zlength_upd_Znth; lia)).
          unfold upv_in. simpl. split.
          + rewrite Int.unsigned_repr by rep_lia. rep_lia.
          + destruct isl; simpl; auto.
        - repeat (rewrite upd_Znth_diff by (rewrite ?Zlength_upd_Znth; lia)). auto with zarith. }
      destruct Hups' as [Hz1 Hz2].
      rewrite ?add_repr.
      sep_apply (fun_node_fold gv U f ar (uc + 1) nm bs ls cap code lines vals vcap varr ltac:(fbok)).
      sep_apply (cstate_unfocus gv U sh s base cs1 c f (Zlength bs) cs2 ccs L i j line ps t stk
         ty locs lc ups' sd ar (uc + 1) nm bs ls cap code lines vals vcap varr).
      { split; [assumption | split; [assumption | split; [assumption | ]]].
        unfold chead_ok in *. tauto. }
      cancel.
Qed.
Lemma lits_isptr : forall gv, lits gv |-- !! (forall id s', In (id, s') lit_table -> isptr (gv id)).
Proof.
  intros. unfold lits. generalize lit_table as l. induction l as [|[id s'] l IH]; simpl.
  - apply prop_right. intros ? ? [].
  - sep_apply IH. unfold cstring. Intros.
    assert_PROP (isptr (gv id)) by entailer!.
    apply prop_right. intros id0 s0 [E|E]; [inv E; auto | eauto].
Qed.

Lemma vmw_lits_isptr : forall gv U L js t stk,
  vmw gv U L js t stk |-- !! (forall id s', In (id, s') lit_table -> isptr (gv id)).
Proof.
  intros. unfold vmw. rewrite (add_andp (lits gv) _ (lits_isptr gv)).
  Intros. apply prop_right. auto.
Qed.

Lemma tok_src_typed : forall gv s base t o, tok_src gv s base t o -> isptr base ->
  (forall id s', In (id, s') lit_table -> isptr (gv id)) -> tok_typed t.
Proof.
  intros gv s base [ty [st [len ln]]] o [[k [-> Hk]] [Hln [l [-> [Hl Ho]]]]] Hb Hlits.
  unfold tok_typed. split; [simpl; auto|]. split; [|split; [simpl; auto | auto]].
  destruct o as [off|].
  - destruct Ho as [-> _]. destruct base; try contradiction; simpl; auto.
  - unfold lit_tok in Ho.
    destruct Ho as [[-> _]|[[-> _]|[[-> _]|[[-> _]|[-> _]]]]];
    match goal with |- tc_val _ (gv ?id) =>
      assert (Hp : isptr (gv id))
        by (apply (Hlits _ (lit_of id)); vm_compute; repeat (first [left; reflexivity | right]));
      destruct (gv id); try contradiction; simpl; auto end.
Qed.

Definition parv (cur prev : @reptype CompSpecs tToken) (he pm : val) : @reptype CompSpecs tParser :=
  (cur, (prev, (he, pm))).

Lemma parser_prev_focus : forall (cur prev : @reptype CompSpecs tToken) (he pm p : val),
  data_at Ews tParser (parv cur prev he pm) p |--
  data_at Ews tToken prev (field_address tParser (DOT _previous) p) *
  (data_at Ews tToken prev (field_address tParser (DOT _previous) p) -*
   data_at Ews tParser (parv cur prev he pm) p).
Proof.
  intros. unfold_data_at (data_at Ews tParser (parv cur prev he pm) p).
  rewrite !(field_at_data_at Ews tParser (DOT _previous)). simpl nested_field_type.
  unfold parv. simpl fst. simpl snd.
  cancel.
  repeat rewrite <- wand_sepcon_adjoint.
  cancel.
Qed.

Lemma tok_arg_open : forall (gv : globals) (s : list byte) (base t : val)
    (ot : option (reptype tToken)) (ps : @reptype CompSpecs tParser) (i j : Z),
  parser_in gv s base true true i j ps -> isptr base ->
  (forall id s', In (id, s') lit_table -> isptr (gv id)) ->
  tok_arg gv s base t ot * data_at Ews tParser ps (gv _parser) |--
  EX sh' : share, EX tv : reptype tToken,
    !! (readable_share sh' /\ tok_typed tv /\ exists o, tok_src gv s base tv o) &&
    (data_at sh' tToken tv t *
     (data_at sh' tToken tv t -* tok_arg gv s base t ot * data_at Ews tParser ps (gv _parser))).
Proof.
  intros gv s base t ot ps i j Hp Hb Hl.
  destruct ot as [tv|]; unfold tok_arg.
  - Intros. Exists Tsh tv.
    match goal with H : exists o, _ |- _ => destruct H as [o Ho] end.
    assert (tok_typed tv) by (eapply tok_src_typed; eauto).
    rewrite prop_true_andp by (split; [auto | split; [auto | exists o; auto]]).
    cancel. rewrite <- wand_sepcon_adjoint. rewrite prop_true_andp by eauto. cancel.
  - Intros. subst t.
    destruct ps as [cur [prev [he pm]]].
    unfold parser_in in Hp. destruct Hp as [_ [_ [_ [Hpt [[o [Ho _]] _]]]]].
    sep_apply (parser_prev_focus cur prev he pm (gv _parser)).
    Exists Ews prev.
    rewrite prop_true_andp by (split; [auto | split; [auto | exists o; auto]]).
    cancel.
    repeat rewrite <- wand_sepcon_adjoint.
    rewrite prop_true_andp by auto. rewrite emp_sepcon.
    rewrite sepcon_comm. apply modus_ponens_wand.
Qed.

Definition locv (nm : reptype tToken) (d cp : val) : @reptype CompSpecs tLocal := (nm, (d, cp)).

Definition loc_addr (c : val) (k : Z) : val :=
  field_address (tarray tLocal 256) (SUB k) (field_address tCompiler (DOT _locals) c).

Lemma loc_open : forall (en f ty : val) (locs : list (reptype tLocal)) (lc : val)
    (ups : list (reptype tUpv)) (sd c : val) (k : Z) (nm : reptype tToken) (d cp : val),
  0 <= k < 256 -> Zlength locs = 256 ->
  data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c |-- !! (field_address tLocal (DOT _name) (loc_addr c k) = loc_addr c k) && (
  data_at_ Ews tToken (loc_addr c k) *
  field_at_ Tsh tLocal (DOT _depth) (loc_addr c k) *
  field_at_ Tsh tLocal (DOT _isCaptured) (loc_addr c k) *
  (data_at Ews tToken nm (loc_addr c k) *
   field_at Tsh tLocal (DOT _depth) d (loc_addr c k) *
   field_at Tsh tLocal (DOT _isCaptured) cp (loc_addr c k) -*
   data_at Tsh tCompiler (cvalv en f ty (upd_Znth k locs (locv nm d cp)) lc ups sd) c)).
Proof.
  intros. unfold loc_addr.
  assert_PROP (field_compatible tCompiler [] c) as FC by entailer!.
  unfold_data_at (data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c).
  unfold_data_at (data_at Tsh tCompiler (cvalv en f ty (upd_Znth k locs (locv nm d cp)) lc ups sd) c).
  rewrite !(field_at_data_at Tsh tCompiler (DOT _locals)).
  assert_PROP (field_compatible (tarray tLocal 256) [] (field_address tCompiler (DOT _locals) c))
    as FCl by entailer!.
  unfold cvalv. simpl fst. simpl snd.
  rewrite (focus_elem Tsh tLocal 256 k locs) by (auto; lia).
  rewrite <- (focus_elem_upd Tsh tLocal 256 k locs (locv nm d cp)) by (auto; lia).
  set (E := field_address (tarray tLocal 256) (SUB k) (field_address tCompiler (DOT _locals) c)).
  assert_PROP (field_compatible tLocal [] E) as FCE by entailer!.
  assert (HN : field_address tLocal (DOT _name) E = E).
  { rewrite field_address_offset by auto with field_compatible. simpl.
    apply isptr_offset_val_zero. destruct FCE; auto. }
  rewrite prop_true_andp by exact HN.
  assert (HF : forall sh (v : reptype tToken),
            field_at sh tLocal (DOT _name) v E = data_at sh tToken v E).
  { intros. rewrite field_at_data_at. simpl nested_field_type. rewrite HN. auto. }
  assert (HF_ : forall sh, field_at_ sh tLocal (DOT _name) E = data_at_ sh tToken E).
  { intros. unfold field_at_. rewrite field_at_data_at. simpl nested_field_type. rewrite HN.
    reflexivity. }
  unfold_data_at (data_at Tsh tLocal (Znth k locs) E).
  match goal with |- context [field_at Tsh tLocal (DOT _name) ?v E] =>
    sep_apply (field_at_field_at_ Tsh tLocal (DOT _name) v E) end.
  match goal with |- context [field_at Tsh tLocal (DOT _depth) ?v E] =>
    sep_apply (field_at_field_at_ Tsh tLocal (DOT _depth) v E) end.
  match goal with |- context [field_at Tsh tLocal (DOT _isCaptured) ?v E] =>
    sep_apply (field_at_field_at_ Tsh tLocal (DOT _isCaptured) v E) end.
  unfold_data_at (data_at Tsh tLocal (locv nm d cp) E).
  rewrite HF_. rewrite HF.
  unfold locv. simpl fst. simpl snd.
  rewrite data_at__Tsh_split.
  cancel.
  repeat rewrite <- wand_sepcon_adjoint.
  unfold data_at_.
  sep_apply (data_at_share_join_W Ews (Share.comp Ews) Tsh tToken nm (default_val tToken) E
               (comp_join_top Ews) writable_Ews).
  cancel.
Qed.

Lemma body_addLocal : semax_body Vprog Gprog f_addLocal addLocal_spec.
Proof.
  start_function. cstart.
  open_head. chead_facts.
  forward. forward.
  forward_if.
  { sep_apply (cstate_close1p gv U sh s base c f n r ccs L true true i
      j line ps t0 stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr); auto.
    call_error. forward. }
  assert (Hlc : lc < 256) by (assert (lc <> 256) by (intro; subst; contradiction); lia).
  assert_PROP (field_compatible tCompiler [] c /\
      field_compatible (tarray tLocal 256) [] (field_address tCompiler (DOT _locals) c) /\
      field_compatible (tarray tUpv 256) [] (field_address tCompiler (DOT _upvalues) c)) as FCs
    by (sep_apply (comp_fc (cvalv (cur_ptr r) f (vint ty) locs (vint lc) ups (vint sd)) c); entailer!).
  destruct FCs as [FCc [FCl FCu]].
  forward. forward. forward. forward. forward. forward.
  match goal with |- context [temp _local ?v] => assert_PROP (v = loc_addr c lc) as Eloc end.
  { entailer!. unfold loc_addr. rewrite arr_field_address by (auto; lia).
    rewrite field_address_offset by auto with field_compatible.
    destruct c; try contradiction. simpl. f_equal. rewrite Ptrofs.add_assoc. f_equal.
    rewrite ptrofs_add_repr. reflexivity. }
  rewrite Eloc.
  assert_PROP (isptr base) as Hb.
  { unfold cstring. Intros.
    sep_apply (data_at_local_facts sh (tarray tschar (Zlength s + 1))). Intros.
    match goal with H : field_compatible _ _ base |- _ => destruct H end.
    entailer!. }
  assert_PROP (forall id s', In (id, s') lit_table -> isptr (gv id)) as Hlits
    by (sep_apply vmw_lits_isptr; entailer!).
  match goal with H : parser_in _ _ _ true true _ _ _ |- _ =>
    sep_apply (tok_arg_open gv s base t ot ps i j H Hb Hlits) end.
  Intros sh' tv.
  match goal with |- context [data_at Tsh tCompiler (?en, (?f0, (?ty0, (?locs0, (?lc0, (?ups0, ?sd0)))))) c] =>
    sep_apply (loc_open en f0 ty0 locs0 lc0 ups0 sd0 c lc tv
                 (Vint (Int.neg (Int.repr 1))) (Vint Int.zero) ltac:(lia) ltac:(auto)) end. Intros.
  match goal with H : field_address tLocal (DOT _name) _ = _ |- _ => rename H into HNm end.
  forward_call (sh', loc_addr c lc, t, tv).
  all: try (split; [assumption | match goal with H : tok_typed _ |- _ => unfold tok_typed in H; destruct tv as [? [? [? ?]]]; exact H end]).
  1: { entailer!.
       assert (Hl : isptr (loc_addr c lc)) by (match goal with H : field_compatible tLocal _ (loc_addr c lc) |- _ => destruct H; auto end).
       assert (Ht : isptr t) by (match goal with H : field_compatible tToken _ t |- _ => destruct H; auto end).
       destruct (loc_addr c lc); try contradiction. destruct t; try contradiction.
       simpl. rewrite ?Ptrofs.add_zero. try reflexivity. }
  match goal with |- context [(data_at sh' tToken tv t -* ?Q)] =>
    sep_apply (modus_ponens_wand (data_at sh' tToken tv t) Q) end.
  Intros.
  forward. forward.
  match goal with |- context [(?P -* ?Q)] => sep_apply (modus_ponens_wand P Q) end.
  match goal with H : exists o, tok_src _ _ _ tv o |- _ => destruct H as [o0 Ho0] end.
  rewrite ?add_repr.
  unfold cvalv.
  entailer!.
  eapply derives_trans; [| apply (cstate_close1p gv U sh s base c f _ r ccs L true true i j line ps t0 stk ty
    (upd_Znth lc locs (locv tv (Vint (Int.neg (Int.repr 1))) (Vint Int.zero)))
    (lc + 1) ups sd ar uc nm bs ls cap code lines vals vcap varr); auto].
  2: { unfold chead_ok. rewrite Zlength_upd_Znth.
       match goal with Hz : 0 <= ty <= 3 /\ _ |- _ => decompose [and] Hz end.
       repeat split; auto; try lia.
       intros a Ha. destruct (zeq a lc) as [-> | Hne].
       - rewrite upd_Znth_same by lia. unfold local_in, locv.
         split; [exists o0; auto | split; simpl; auto].
       - rewrite upd_Znth_diff by lia. auto with zarith. }
  cancel.
Qed.
