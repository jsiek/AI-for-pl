Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2.
Require Import Clox.grp_compiler6.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* ===================== initCompiler ===================== *)

(* slot k of a Compiler struct, to be written whole with v *)
Lemma loc_focus : forall (en f ty : val) (locs : list (reptype tLocal)) (lc : val)
    (ups : list (reptype tUpv)) (sd c : val) (k : Z) (v : reptype tLocal),
  0 <= k < 256 -> Zlength locs = 256 ->
  data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c |--
  data_at_ Tsh tLocal (loc_addr c k) *
  (data_at Tsh tLocal v (loc_addr c k) -*
   data_at Tsh tCompiler (cvalv en f ty (upd_Znth k locs v) lc ups sd) c).
Proof.
  intros. unfold loc_addr.
  assert_PROP (field_compatible tCompiler [] c) as FC by entailer!.
  unfold_data_at (data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c).
  unfold_data_at (data_at Tsh tCompiler (cvalv en f ty (upd_Znth k locs v) lc ups sd) c).
  rewrite !(field_at_data_at Tsh tCompiler (DOT _locals)).
  assert_PROP (field_compatible (tarray tLocal 256) [] (field_address tCompiler (DOT _locals) c))
    as FCl by entailer!.
  unfold cvalv. simpl fst. simpl snd.
  rewrite (focus_elem Tsh tLocal 256 k locs) by (auto; lia).
  rewrite <- (focus_elem_upd Tsh tLocal 256 k locs v) by (auto; lia).
  set (E := field_address (tarray tLocal 256) (SUB k) (field_address tCompiler (DOT _locals) c)).
  sep_apply (data_at_data_at_ Tsh tLocal (Znth k locs) E).
  cancel.
  rewrite <- wand_sepcon_adjoint.
  cancel.
Qed.

Lemma lent_hdrs_fold : forall q (h : reptype tObj) hs,
  data_at Ews tObj h q * lent_hdrs hs |-- lent_hdrs ((q, h) :: hs).
Proof. intros. rewrite lent_hdrs_cons. apply derives_refl. Qed.

(* the new compiler pushed on the chain *)
Lemma compilers_push : forall gv U U1 U2 s base i cs c q ty locs ups nm,
  grows U U2 -> grows U1 U2 -> NoDup (map fst U2) -> In (q, 3) U1 -> 0 <= i ->
  0 <= ty <= 3 -> Zlength locs = 256 -> Zlength ups = 256 ->
  loc_depth (Znth 0 locs) = vint 0 -> local_in gv s base (Znth 0 locs) -> null_or U2 6 nm ->
  data_at Tsh tCompiler (cvalv (cur_ptr cs) q (vint ty) locs (vint 1) ups (vint 0)) c *
  malloc_token Ews (tarray tFunction 1) q * data_at Ews tObj (vint 3, next_of q U1) q *
  field_at Ews tFunction (DOT _arity) (vint 0) q *
  field_at Ews tFunction (DOT _upvalueCount) (vint 0) q *
  field_at Ews tFunction (DOT _name) nm q *
  field_at Ews tFunction (DOT _chunk) (chunk_val [] [] 0 nullval nullval [] 0 nullval) q *
  chunk_heap [] [] 0 nullval nullval [] 0 nullval *
  compilers_nh gv U s base i cs (cur_ptr cs) * lent_hdrs (chdrs U cs)
  |-- compilers gv U2 s base i (((c, (0, (1, 0))), (q, 0)) :: cs) c.
Proof.
  intros.
  rewrite <- (next_of_grows q U1 U2) by (auto; apply (in_map fst U1 (q, 3)); auto).
  sep_apply (compilers_regrow gv U U2 s base i cs (cur_ptr cs)); auto.
  cbn [compilers]. fold (cur_ptr cs).
  Exists ty locs 1 ups 0 0 0 nm. Exists (@nil Z) (@nil Z) 0 nullval nullval (@nil (reptype tValue)) 0 nullval.
  unfold fun_node, fun_body, cvalv.
  entailer!.
  all: try solve [apply (grows_incl U1 U2); auto].
  all: try solve [intros a Ha; replace a with 0 by lia; auto].
  all: try solve [intros a Ha; lia].
  all: try solve [unfold MAXCAP; split; [constructor | lia]].
  all: repeat split; auto; try lia; try rep_lia.
  all: try solve [apply (grows_incl U1 U2); auto].
  all: try solve [intros a Ha; replace a with 0 by lia; auto].
  all: try solve [intros a Ha; lia].
  all: try solve [unfold MAXCAP; split; [constructor | lia]].
  all: try solve [constructor].
Qed.

Lemma lit_local_in : forall gv s base st l,
  lit_tok gv st l -> 0 <= l ->
  local_in gv s base ((Vundef, (st, (vint l, Vundef))), (vint 0, Vint Int.zero)).
Proof.
  intros. unfold local_in. split; [|split; simpl; auto].
  exists None. unfold tok_text. exists l. auto.
Qed.

Ltac ne0_dead :=
  match goal with H : typed_false _ _ |- _ =>
    unfold typed_false in H; simpl in H;
    match type of H with context [Int.eq ?a ?b] =>
      let E := fresh "E" in destruct (Int.eq a b) eqn:E;
      [ exfalso; apply int_eq_e in E; apply repr_inj_signed in E; rep_lia
      | revert H; compute; discriminate ] end end.

(* after the function's name: localCount 1, slot 0 (depth 0, not
   captured, named "this" or "") *)
Ltac ic_slot0 gv c ty :=
  forward; forward; forward; forward; forward; forward;
  match goal with |- context [data_at Tsh tCompiler (?en, (?f0, (?ty0, (?locs0, (?lc0, (?ups0, ?sd0)))))) c] =>
    assert_PROP (field_compatible tCompiler [] c /\
        field_compatible (tarray tLocal 256) [] (field_address tCompiler (DOT _locals) c))
      as FCs by (sep_apply (comp_fc (cvalv en f0 ty0 locs0 lc0 ups0 sd0) c); entailer!) end;
  match goal with H : field_compatible tCompiler [] c /\ _ |- _ =>
    let FCc := fresh "FCc" in let FCl := fresh "FCl" in destruct H as [FCc FCl] end;
  match goal with |- context [temp _local ?v] => assert_PROP (v = loc_addr c 0) as Eloc end;
  [ entailer!; unfold loc_addr; rewrite arr_field_address by (auto; lia);
    rewrite field_address_offset by auto with field_compatible;
    destruct c; try contradiction; simpl; f_equal; rewrite ?Ptrofs.add_assoc; f_equal;
    rewrite ?ptrofs_add_repr; reflexivity
  | ];
  match goal with H : _ = loc_addr c 0 |- _ => rewrite H end;
  destruct (zeq ty 0) as [Z0 | N0];
  [ first [ exfalso; lia
          | subst ty;
    match goal with |- context [data_at Tsh tCompiler (?en, (?f0, (?ty0, (?locs0, (?lc0, (?ups0, ?sd0)))))) c] =>
      sep_apply (loc_focus en f0 ty0 locs0 lc0 ups0 sd0 c 0
        (locv (Vundef, (gv ___stringlit_11, (vint 0, Vundef))) (vint 0) (Vint Int.zero))
        ltac:(lia) ltac:(list_solve)) end;
    Intros; forward; forward; forward_if; [dead_br | forward; forward] ]
  | match goal with |- context [data_at Tsh tCompiler (?en, (?f0, (?ty0, (?locs0, (?lc0, (?ups0, ?sd0)))))) c] =>
      sep_apply (loc_focus en f0 ty0 locs0 lc0 ups0 sd0 c 0
        (locv (Vundef, (gv ___stringlit_12, (vint 4, Vundef))) (vint 0) (Vint Int.zero))
        ltac:(lia) ltac:(list_solve)) end;
    Intros; forward; forward; forward_if; [forward; forward | first [solve [dead_br] | ne0_dead]] ].

Lemma wand_conv : forall sh t (v v' : reptype t) p (Q : mpred), v = v' ->
  data_at sh t v p * (data_at sh t v' p -* Q) |-- Q.
Proof. intros. subst. apply modus_ponens_wand. Qed.

Lemma lent_hdrs_unfold : forall q (h : reptype tObj) hs,
  lent_hdrs ((q, h) :: hs) |-- data_at Ews tObj h q * lent_hdrs hs.
Proof. intros. rewrite lent_hdrs_cons. apply derives_refl. Qed.

(* the end of initCompiler: slot 0 back in the struct, the chain pushed,
   cstate closed with U2 *)
Ltac ic_fin gv U sh s base i cs ccs pv cv j line t0 c q :=
  match goal with |- context [temp _type (vint ?ty)] =>
  match goal with |- ENTAIL _, PROPx _ (LOCALx _ (SEPx (data_at Tsh tLocal ?vc ?a ::
                     (data_at Tsh tLocal ?vx ?a -* ?W) :: _))) |-- _ =>
    sep_apply (wand_conv Tsh tLocal vc vx a W ltac:(reflexivity)) end;
  match goal with |- context [data_at Tsh tCompiler (cvalv ?en ?f0 ?ty0 (upd_Znth 0 ?locs0 ?v) ?lc0 ?ups0 ?sd0) c] =>
    replace lc0 with (vint 1) by reflexivity end;
  match goal with |- context [vmw gv ?U2 _ _ _ ?stk2] =>
  match goal with |- context [field_at Ews tFunction (DOT _name) ?nm q] =>
  let HU := fresh "HU" in
  assert_PROP (U_ok U2) as HU by (sep_apply vmw_ok; entailer!);
  match goal with |- context [data_at Tsh tCompiler (cvalv ?en ?f0 ?ty0 (upd_Znth 0 ?locs0 ?v) ?lc0 ?ups0 ?sd0) c] =>
  let X1 := fresh "X" in let X2 := fresh "X" in let X3 := fresh "X" in let X4 := fresh "X" in
  let G1 := fresh "G" in let G2 := fresh "G" in let N1 := fresh "N" in
  assert (X1 : Zlength (upd_Znth 0 locs0 v) = 256) by (rewrite Zlength_upd_Znth; reflexivity);
  assert (X2 : Zlength ups0 = 256) by reflexivity;
  assert (X3 : loc_depth (Znth 0 (upd_Znth 0 locs0 v)) = vint 0)
    by (rewrite upd_Znth_same by (split; [lia | reflexivity]); reflexivity);
  assert (X4 : local_in gv s base (Znth 0 (upd_Znth 0 locs0 v)))
    by (rewrite upd_Znth_same by (split; [lia | reflexivity]);
        apply lit_local_in;
        [unfold lit_tok; first [left; split; reflexivity | right; left; split; reflexivity] | lia]);
  assert (G1 : grows ((q, 3) :: U) U2) by (first [assumption | apply grows_refl]);
  assert (G2 : grows U U2) by (eapply grows_trans; [apply grows_cons | exact G1]);
  assert (N1 : null_or U2 6 nm) by (first [left; reflexivity | right; assumption]);
  sep_apply (compilers_push gv U ((q, 3) :: U) U2 s base i cs c q ty (upd_Znth 0 locs0 v) ups0 nm
      G2 G1 (proj1 HU) ltac:(left; reflexivity) ltac:(assumption) ltac:(lia)
      X1 X2 X3 X4 N1);
  change (data_at Ews (tptr tCompiler) c (gv _current)) with
    (data_at Ews (tptr tCompiler) (cur_ptr (((c, (0, (1, 0))), (q, 0)) :: cs)) (gv _current));
  change (compilers gv U2 s base i (((c, (0, (1, 0))), (q, 0)) :: cs) c) with
    (compilers gv U2 s base i (((c, (0, (1, 0))), (q, 0)) :: cs) (cur_ptr (((c, (0, (1, 0))), (q, 0)) :: cs)));
  change (vmw gv U2 (q :: fns cs ++ []) [] t0 stk2) with
    (vmw gv U2 (fns (((c, (0, (1, 0))), (q, 0)) :: cs) ++ []) [] t0 stk2);
  match goal with |- context [data_at Ews tParser ?ps (gv _parser)] =>
    sep_apply (cstate_fold gv U2 sh s base (((c, (0, (1, 0))), (q, 0)) :: cs) ccs [] pv cv i j line ps t0 stk2);
    auto end;
  Exists U2 q;
  entailer!
  end end end end.

Lemma body_initCompiler : semax_body Vprog Gprog f_initCompiler initCompiler_spec.
Proof.
  start_function. subst L.
  match goal with H : ty <> 3 -> pv = true |- _ => rename H into Hpv end.
  unfold cstate. Intros j line ps t0 stk.
  destruct ps as [cur [[pty [pst [plen pln]]] [he pm]]].
  assert_PROP (~ In Byte.zero s /\ field_compatible (tarray tschar (Zlength s + 1)) [] base) as Hzf
    by (sep_apply cstring_facts; entailer!).
  destruct Hzf as [Hz Hfc].
  assert (Hb : isptr base) by (destruct Hfc; auto).
  match goal with H : scanner_ok _ _ _ _ |- _ =>
    assert (Hs : Zlength s < Int.max_signed /\ 0 <= i) by (unfold scanner_ok in H; lia) end.
  destruct Hs as [Hs Hi0].
  sep_apply (compilers_ptr gv U s base i cs). Intros.
  forward. forward. forward. forward. forward. forward.
  rewrite (compilers_hsplit gv U s base i cs (cur_ptr cs)).
  assert_PROP (incl (fns cs) (map fst U)) as Hinc
    by (sep_apply compilers_nh_in; entailer!).
  forward_call (gv, U, fns cs ++ [], @nil Z, t0, stk, chdrs U cs).
  all: try (rewrite map_fst_chdrs, app_nil_r; apply incl_refl).
  1: cancel.
  Intros q.
  forward. forward.
  unfold fun_node, fun_body. Intros.
  apply semax_if_seq.
  destruct (zeq ty 3) as [E3 | N3].
  - (* a script: no name *)
    subst ty. forward_if; [dead_br |].
    ic_slot0 gv c 3.
    ic_fin gv U sh s base i cs ccs pv cv j line t0 c q.
  - assert (pv = true) by auto. subst pv.
    forward_if; [| dead_br].
    match goal with H : parser_in _ _ _ true _ _ _ _ |- _ => assert (Hp := H) end.
    unfold parser_in, tok_typed in Hp.
    destruct Hp as [_ [_ [_ [[Hpt1 [Hpt2 [Hpt3 Hpt4]]] [[o [Ho _]] _]]]]].
    forward. forward.
    destruct Ho as [_ [_ [l [-> [Hl Hot]]]]].
    destruct (tok_copy gv sh s base pst l o ltac:(auto) Hz Hs Hot Hl)
      as [bs [lit [Hbs [Hbz [Hbm [Hlit Hent]]]]]].
    subst l.
    sep_apply Hent.
    sep_apply (lent_hdrs_fold q (vint 3, next_of q ((q, 3) :: U)) (chdrs U cs)).
    sep_apply (vmw_ni_false gv ((q, 3) :: U) (q :: fns cs ++ []) [] t0 stk).
    forward_call (gv, (q, 3) :: U, q :: fns cs ++ [], @nil Z, t0, stk, pst, sh, bs, lit,
                  (q, (vint 3, next_of q ((q, 3) :: U))) :: chdrs U cs, false).
    all: try side_ok.
    all: try (split; [left; reflexivity | rewrite map_fst_chdrs, app_nil_r; apply incl_refl]).
    Intros vr. destruct vr as [[U2 str] stk2]. cbn [fst snd] in *.
    sep_apply (vmw_ni_false' gv U2 (q :: fns cs ++ []) [] t0 stk2).
    sep_apply (lent_hdrs_unfold q (vint 3, next_of q ((q, 3) :: U)) (chdrs U cs)).
    Intros.
    match goal with |- context [(?P -* cstring sh s base)] =>
      sep_apply (modus_ponens_wand P (cstring sh s base)) end.
    forward. forward. forward.
    ic_slot0 gv c ty.
    all: ic_fin gv U sh s base i cs ccs true cv j line t0 c q.
Qed.
