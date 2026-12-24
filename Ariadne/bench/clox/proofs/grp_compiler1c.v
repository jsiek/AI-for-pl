(* Proofs of the compiler group, continued from grp_compiler1b.v (split for
   the build's time limit): namedVariable, constants, declarations,
   syntheticToken, super, dot, number. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler Clox.grp_compiler1b.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Ltac clear_stale :=
  repeat match goal with H : parser_in _ _ _ _ _ _ _ _ |- _ => clear H end;
  repeat match goal with H : scanner_ok _ _ _ _ |- _ => clear H end;
  repeat match goal with H : readable_share _ |- _ => clear H end.

Ltac read_current L := clear_stale; open_cstate; forward;
  try (solve [ try (match goal with |- context [compilers _ _ _ _ _ ((?c, _) :: _) _] =>
                     is_var c; destruct c as [?cp ?h] end);
    unfold cur_ptr; simpl compilers; simpl map; simpl head_ptr; simpl fst;
    Intros ty0 locs0 lc0 ups0 sd0 ar0 uc0 nm0;
    Intros bs0 ls0 cap0 code0 lines0 vals0 vcap0 varr0; entailer! ]);
  close_cstate_L L.

Lemma zext_small : forall z, 0 <= z <= Byte.max_unsigned -> Int.zero_ext 8 (Int.repr z) = Int.repr z.
Proof.
  intros. apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia.
  change (two_p 8) with 256. rep_lia.
Qed.

Lemma zext_small' : forall z, 0 <= z <= Byte.max_unsigned -> Zbits.Zzero_ext 8 z = z.
Proof.
  intros. rewrite Zbits.Zzero_ext_mod by lia. change (two_p 8) with 256.
  apply Z.mod_small. rep_lia.
Qed.

Lemma cast2 : forall a, 0 <= a <= Byte.max_unsigned ->
  eval_cast tuchar tuchar (eval_cast tint tuchar (vint a)) = vint a.
Proof.
  intros. unfold eval_cast, sem_cast. simpl classify_cast. cbv iota beta.
  unfold sem_cast_i2i, cast_int_int.
  unfold force_val1, force_val. cbv beta iota. rewrite !zext_small by auto. reflexivity.
Qed.

Lemma cast1 : forall a, 0 <= a <= Byte.max_unsigned ->
  eval_cast tuchar tuchar (vint a) = vint a.
Proof.
  intros. unfold eval_cast, sem_cast. simpl classify_cast. cbv iota beta.
  unfold sem_cast_i2i, cast_int_int.
  unfold force_val1, force_val. cbv beta iota. rewrite !zext_small by auto. reflexivity.
Qed.

Ltac cast_ok := rewrite ?zext_small' by rep_lia; cbn [firstn Datatypes.length typeof];
  rewrite cast2 by rep_lia; rewrite ?cast1 by rep_lia; reflexivity.

Ltac not_m1 := match goal with H : Int.repr ?a <> Int.neg (Int.repr 1) |- _ =>
  assert (a <> -1) by (intro; subst; apply H; reflexivity) end.

Lemma body_namedVariable : semax_body Vprog Gprog f_namedVariable namedVariable_spec.
Proof.
  start_function. cstart.
  read_current L.
  match goal with |- context [temp _t'8 ?cp] =>
    forward_call (gv, U, sh, s, base, ((c, (f, n)) :: r), ccs, L, i, cp, t, ot) end.
  { left; reflexivity. }
  let a := fresh "a" in Intros a.
  forward.
  forward_if (EX a' : Z, EX g : Z, EX st : Z, EX U' : universe,
    PROP (0 <= a' <= Byte.max_unsigned; 0 <= g <= Byte.max_unsigned; 0 <= st <= Byte.max_unsigned;
          grows U U')
    LOCAL (temp _arg (vint a'); temp _getOp (vint g); temp _setOp (vint st);
           temp _name t; temp _canAssign (Val.of_bool ca); gvars gv)
    SEP (cstate gv U' sh s base ((c, (f, n)) :: r) ccs L true true i; tok_arg gv s base t ot)).
  - not_m1. forward. forward. Exists a 5 6 U. entailer!. repeat split; try rep_lia; apply grows_refl.
  - read_current L.
    match goal with |- context [temp _t'7 ?cp] =>
      forward_call (gv, U, sh, s, base, ((c, (f, n)) :: r), ccs, L, i, cp, t, ot) end.
    { left; reflexivity. }
    let a2 := fresh "a" in Intros a2.
    forward. forward.
    forward_if.
    + not_m1. forward. forward. Exists a0 10 11 U. entailer!. repeat split; try rep_lia; apply grows_refl.
    + forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, t, ot).
      Intros vret. destruct vret as [U1 k1]. simpl fst in *. simpl snd in *.
      forward. forward. Exists k1 7 9 U1. entailer!.
  - Intros a' g st U1.
    forward_if (EX b : bool, EX i1 : Z, PROP (i <= i1)
      LOCAL (temp _t'5 (Val.of_bool b); temp _arg (vint a'); temp _getOp (vint g);
             temp _setOp (vint st); gvars gv)
      SEP (cstate gv U1 sh s base ((c, (f, n)) :: r) ccs L true true i1; tok_arg gv s base t ot)).
    + fc_match 13. rewrite ?if_tt. forward.
      match goal with |- context [temp _t'6 (Val.of_bool ?b)] =>
      match goal with |- context [cstate _ _ _ _ _ _ _ _ _ true ?i1] => Exists b i1 end end.
      entailer!. destruct b; reflexivity.
    + forward. Exists false i. entailer!.
    + Intros b i1. forward_if.
      * case_bool. call_cvoidpv.
        match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
          forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, st,
            Zbits.Zzero_ext 8 (Int.unsigned (Int.repr a'))) end.
        all: try apply zext8_range.
        { entailer!. cast_ok. }
        entailer!. cpost_fin.
      * case_bool.
        match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
          forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, g,
            Zbits.Zzero_ext 8 (Int.unsigned (Int.repr a'))) end.
        all: try apply zext8_range.
        { entailer!. cast_ok. }
        entailer!. cpost_fin.
Qed.

(* ---------- constants ---------- *)

Definition chunk_rest (bs : list Z) (cap : Z) (code lines : val) (p : val) : mpred :=
  field_at Ews tChunk (DOT _count) (vint (Zlength bs)) p *
  field_at Ews tChunk (DOT _capacity) (vint cap) p *
  field_at Ews tChunk (DOT _code) code p *
  field_at Ews tChunk (DOT _lines) lines p.

Lemma chunk_split : forall bs ls cap code lines vals vcap varr p,
  data_at Ews tChunk (chunk_val bs ls cap code lines vals vcap varr) p =
  (chunk_rest bs cap code lines p *
   field_at Ews tChunk (DOT _constants) (varray_val vals vcap varr) p).
Proof.
  intros. unfold chunk_val, chunk_rest.
  unfold_data_at (data_at _ _ _ p). apply pred_ext; cancel.
Qed.

Lemma chunk_join : forall bs ls cap code lines vals vcap varr p,
  chunk_rest bs cap code lines p *
  field_at Ews tChunk (DOT _constants) (varray_val vals vcap varr) p |--
  data_at Ews tChunk (chunk_val bs ls cap code lines vals vcap varr) p.
Proof. intros. rewrite chunk_split. apply derives_refl. Qed.

Definition chunk_code (bs ls : list Z) (cap : Z) (code lines : val) : mpred :=
  !! (Zlength ls = Zlength bs /\ Zlength bs <= cap <= Int.max_signed /\
      Forall (fun b => 0 <= b <= Byte.max_unsigned) bs /\
      Forall (fun l => Int.min_signed <= l <= Int.max_signed) ls) &&
  (if zeq cap 0 then !! (code = nullval /\ lines = nullval) && emp
   else (malloc_token Ews (tarray tuchar cap) code *
        data_at Ews (tarray tuchar cap)
          (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs)) code *
        malloc_token Ews (tarray tint cap) lines *
        data_at Ews (tarray tint cap)
          (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap - Zlength ls)) lines)).

Lemma chunk_heap_split : forall bs ls cap code lines vals vcap varr,
  chunk_heap bs ls cap code lines vals vcap varr |--
  chunk_code bs ls cap code lines * varray_heap vals vcap varr.
Proof. intros. apply derives_refl. Qed.

Lemma chunk_heap_join : forall bs ls cap code lines vals vcap varr,
  chunk_code bs ls cap code lines * varray_heap vals vcap varr |--
  chunk_heap bs ls cap code lines vals vcap varr.
Proof. intros. apply derives_refl. Qed.

Lemma body_makeConstant : semax_body Vprog Gprog f_makeConstant makeConstant_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, c, f, n, cs, ccs, L, true, true, i).
  sep_apply cstate_open1.
  Intros j line ps t stk ty locs lc ups sd. Intros ar uc nm bs ls cap code lines vals vcap varr.
  unfold cpieces, fun_node, fun_body, vmw. Intros.
  rewrite <- chunk_field_eq. rewrite chunk_split.
  sep_apply chunk_heap_split.
  assert_PROP (Zlength vals <= vcap) as Hvl by (unfold varray_heap; entailer!).
  forward_call (gv, field_address tFunction (DOT _chunk) f, vals, vcap, varr, shv, vp, v,
                U, f :: fns cs ++ L, t, stk).
  { unfold vmw. cancel. }
  Intros vret. destruct vret as [[vcap' varr'] stk']. simpl fst in *. simpl snd in *.
  unfold vmw. Intros.
  assert (HL : 0 <= Zlength vals) by apply Zlength_nonneg.
  sep_apply (chunk_join bs ls cap code lines (vals ++ [v]) vcap' varr'
    (field_address tFunction (DOT _chunk) f)).
  rewrite chunk_field_eq.
  sep_apply (chunk_heap_join bs ls cap code lines (vals ++ [v]) vcap' varr').
  sep_apply (cstate_close1u gv U sh s base c f n cs ccs L true true i j line ps t stk'
    ty locs lc ups sd ar uc nm bs ls cap code lines (vals ++ [v]) vcap' varr').
  all: try (solve [unfold fb_ok; rewrite Forall_app; intuition]).
  forward.
  forward_if.
  - call_error. forward. Exists 0. entailer!.
  - forward. Exists (Zlength vals). entailer!.
    match goal with H : 255 >= Int.signed (Int.repr _) |- _ =>
      rewrite Int.signed_repr in H by (unfold MAXCAP in *; rep_lia) end.
    split; [rep_lia | rewrite !zext_small by rep_lia; reflexivity].
Qed.

Lemma body_emitConstant : semax_body Vprog Gprog f_emitConstant emitConstant_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, c, f, n, cs, ccs, L, i, vp, shv, v).
  Intros k.
  forward_call (gv, U, sh, s, base, c, f, n, cs, ccs, L, i, 0, k).
  all: try rep_lia.
  entailer!.
Qed.

(* ---------- variable declarations ---------- *)

Ltac dhead := match goal with |- context [cstate _ _ _ _ _ ((?c, (_, _)) :: _) _ _ _ _ _] =>
  is_var c; let cp := fresh "cp" in let d := fresh "d" in let lc := fresh "lc" in
  let a := fresh "a" in destruct c as [cp [d [lc a]]] end.

Ltac call_parsevar id :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((?cp, (?d, (?lc, ?a))), (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cp, d, lc, a, f, n, r, ccs, L, i, gv id, lit_of id) end;
  [ first [lit_ok | split; [auto | lit_ok] | auto] | .. ];
  let vr := fresh "vr" in let g := fresh "g" in let U1 := fresh "U" in
  let lc1 := fresh "lc" in let i1 := fresh "i" in
  Intros vr; destruct vr as [[[g U1] lc1] i1]; cbn [fst snd] in *.

Ltac call_defvar :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((?cp, (?d, (?lc, ?a))), (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
  match goal with |- context [temp _global (vint ?g)] =>
    forward_call (gv, U, sh, s, base, cp, d, lc, a, f, n, r, ccs, L, i, g) end end.

Ltac call_markinit :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((?cp, (?d, (?lc, ?a))), (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cp, d, lc, a, f, n, r, ccs, L, i) end.

Lemma body_varDeclaration : semax_body Vprog Gprog f_varDeclaration varDeclaration_spec.
Proof.
  start_function. cstart. dhead.
  call_parsevar ___stringlit_43.
  fc_match 13.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L _ true ?i] =>
  match goal with |- context [temp _global (vint ?g)] =>
  forward_if (PROP () LOCAL (temp _global (vint g); gvars gv)
    SEP (cpost_e gv U sh s base cs ccs L i)) end end.
  - case_bool. call_cvoidpv. cbranch.
  - case_bool. call_emit. cbranch.
  - open_cpost. call_consume.
    call_defvar.
    open_cpost. cfinish.
Qed.

Lemma body_defineVariable : semax_body Vprog Gprog f_defineVariable defineVariable_spec.
Proof.
  start_function. read_type. chead_facts. hinfo_eq.
  forward_if.
  - call_markinit. forward. entailer!. apply cstate_cpost_e.
  - match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
      forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, 8, g) end.
    cfinish.
Qed.

Lemma body_funDeclaration : semax_body Vprog Gprog f_funDeclaration funDeclaration_spec.
Proof.
  start_function. cstart. dhead.
  call_parsevar ___stringlit_42.
  call_markinit.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, 0) end.
  open_cpost.
  call_defvar.
  open_cpost. cfinish.
Qed.

Lemma body_parseVariable : semax_body Vprog Gprog f_parseVariable parseVariable_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, (((c, (d, (lc, a))), (f, n)) :: cs), ccs, L, i, 19, m, ms).
  let i' := fresh "i" in Intros i'.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((?cp, (?d, (?lc, ?a))), (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cp, d, lc, a, f, n, r, ccs, L, i) end.
  let lc1 := fresh "lc" in Intros lc1.
  read_type. chead_facts. hinfo_eq.
  forward_if.
  - forward.
    match goal with |- context [cstate _ _ _ _ _ (((_, (_, (?lc1, _))), _) :: _) _ _ true true ?i1] =>
      Exists 0 U lc1 i1 end.
    entailer!. all: try apply grows_refl.
  - assert_PROP (field_compatible tParser [] (gv _parser)) as FC.
    { unfold cstate. Intros j9 line9 ps9 t9 stk9. entailer!. }
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
      forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i,
        field_address tParser (DOT _previous) (gv _parser), @None (reptype tToken)) end.
    { instantiate (Frame := []). unfold tok_arg. simpl. entailer!. }
    all: try (solve [apply prop_right; simpl; rewrite field_address_offset by auto with field_compatible; reflexivity]).
    let U' := fresh "U" in let k := fresh "k" in Intros vr; destruct vr as [U' k]; cbn [fst snd] in *.
    unfold tok_arg. Intros.
    forward.
    match goal with |- context [cstate _ ?U2 _ _ _ (((_, (_, (?lc1, _))), _) :: _) _ _ true true ?i1] =>
      Exists k U2 lc1 i1 end.
    entailer!.
Qed.

(* identifierConstant(&parser.previous) *)
Ltac call_idconst :=
  match goal with |- context [gvars ?gv] =>
  assert_PROP (field_compatible tParser [] (gv _parser)) as FC
    by (unfold cstate; let a := fresh in Intros a; let b := fresh in Intros b;
        let c := fresh in Intros c; let d := fresh in Intros d; let e := fresh in Intros e; entailer!) end;
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i,
      field_address tParser (DOT _previous) (gv _parser), @None (reptype tToken)) end;
  [ unfold tok_arg; rewrite prop_true_andp by reflexivity; rewrite emp_sepcon; cancel | .. ];
  try (solve [apply prop_right; simpl; rewrite field_address_offset by auto with field_compatible; reflexivity]);
  let U' := fresh "U" in let k := fresh "k" in let vr := fresh "vr" in
  Intros vr; destruct vr as [U' k]; cbn [fst snd] in *;
  unfold tok_arg; Intros.

(* ---------- synthetic tokens, super, dot ---------- *)

Lemma vmw_lit : forall gv U L js t stk id s, In (id, s) lit_table ->
  vmw gv U L js t stk |-- cstring Ers s (gv id) * (cstring Ers s (gv id) -* vmw gv U L js t stk).
Proof.
  intros. unfold vmw.
  eapply derives_trans.
  { apply sepcon_derives; [apply sepcon_derives; [apply sepcon_derives;
      [apply derives_refl | apply (lits_focus gv id s H)] | apply derives_refl] | apply derives_refl]. }
  cancel.
  rewrite <- wand_sepcon_adjoint.
  cancel.
  first [apply modus_ponens_wand | rewrite sepcon_comm; apply modus_ponens_wand].
Qed.

Lemma body_syntheticToken : semax_body Vprog Gprog f_syntheticToken syntheticToken_spec.
Proof.
  start_function.
  forward. forward.
  assert (HI : In (___stringlit_12, bytes_of [116;104;105;115]) lit_table /\
               In (___stringlit_25, bytes_of [115;117;112;101;114]) lit_table).
  { split; unfold lit_table; simpl In; repeat (first [left; reflexivity | right]). }
  open_cstate.
  destruct H as [[-> ->] | [-> ->]].
  - destruct HI as [HI _].
    sep_apply (vmw_lit gv U (fns cs ++ L) [] t0 stk _ _ HI).
    forward_call (Ers, bytes_of [116;104;105;115], gv ___stringlit_12).
    { cancel. }
    forward.
    sep_apply modus_ponens_wand.
    forward. forward.
    close_cstate.
    match goal with |- context [data_at Tsh tToken (_, (_, (_, ?ln))) _] => Exists ln end.
    entailer!.
  - destruct HI as [_ HI].
    sep_apply (vmw_lit gv U (fns cs ++ L) [] t0 stk _ _ HI).
    forward_call (Ers, bytes_of [115;117;112;101;114], gv ___stringlit_25).
    { cancel. }
    forward.
    sep_apply modus_ponens_wand.
    forward. forward.
    close_cstate.
    match goal with |- context [data_at Tsh tToken (_, (_, (_, ?ln))) _] => Exists ln end.
    entailer!.
Qed.

Lemma classes_fold : forall cc ccs' (hs : bool),
  data_at Tsh tClassCompiler (head_ptr (map (fun q => (fst q, 0)) ccs'), Val.of_bool hs) cc *
  classes ccs' (head_ptr (map (fun q => (fst q, 0)) ccs')) |--
  classes ((cc, hs) :: ccs') (cls_ptr ((cc, hs) :: ccs')).
Proof. intros. unfold cls_ptr. simpl classes. simpl head_ptr. entailer!. Qed.

Lemma synth_tok_src : forall gv s base ln, tc_val tint ln ->
  exists o, tok_src gv s base (vint 19, (gv ___stringlit_12, (vint (Zlength (bytes_of [116;104;105;115])), ln))) o.
Proof.
  intros. exists None. simpl. split; [exists 19; split; [reflexivity | lia] |].
  split; auto. exists 4. split; [reflexivity | split; [lia |]]. unfold lit_tok. right; left; auto.
Qed.

Lemma synth_tok_src' : forall gv s base ln, tc_val tint ln ->
  exists o, tok_src gv s base (vint 19, (gv ___stringlit_25, (vint (Zlength (bytes_of [115;117;112;101;114])), ln))) o.
Proof.
  intros. exists None. simpl. split; [exists 19; split; [reflexivity | lia] |].
  split; auto. exists 5. split; [reflexivity | split; [lia |]]. unfold lit_tok. right; right; left; auto.
Qed.

(* emitBytes(OP, name) *)
Ltac call_emitsn :=
  let st := head_stmt in
  match st with Scall None (Evar _emitBytes _) (Econst_int (Int.repr ?b1) _ :: _ :: nil) =>
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
  match goal with |- context [temp _name (vint ?k)] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, b1, k) end end end.

Ltac call_synth lit bs :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
  match goal with |- context [lvar _token _ ?vt] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, true, i, vt, gv lit, bs) end end;
  let ln := fresh "ln" in Intros ln.

Ltac call_named lit len :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
  match goal with |- context [lvar _token _ ?vt] =>
  match goal with |- context [data_at Tsh tToken (vint 19, (_, (_, ?ln))) vt] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, vt,
      Some (vint 19, (gv lit, (vint len, ln))), false) end end end;
  [ unfold tok_arg; entailer!; first [apply synth_tok_src | apply synth_tok_src']; auto | .. ];
  unfold tok_arg; Intros; open_cpost.

Lemma body_super_ : semax_body Vprog Gprog f_super_ super__spec.
Proof.
  start_function. cstart.
  unfold cstate. Intros j line ps t stk.
  forward.
  { destruct ccs as [|[c0 hs] ccs']; simpl classes; [entailer! | Intros; entailer!]. }
  forward_if (PROP () LOCAL (gvars gv; lvar _token tToken v_token)
    SEP (cstate gv U sh s base ((c, (f, n)) :: r) ccs L true true i; data_at_ Tsh tToken v_token)).
  - destruct ccs as [|[c0 hs] ccs']; simpl classes; [entailer! | Intros; entailer!].
  - close_cstate. call_error. entailer!.
  - destruct ccs as [|[c0 hs] ccs']; simpl classes; [Intros; contradiction |].
    Intros. forward. forward.
    { entailer!. all: destruct hs; simpl; auto. }
    sep_apply (classes_fold c0 ccs' hs); auto.
    first [close_cstate | close_cstate_L L].
    forward_if (PROP () LOCAL (gvars gv; lvar _token tToken v_token)
      SEP (cstate gv U sh s base ((c, (f, n)) :: r) ((c0, hs) :: ccs') L true true i; data_at_ Tsh tToken v_token)).
    + call_error. entailer!.
    + forward. entailer!.
  - call_consume. call_consume. call_idconst.
    call_synth ___stringlit_12 (bytes_of [116;104;105;115]).
    call_named ___stringlit_12 4.
    fc_match 0. forward_if.
    + case_bool.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
        forward_call (gv, U, sh, s, base, cs, ccs, L, i) end.
      let a := fresh "a" in Intros a. open_cpost.
      sep_apply data_at_data_at_.
      call_synth ___stringlit_25 (bytes_of [115;117;112;101;114]).
      call_named ___stringlit_25 5.
      call_emitsn.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
      match goal with |- context [temp _argCount (vint ?a)] =>
        forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, a) end end.
      sep_apply data_at_data_at_.
      cbranch.
    + case_bool.
      sep_apply data_at_data_at_.
      call_synth ___stringlit_25 (bytes_of [115;117;112;101;114]).
      call_named ___stringlit_25 5.
      call_emitsn.
      sep_apply data_at_data_at_.
      cbranch.
Qed.

Lemma body_dot : semax_body Vprog Gprog f_dot dot_spec.
Proof.
  start_function. cstart.
  call_consume. call_idconst.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
  forward_if (EX b : bool, EX i1 : Z, PROP (i <= i1)
    LOCAL (temp _t'4 (Val.of_bool b); temp _name (vint k); gvars gv)
    SEP (cstate gv U sh s base cs ccs L true true i1)) end.
  - fc_match 13. forward.
    match goal with |- context [temp _t'5 (Val.of_bool ?b)] =>
    match goal with |- context [cstate _ _ _ _ _ _ _ _ _ true ?i1] => Exists b i1 end end.
    entailer!.
    all: destruct b; try reflexivity; apply derives_refl.
  - forward. match goal with |- context [cstate _ _ _ _ _ _ _ _ _ true ?i1] => Exists false i1 end.
    entailer!.
  - let b := fresh "b" in let i1 := fresh "i" in Intros b i1.
    forward_if.
    + case_bool. call_cvoidpv. call_emitsn. cbranch.
    + case_bool. fc_match 0. forward_if.
      * case_bool.
        match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
          forward_call (gv, U, sh, s, base, cs, ccs, L, i) end.
        let a := fresh "a" in Intros a. open_cpost.
        call_emitsn.
        match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
        match goal with |- context [temp _argCount (vint ?a)] =>
          forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, a) end end.
        cbranch.
      * case_bool. call_emitsn. cbranch.
Qed.

(* ---------- number: strtod on the token's text ---------- *)

Lemma cstring_suffix_split : forall sh s p off, 0 <= off <= Zlength s ->
  cstring sh s p |--
  data_at sh (tarray tschar off) (map Vbyte (sublist 0 off s)) p *
  cstring sh (sublist off (Zlength s) s) (offset_val off p).
Proof.
  intros. unfold cstring. Intros.
  assert_PROP (field_compatible (tarray tschar (Zlength s + 1)) [] p) by entailer!.
  replace (map Vbyte (s ++ [Byte.zero])) with
    (map Vbyte (sublist 0 off s) ++ map Vbyte (sublist off (Zlength s) s ++ [Byte.zero]))
    by (rewrite <- map_app; f_equal; list_solve).
  rewrite (split2_data_at_Tarray_app off (Zlength s + 1) sh tschar
    (map Vbyte (sublist 0 off s)) (map Vbyte (sublist off (Zlength s) s ++ [Byte.zero]))) by list_solve.
  rewrite field_address0_offset by auto with field_compatible. simpl.
  replace (0 + 1 * off) with off by lia.
  replace (Zlength s + 1 - off) with (Zlength (sublist off (Zlength s) s) + 1) by list_solve.
  entailer!.
  match goal with Hx : In Byte.zero (sublist _ _ _) |- _ => apply H0; eapply sublist_In; eauto end.
Qed.

Lemma cstring_facts : forall sh s p,
  cstring sh s p |-- !! (~ In Byte.zero s /\ field_compatible (tarray tschar (Zlength s + 1)) [] p).
Proof. intros. unfold cstring. entailer!. Qed.

Lemma cstring_suffix_join : forall sh s p off, 0 <= off <= Zlength s ->
  ~ In Byte.zero s -> field_compatible (tarray tschar (Zlength s + 1)) [] p ->
  data_at sh (tarray tschar off) (map Vbyte (sublist 0 off s)) p *
  cstring sh (sublist off (Zlength s) s) (offset_val off p) |--
  cstring sh s p.
Proof.
  intros. unfold cstring. Intros.
  replace (map Vbyte (s ++ [Byte.zero])) with
    (map Vbyte (sublist 0 off s) ++ map Vbyte (sublist off (Zlength s) s ++ [Byte.zero]))
    by (rewrite <- map_app; f_equal; list_solve).
  rewrite (split2_data_at_Tarray_app off (Zlength s + 1) sh tschar
    (map Vbyte (sublist 0 off s)) (map Vbyte (sublist off (Zlength s) s ++ [Byte.zero]))) by list_solve.
  rewrite field_address0_offset by auto with field_compatible. simpl.
  replace (0 + 1 * off) with off by lia.
  replace (Zlength s + 1 - off) with (Zlength (sublist off (Zlength s) s) + 1) by list_solve.
  entailer!.
Qed.

Lemma gc_tsh_split : forall t p,
  data_at_ Tsh t p = (data_at_ Ews t p * data_at_ (Share.comp Ews) t p)%logic.
Proof.
  intros. unfold data_at_. symmetry. apply data_at_share_join. apply comp_join_top.
Qed.

Lemma gc_tsh_join : forall t p,
  data_at_ Ews t p * data_at_ (Share.comp Ews) t p |-- data_at_ Tsh t p.
Proof. intros. rewrite gc_tsh_split. auto. Qed.

Ltac num_tail :=
  try abbreviate_semax;
  forward;
  close_cstate;
  rewrite gc_tsh_split; Intros;
  match goal with |- context [temp _number__1 (Vfloat ?d)] =>
  match goal with |- context [lvar _value tValue ?vv] =>
    forward_call (vv, 2, false, d, nullval);
    cstart;
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
      forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, vv, Ews,
                  (vint 2, (Val.of_bool false, (Vfloat d, nullval))))
    end;
    [ split; auto; simpl; repeat split; auto; [eexists; split; [reflexivity | lia] | discriminate]
    | sep_apply (data_at_data_at_ Ews tValue);
      sep_apply (gc_tsh_join tValue vv);
      entailer!; cpost_fin_any ]
  end end.

Ltac num_lit gv U cs L t stk id :=
  let Hin := fresh "Hin" in
  assert (Hin : In (id, lit_of id) lit_table) by (vm_compute; repeat (first [left; reflexivity | right]));
  sep_apply (vmw_lit gv U (fns cs ++ L) [] t stk _ _ Hin);
  forward_call (Ers, gv id, lit_of id, nullval);
  [ rewrite if_true by auto; cancel | ];
  let vr := fresh "vr" in Intros vr; rewrite if_true by auto;
  sep_apply (modus_ponens_wand (cstring Ers (lit_of id) (gv id)) (vmw gv U (fns cs ++ L) [] t stk));
  num_tail.

Lemma body_number : semax_body Vprog Gprog f_number number_spec.
Proof.
  start_function.
  open_cstate.
  forward.
  match goal with H : parser_in _ _ _ true _ _ _ _ |- _ =>
    assert (H' := H); unfold parser_in in H'; destruct H' as [_ [_ [_ [_ [[o [Ho _]] _]]]]] end.
  unfold tok_src in Ho. destruct Ho as [_ [_ [l [-> [Hl Ho]]]]].
  destruct o as [off|].
  - destruct Ho as [-> [Hoff1 Hoff2]].
    assert_PROP (~ In Byte.zero s /\ field_compatible (tarray tschar (Zlength s + 1)) [] base) as Hzf
      by (sep_apply cstring_facts; entailer!).
    destruct Hzf as [Hz Hfc].
    assert (Hoff : 0 <= off <= Zlength s) by lia.
    replace_SEP 3 (data_at sh (tarray tschar off) (map Vbyte (sublist 0 off s)) base *
                   cstring sh (sublist off (Zlength s) s) (offset_val off base)).
    { entailer!. apply cstring_suffix_split; lia. }
    forward_call (sh, offset_val off base, sublist off (Zlength s) s, nullval).
    { rewrite if_true by auto. cancel. }
    Intros vr. rewrite if_true by auto.
    sep_apply (cstring_suffix_join sh s base off Hoff Hz Hfc).
    num_tail.
  - unfold lit_tok in Ho.
    destruct Ho as [[-> _]|[[-> _]|[[-> _]|[[-> _]|[-> _]]]]];
    [num_lit gv U cs L t stk ___stringlit_11 | num_lit gv U cs L t stk ___stringlit_12
    | num_lit gv U cs L t stk ___stringlit_25
    | num_lit gv U cs L t stk ___stringlit_76 | num_lit gv U cs L t stk ___stringlit_77].
Qed.
