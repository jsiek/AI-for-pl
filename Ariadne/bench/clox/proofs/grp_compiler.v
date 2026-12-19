(* Proofs of one group of a split run (ariadne/split.py). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

(* ===================== scanner.c ===================== *)

Lemma body_scanNumber : semax_body Vprog Gprog f_scanNumber scanNumber_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  forward_loop (EX j1 : Z,
    PROP (scanner_ok s i j1 line; j <= j1) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t))
  break: (EX j1 : Z,
    PROP (scanner_ok s i j1 line; j <= j1) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  { Exists j. entailer!. }
  { digit_loop gv sh s base i line LO. }
  Intros j1.
  forward_call (gv, sh, s, base, i, j1, line).
  forward_if (EX b : bool,
    PROP (b = true -> char_at s j1 = Byte.repr 46) LOCAL (temp _t'6 (Val.of_bool b); temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  - forward_call (gv, sh, s, base, i, j1, line).
    forward_call (if Z.eqb j1 (Zlength s) then Byte.zero else char_at s (j1 + 1)).
    forward.
    Exists (digitb (if Z.eqb j1 (Zlength s) then Byte.zero else char_at s (j1 + 1))).
    entailer!.
    split; [intros _; rewrite <- (Byte.repr_signed (char_at s j1)), H5; reflexivity
           | destruct (digitb _); reflexivity].
  - forward. Exists false. entailer!.
  - Intros b.
    forward_if (EX j2 : Z,
      PROP (scanner_ok s i j2 line; j <= j2) LOCAL (temp _token t; gvars gv)
      SEP (scanner_at gv base i j2 line; cstring sh s base; kw_lits gv;
           cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
           data_at_ Ews tToken t)).
    + destruct b; [|dead_br].
      match goal with Hb : true = true -> _ |- _ => specialize (Hb eq_refl); rename Hb into Hdot end.
      assert (j1 < Zlength s).
      { unfold scanner_ok in *. apply char_lt; auto. lia. rewrite Hdot. intro E. inv E. }
      forward_call (gv, sh, s, base, i, j1, line).
      { unfold scanner_ok in *. repeat split; auto; lia. }
      forward_loop (EX j1 : Z,
        PROP (scanner_ok s i j1 line; j <= j1) LOCAL (temp _token t; gvars gv)
        SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
             cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
             data_at_ Ews tToken t))
      break: (EX j1 : Z,
        PROP (scanner_ok s i j1 line; j <= j1) LOCAL (temp _token t; gvars gv)
        SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
             cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
             data_at_ Ews tToken t)).
      { Exists (j1 + 1). unfold scanner_ok in *. entailer!. }
      { digit_loop gv sh s base i line LO. }
    + forward. Exists j1. entailer!.
    + Intros j2.
      forward_call (gv, sh, s, base, i, j2, line, t, 21).
      Exists j2 line (vint 21, (offset_val i base, (vint (j2 - i), vint line))).
      unfold scanner_ok in *. entailer!.
      simpl. split; [rep_lia | right; exists 21; repeat split; auto; lia].
Qed.

Lemma body_scanString : semax_body Vprog Gprog f_scanString scanString_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  forward_loop (EX j1 : Z, EX l1 : Z,
    PROP (scanner_ok s i j1 l1; j <= j1) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 l1; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t))
  break: (EX j1 : Z, EX l1 : Z,
    PROP (scanner_ok s i j1 l1; j <= j1) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 l1; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  { Exists j line. entailer!. }
  { Intros j1 l1.
    forward_call (gv, sh, s, base, i, j1, l1).
    forward_if (EX b : bool,
      PROP (b = true -> j1 < Zlength s) LOCAL (temp _t'2 (Val.of_bool b); temp _token t; gvars gv)
      SEP (scanner_at gv base i j1 l1; cstring sh s base; kw_lits gv;
           cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
           data_at_ Ews tToken t)).
    - forward_call (gv, sh, s, base, i, j1, l1).
      forward.
      Exists (negb (j1 =? Zlength s)). entailer!.
      destruct (Z.eqb_spec j1 (Zlength s)); simpl.
      + split; [discriminate | reflexivity].
      + unfold scanner_ok in *. split; [intros; lia | reflexivity].
    - forward. Exists false. entailer!.
    - Intros b.
      forward_if (PROP (j1 < Zlength s) LOCAL (temp _token t; gvars gv)
        SEP (scanner_at gv base i j1 l1; cstring sh s base; kw_lits gv;
             cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
             data_at_ Ews tToken t)).
      + forward. entailer!. destruct b; [auto | dead_br].
      + forward. Exists j1 l1. entailer!.
      + Intros.
        forward_call (gv, sh, s, base, i, j1, l1).
        forward_if (EX l2 : Z,
          PROP (l1 <= l2 <= l1 + 1) LOCAL (temp _token t; gvars gv)
          SEP (scanner_at gv base i j1 l2; cstring sh s base; kw_lits gv;
               cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
               data_at_ Ews tToken t)).
        * unfold scanner_at, scanner_ok in *.
          forward. forward.
          Exists (l1 + 1). unfold scanner_at. entailer!.
        * forward. Exists l1. entailer!.
        * Intros l2.
          forward_call (gv, sh, s, base, i, j1, l2).
          { unfold scanner_ok in *. repeat split; auto; lia. }
          Exists (j1 + 1) l2. unfold scanner_ok in *. entailer!. }
  Intros j1 l1.
  forward_call (gv, sh, s, base, i, j1, l1).
  destruct (Z.eqb_spec j1 (Zlength s)) as [E|E].
  - forward_if; [ | dead_br].
    forward_call (gv, base, i, j1, l1, t, sh76, m76, gv ___stringlit_76).
    forward.
    Exists (Zlength s) l1 (vint 38, (gv ___stringlit_76, (vint (Zlength m76), vint l1))).
    unfold scanner_ok in *. entailer!.
    simpl. split; [rep_lia | left; split; auto].
  - forward_if; [dead_br | ].
    forward_call (gv, sh, s, base, i, j1, l1).
    { unfold scanner_ok in *. repeat split; auto; lia. }
    forward_call (gv, sh, s, base, i, j1 + 1, l1, t, 20).
    { unfold scanner_ok in *. repeat split; auto; try rep_lia. }
    Exists (j1 + 1) l1 (vint 20, (offset_val i base, (vint (j1 + 1 - i), vint l1))).
    unfold scanner_ok in *. entailer!.
    simpl. split; [rep_lia | right; exists 20; repeat split; auto; lia].
Qed.

Ltac tok_fin := simpl; split; [rep_lia | right; eexists; repeat split; auto; try lia].

Ltac mk_case2 gv sh s base j1 l1 t :=
  match goal with |- context [Scall None (Evar _makeToken _) (_ :: Econst_int (Int.repr ?K) _ :: nil)] =>
    forward_call (gv, sh, s, base, j1, j1 + 1, l1, t, K);
    forward;
    Exists j1 (j1 + 1) l1 (vint K, (offset_val j1 base, (vint (j1 + 1 - j1), vint l1)));
    entailer!; tok_fin
  end.

Ltac match_case2 gv sh s base j1 l1 t sh76 m76 sh77 m77 :=
  match goal with |- context [Scall (Some _) (Evar _scanMatch _) (Econst_int (Int.repr ?C) _ :: nil)] =>
  match goal with |- context [Sifthenelse (Etempvar _ tbool)
                   (Sset ?tY (Ecast (Econst_int (Int.repr ?A) _) _))
                   (Sset ?tY (Ecast (Econst_int (Int.repr ?B) _) _))] =>
    forward_call (gv, sh, s, base, j1, j1 + 1, l1, Byte.repr C);
    let b := fresh "b" in Intros b; destruct b;
    [ match goal with H : true = true -> _ |- _ => specialize (H eq_refl) end;
      forward_if (PROP () LOCAL (temp tY (vint A); temp _token t; gvars gv)
        SEP (scanner_at gv base j1 (j1 + 1 + 1) l1; cstring sh s base; kw_lits gv;
             cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
             data_at_ Ews tToken t));
      [ forward; entailer! | dead_br
      | assert (Hokb : scanner_ok s j1 (j1 + 1 + 1) l1)
          by (unfold scanner_ok in *; repeat split; lia);
        forward_call (gv, sh, s, base, j1, j1 + 1 + 1, l1, t, A);
        forward;
        Exists j1 (j1 + 1 + 1) l1 (vint A, (offset_val j1 base, (vint (j1 + 1 + 1 - j1), vint l1)));
        entailer!; tok_fin ]
    | forward_if (PROP () LOCAL (temp tY (vint B); temp _token t; gvars gv)
        SEP (scanner_at gv base j1 (j1 + 1) l1; cstring sh s base; kw_lits gv;
             cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
             data_at_ Ews tToken t));
      [ dead_br | forward; entailer!
      | forward_call (gv, sh, s, base, j1, j1 + 1, l1, t, B);
        forward;
        Exists j1 (j1 + 1) l1 (vint B, (offset_val j1 base, (vint (j1 + 1 - j1), vint l1)));
        entailer!; tok_fin ] ]
  end end.

Lemma body_scanToken : semax_body Vprog Gprog f_scanToken scanToken_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  forward_call (gv, sh, s, base, i, j, line).
  Intros vret. destruct vret as [j1 l1]. cbn [fst snd] in *.
  unfold scanner_at. forward. forward.
  replace_SEP 0 (scanner_at gv base j1 j1 l1). { unfold scanner_at. entailer!. }
  assert (Hok0 : scanner_ok s j1 j1 l1) by (unfold scanner_ok in *; repeat split; lia).
  forward_call (gv, sh, s, base, j1, j1, l1).
  forward_if (PROP (j1 < Zlength s) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base j1 j1 l1; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  { forward_call (gv, sh, s, base, j1, j1, l1, t, 39).
    forward.
    Exists j1 j1 l1 (vint 39, (offset_val j1 base, (vint (j1 - j1), vint l1))).
    entailer!. tok_fin. }
  { forward. entailer!. unfold scanner_ok in *.
    destruct (Z.eqb_spec j1 (Zlength s)); [dead_br | lia]. }
  Intros.
  assert (Hok1 : scanner_ok s j1 (j1 + 1) l1) by (unfold scanner_ok in *; repeat split; lia).
  assert (Hj1 : 0 <= j1 <= j1) by (unfold scanner_ok in *; lia).
  assert (Hms : Zlength s < Int.max_signed) by (unfold scanner_ok in *; lia).
  forward_call (gv, sh, s, base, j1, j1, l1).
  assert (Hlt1 : j1 < j1 + 1) by lia.
  forward_call (Znth j1 s).
  forward_if.
  { forward_call (gv, sh, s, base, j1, j1 + 1, l1, t, sh76, m76, sh77, m77).
    Intros vret. destruct vret as [[j2 l2] tv]. cbn [fst snd] in *.
    forward.
    Exists j1 j2 l2 tv. entailer!. }
  forward_call (Znth j1 s).
  forward_if.
  { forward_call (gv, sh, s, base, j1, j1 + 1, l1, t, sh76, m76, sh77, m77).
    Intros vret. destruct vret as [[j2 l2] tv]. cbn [fst snd] in *.
    forward.
    Exists j1 j2 l2 tv. entailer!. }
  forward_if (PROP () LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base j1 (j1 + 1) l1; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  1-11: mk_case2 gv sh s base j1 l1 t.
  1-4: match_case2 gv sh s base j1 l1 t sh76 m76 sh77 m77.
  { forward_call (gv, sh, s, base, j1, j1 + 1, l1, t, sh76, m76, sh77, m77).
    Intros vret. destruct vret as [[j2 l2] tv]. cbn [fst snd] in *.
    forward.
    Exists j1 j2 l2 tv. entailer!. }
  { forward. entailer!. }
  forward_call (gv, base, j1, j1 + 1, l1, t, sh77, m77, gv ___stringlit_77).
  Exists j1 (j1 + 1) l1 (vint 38, (gv ___stringlit_77, (vint (Zlength m77), vint l1))).
  entailer!.
  simpl. split; [rep_lia | left; split; auto].
Qed.

(* ===================== compiler.c ===================== *)

Local Open Scope logic.

(* ---------- literals ---------- *)

Definition lit_of (id : ident) : list byte :=
  match find (fun e => Pos.eqb (fst e) id) lit_table with Some e => snd e | None => [] end.

Lemma is_lit_of : forall gv id,
  find (fun e => Pos.eqb (fst e) id) lit_table <> None -> is_lit gv (gv id) (lit_of id).
Proof.
  intros gv id H. unfold lit_of.
  destruct (find (fun e => Pos.eqb (fst e) id) lit_table) as [[id' s']|] eqn:E; [|congruence].
  apply find_some in E. destruct E as [E1 E2]. simpl in E2. apply Pos.eqb_eq in E2. subst.
  exists id. split; auto.
Qed.

Ltac lit_ok := apply is_lit_of; vm_compute; discriminate.

Lemma tok_src_text : forall gv s base t o, tok_src gv s base t o -> tok_text gv s base t o.
Proof. intros gv s base [ty [st [len ln]]] o [_ [_ H]]. exact H. Qed.

(* ---------- composing cpost ---------- *)

Lemma cs_ext_refl : forall cs, cs_ext cs cs.
Proof. intros [|[c [f n]] r]; simpl; auto. repeat split; auto; lia. Qed.

Lemma cs_ext_trans : forall a b c, cs_ext a b -> cs_ext b c -> cs_ext a c.
Proof.
  intros [|[c1 [f1 n1]] r1] [|[c2 [f2 n2]] r2] [|[c3 [f3 n3]] r3]; simpl; intros; auto;
    try contradiction.
  decompose [and] H; decompose [and] H0; subst. repeat split; try lia; congruence.
Qed.

Lemma cs_ext_nil : forall cs cs', cs_ext cs cs' -> cs <> [] -> cs' <> [].
Proof. intros [|[c [f n]] r] [|[c' [f' n']] r']; simpl; intros; auto; try contradiction; congruence. Qed.

Lemma cs_ext_e_refl : forall cs, cs_ext_e cs cs.
Proof. intros [|[c [f n]] r]; simpl; auto. repeat split; auto; lia. Qed.

Lemma cs_ext_e_trans : forall a b c, cs_ext_e a b -> cs_ext_e b c -> cs_ext_e a c.
Proof.
  intros [|[c1 [f1 n1]] r1] [|[c2 [f2 n2]] r2] [|[c3 [f3 n3]] r3]; simpl; intros; auto;
    try contradiction.
  decompose [and] H; decompose [and] H0; subst. repeat split; auto; lia.
Qed.

Lemma cs_ext_e_ext : forall a b, cs_ext_e a b -> cs_ext a b.
Proof.
  intros [|[c1 [f1 n1]] r1] [|[c2 [f2 n2]] r2]; simpl; intros; auto; try contradiction.
  decompose [and] H; subst. repeat split; auto; lia.
Qed.

Lemma cstate_cpost : forall gv U sh s base cs ccs L i,
  cstate gv U sh s base cs ccs L true true i |-- cpost gv U sh s base cs ccs L i.
Proof.
  intros. unfold cpost. Exists U cs i. entailer!.
  split; [apply grows_refl | apply cs_ext_refl].
Qed.

Lemma cpost_trans : forall gv U U1 sh s base cs cs1 ccs L i i1,
  grows U U1 -> cs_ext cs cs1 -> i <= i1 ->
  cpost gv U1 sh s base cs1 ccs L i1 |-- cpost gv U sh s base cs ccs L i.
Proof.
  intros. unfold cpost. Intros U2 cs2 i2. Exists U2 cs2 i2. entailer!.
  repeat split; first [lia | eapply grows_trans; eauto | eapply cs_ext_trans; eauto].
Qed.

Lemma cstate_cpost' : forall gv U U1 sh s base cs cs1 ccs L i i1,
  grows U U1 -> cs_ext cs cs1 -> i <= i1 ->
  cstate gv U1 sh s base cs1 ccs L true true i1 |-- cpost gv U sh s base cs ccs L i.
Proof.
  intros. eapply derives_trans; [apply cstate_cpost | apply cpost_trans; auto].
Qed.

Lemma cstate_cpost_e : forall gv U sh s base cs ccs L i,
  cstate gv U sh s base cs ccs L true true i |-- cpost_e gv U sh s base cs ccs L i.
Proof.
  intros. unfold cpost_e. Exists U cs i. entailer!.
  split; [apply grows_refl | apply cs_ext_e_refl].
Qed.

Lemma cpost_e_trans : forall gv U U1 sh s base cs cs1 ccs L i i1,
  grows U U1 -> cs_ext_e cs cs1 -> i <= i1 ->
  cpost_e gv U1 sh s base cs1 ccs L i1 |-- cpost_e gv U sh s base cs ccs L i.
Proof.
  intros. unfold cpost_e. Intros U2 cs2 i2. Exists U2 cs2 i2. entailer!.
  repeat split; first [lia | eapply grows_trans; eauto | eapply cs_ext_e_trans; eauto].
Qed.

Lemma cstate_cpost_e' : forall gv U U1 sh s base cs cs1 ccs L i i1,
  grows U U1 -> cs_ext_e cs cs1 -> i <= i1 ->
  cstate gv U1 sh s base cs1 ccs L true true i1 |-- cpost_e gv U sh s base cs ccs L i.
Proof.
  intros. eapply derives_trans; [apply cstate_cpost_e | apply cpost_e_trans; auto].
Qed.

Lemma cpost_e_cpost : forall gv U sh s base cs ccs L i,
  cpost_e gv U sh s base cs ccs L i |-- cpost gv U sh s base cs ccs L i.
Proof.
  intros. unfold cpost_e, cpost. Intros U2 cs2 i2. Exists U2 cs2 i2. entailer!.
  apply cs_ext_e_ext; auto.
Qed.

(* the side goal of a finished body: cs_ext / cs_ext_e of the heads *)
Ltac cs_side := first [apply cs_ext_refl | apply cs_ext_e_refl | eassumption
  | eapply cs_ext_trans; eassumption | eapply cs_ext_e_trans; eassumption
  | simpl; repeat split; auto; first [lia | congruence]].

Ltac grows_side := first [apply grows_refl | eassumption | eauto using grows_trans, grows_refl].

(* cstate (or cpost) |-- cpost / cpost_e; dispatched on the goal's shape
   (a failing apply would unfold cstate/cpost and take minutes) *)
Ltac cpost_fin_any :=
  lazymatch goal with
  | |- cstate ?g ?U ?sh ?s ?b ?cs ?ccs ?L true true ?i |-- cpost ?g ?U ?sh ?s ?b ?cs ?ccs ?L ?i =>
      apply cstate_cpost
  | |- cstate ?g ?U ?sh ?s ?b ?cs ?ccs ?L true true ?i |-- cpost_e ?g ?U ?sh ?s ?b ?cs ?ccs ?L ?i =>
      apply cstate_cpost_e
  | |- cstate _ _ _ _ _ _ _ _ _ _ _ |-- cpost _ _ _ _ _ _ _ _ _ =>
      eapply cstate_cpost'; [ grows_side | cs_side | lia ]
  | |- cstate _ _ _ _ _ _ _ _ _ _ _ |-- cpost_e _ _ _ _ _ _ _ _ _ =>
      eapply cstate_cpost_e'; [ grows_side | cs_side | lia ]
  | |- cpost _ _ _ _ _ _ _ _ _ |-- cpost _ _ _ _ _ _ _ _ _ =>
      eapply cpost_trans; [ grows_side | cs_side | lia ]
  | |- cpost_e _ _ _ _ _ _ _ _ _ |-- cpost_e _ _ _ _ _ _ _ _ _ =>
      eapply cpost_e_trans; [ grows_side | cs_side | lia ]
  | |- cpost_e _ _ _ _ _ _ _ _ _ |-- cpost _ _ _ _ _ _ _ _ _ =>
      eapply derives_trans; [ apply cpost_e_cpost | eapply cpost_trans; [ grows_side | cs_side | lia ] ]
  end.

Ltac cpost_done := cpost_fin_any.

Lemma cstate_fold : forall gv U sh s base cs ccs L pv cv i j line ps t stk,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
    data_at Ews (tptr tCompiler) (cur_ptr cs) (gv _current) *
    compilers gv U s base i cs (cur_ptr cs) *
    data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) *
    classes ccs (cls_ptr ccs) *
    data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
    vmw gv U (fns cs ++ L) [] t stk
  |-- cstate gv U sh s base cs ccs L pv cv i.
Proof. intros. unfold cstate. Exists j line ps t stk. entailer!. Qed.

Ltac dead_br := exfalso; first
  [ congruence
  | match goal with H : typed_true _ _ |- _ =>
      unfold typed_true in H; simpl in H; solve [inv H | discriminate H] end
  | match goal with H : typed_false _ _ |- _ =>
      unfold typed_false in H; simpl in H; solve [inv H | discriminate H] end
  | match goal with H : _ |- _ => solve [inv H | discriminate H] end ].

(* open cstate; the parser's tokens destructed, the current type an int *)
Ltac open_cstate :=
  unfold cstate;
  let j := fresh "j" in let line := fresh "line" in let ps := fresh "ps" in
  let t := fresh "t" in let stk := fresh "stk" in
  Intros j line ps t stk;
  let cur := fresh "cur" in let prev := fresh "prev" in
  let he := fresh "he" in let pm := fresh "pm" in
  destruct ps as [cur [prev [he pm]]];
  let cty := fresh "cty" in let cst := fresh "cst" in
  let clen := fresh "clen" in let cln := fresh "cln" in
  destruct cur as [cty [cst [clen cln]]];
  let pty := fresh "pty" in let pst := fresh "pst" in
  let plen := fresh "plen" in let pln := fresh "pln" in
  destruct prev as [pty [pst [plen pln]]];
  match goal with H : parser_in _ _ _ _ _ _ _ _ |- _ =>
    let H1 := fresh "Ptc" in
    assert (H1 := H); unfold parser_in, tok_typed in H1;
    destruct H1 as [? [? [[? [? [? ?]]] [[? [? [? ?]]] _]]]]
  end.

Ltac close_cstate :=
  match goal with |- context [data_at Ews tParser ?ps (?gv _parser)] =>
  match goal with |- context [scanner_at gv ?base ?i ?j ?line] =>
  match goal with |- context [cstring ?sh ?s base] =>
  match goal with |- context [compilers gv ?U s base i ?cs _] =>
  match goal with |- context [classes ?ccs _] =>
  match goal with |- context [vmw gv U (fns cs ++ ?L) [] ?t ?stk] =>
  match goal with H : parser_in gv s base ?pv ?cv i j ps |- _ =>
    sep_apply (cstate_fold gv U sh s base cs ccs L pv cv i j line ps t stk)
  end end end end end end end.

(* ---------- the head compiler ---------- *)

(* c: the compiler's (struct, hinfo) pair, as in the chain *)
Definition chead_ok (gv : globals) (U : universe) (s : list byte) (base : val) (i n : Z)
    (f : val) (c : val * hinfo) (ty : Z) (locs : list (reptype tLocal)) (lc : Z)
    (ups : list (reptype tUpv)) (sd ar uc : Z) (bs : list Z) : Prop :=
  0 <= ty <= 3 /\ 1 <= lc <= 256 /\ Zlength locs = 256 /\
  Zlength ups = 256 /\ 0 <= sd <= i + 1 /\ ar <= i + 1 /\ Zlength bs = n /\
  In (f, 3) U /\ snd c = (sd, (lc, ar)) /\ loc_depth (Znth 0 locs) = vint 0 /\
  (forall a, 0 <= a < lc -> local_in gv s base (Znth a locs)) /\
  (forall a, 0 <= a < uc -> upv_in (Znth a ups)).

Definition cpieces (gv : globals) (U : universe) (sh : share) (s : list byte) (base c f : val)
    (cs : list centry) (ccs : list (val * bool)) (L : list val) (ps : reptype tParser) (i j line t : Z)
    (stk : list (reptype tValue)) (ty : Z) (locs : list (reptype tLocal)) (lc : Z)
    (ups : list (reptype tUpv)) (sd : Z) : mpred :=
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) c (gv _current) *
  @data_at CompSpecs Tsh tCompiler (cur_ptr cs, (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) c *
  compilers gv U s base i cs (cur_ptr cs) *
  data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) * classes ccs (cls_ptr ccs) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
  vmw gv U (f :: fns cs ++ L) [] t stk.

Lemma cstate_open1 : forall gv U sh s base (c : val * hinfo) f n cs ccs L pv cv i,
  cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i |--
  EX j : Z, EX line : Z, EX ps : reptype tParser, EX t : Z, EX stk : list (reptype tValue),
  EX ty : Z, EX locs : list (reptype tLocal), EX lc : Z, EX ups : list (reptype tUpv), EX sd : Z,
  EX ar : Z, EX uc : Z, EX nm : val, EX bs : list Z, EX ls : list Z, EX cap : Z,
  EX code : val, EX lines : val, EX vals : list (reptype tValue), EX vcap : Z, EX varr : val,
  !! (readable_share sh /\ scanner_ok s i j line /\ parser_in gv s base pv cv i j ps /\
      chead_ok gv U s base i n f c ty locs lc ups sd ar uc bs) &&
  (cpieces gv U sh s base (fst c) f cs ccs L ps i j line t stk ty locs lc ups sd *
   fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr).
Proof.
  intros. destruct c as [c h]. unfold cstate. Intros j line ps t stk.
  simpl compilers.
  Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
  Exists j line ps t stk ty locs lc ups sd. Exists ar uc nm bs ls cap code lines vals vcap varr.
  unfold cpieces, chead_ok. simpl cur_ptr. simpl fns. simpl fst. simpl snd.
  entailer!.
  all: simpl app; apply derives_refl.
Qed.

Lemma cstate_close1 : forall gv U sh s base (c : val * hinfo) f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  chead_ok gv U s base i n f c ty locs lc ups sd ar uc bs ->
  cpieces gv U sh s base (fst c) f cs ccs L ps i j line t stk ty locs lc ups sd *
  fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr
  |-- cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i.
Proof.
  intros. destruct c as [c h]. unfold cstate, cpieces, chead_ok in *. decompose [and] H2.
  Exists j line ps t stk.
  simpl compilers. simpl cur_ptr. simpl fns. simpl fst in *. simpl snd in *.
  Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr.
  entailer!.
  all: simpl app; apply derives_refl.
Qed.

Definition fb_ok (U : universe) (ar uc : Z) (nm : val) (vals : list (reptype tValue)) (cap vcap : Z) : Prop :=
  0 <= ar <= Int.max_signed /\ 0 <= uc <= 256 /\ null_or U 6 nm /\
  Forall (value_in U) vals /\ cap <= MAXCAP /\ vcap <= MAXCAP.

Lemma cstate_close1u : forall gv U sh s base (c : val * hinfo) f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  chead_ok gv U s base i n f c ty locs lc ups sd ar uc bs ->
  fb_ok U ar uc nm vals cap vcap ->
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) (fst c) (gv _current) *
  @data_at CompSpecs Tsh tCompiler (cur_ptr cs, (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) (fst c) *
  compilers gv U s base i cs (cur_ptr cs) *
  data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) * classes ccs (cls_ptr ccs) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
  vm_state gv U (f :: fns cs ++ L) [] t stk * lits gv * stdio gv * mem_mgr gv *
  malloc_token Ews (tarray tFunction 1) f * data_at Ews tObj (vint 3, next_of f U) f *
  field_at Ews tFunction (DOT _arity) (vint ar) f *
  field_at Ews tFunction (DOT _upvalueCount) (vint uc) f *
  field_at Ews tFunction (DOT _name) nm f *
  field_at Ews tFunction (DOT _chunk) (chunk_val bs ls cap code lines vals vcap varr) f *
  chunk_heap bs ls cap code lines vals vcap varr
  |-- cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i.
Proof.
  intros. eapply derives_trans; [| apply (cstate_close1 gv U sh s base c f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr); auto].
  unfold cpieces, fun_node, fun_body, vmw, fb_ok in *.
  rewrite prop_true_andp by auto. cancel.
Qed.

(* the head's bounds, from cstate *)
Lemma cstate_hfacts : forall gv U sh s base (c : val * hinfo) f n cs ccs L pv cv i,
  cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i |--
  !! (0 <= fst (snd c) <= i + 1 /\ 1 <= fst (snd (snd c)) <= 256 /\ snd (snd (snd c)) <= i + 1 /\
      0 <= i /\ i < Int.max_signed /\ 0 <= n).
Proof.
  intros. sep_apply cstate_open1.
  Intros j line ps t stk ty locs lc ups sd. Intros ar uc nm bs ls cap code lines vals vcap varr.
  apply prop_right. unfold chead_ok, scanner_ok in *. decompose [and] H2.
  match goal with Hc : snd c = _ |- _ => rewrite Hc end. simpl.
  subst n. pose proof (Zlength_nonneg bs). lia.
Qed.

Lemma chunk_field_eq : forall (v : reptype tChunk) f,
  data_at Ews tChunk v (field_address tFunction (DOT _chunk) f) =
  field_at Ews tFunction (DOT _chunk) v f.
Proof. intros. rewrite field_at_data_at. reflexivity. Qed.

Lemma body_emitByte :semax_body Vprog Gprog f_emitByte emitByte_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, c, f, n, cs, ccs, L, true, true, i).
  sep_apply cstate_open1.
  Intros j line ps t stk ty locs lc ups sd. Intros ar uc nm bs ls cap code lines vals vcap varr.
  destruct ps as [cur [[pty [pst [plen pln]]] [he pm]]].
  assert (Hpl : tc_val tint pln) by (unfold parser_in, tok_typed in *; tauto).
  destruct pln; try contradiction. rewrite <- (Int.repr_signed i0).
  unfold cpieces. Intros.
  forward.
  unfold fun_node, fun_body, vmw. Intros.
  rewrite <- chunk_field_eq.
  forward_call (field_address tFunction (DOT _chunk) f, bs, ls, cap, code, lines, vals, vcap, varr,
                b, Int.signed i0, gv).
  Intros vret. destruct vret as [[cap' code'] lines'].
  simpl fst in *. simpl snd in *.
  rewrite chunk_field_eq.
  sep_apply (cstate_close1u gv U sh s base c f (n + 1) cs ccs L true true i j line
    (cur, ((pty, (pst, (plen, Vint (Int.repr (Int.signed i0))))), (he, pm))) t stk
    ty locs lc ups sd ar uc nm (bs ++ [b]) (ls ++ [Int.signed i0]) cap' code' lines' vals vcap varr).
  - unfold chead_ok in *. rewrite Zlength_app, Zlength_cons, Zlength_nil. intuition lia.
  - unfold fb_ok. intuition lia.
  - entailer!.
Qed.

(* ---------- simple wrappers ---------- *)

Lemma cstate_ps_fold : forall gv U sh s base cs ccs L pv cv i j line ps t stk,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
    data_at Ews (tptr tCompiler) (cur_ptr cs) (gv _current) *
    compilers gv U s base i cs (cur_ptr cs) *
    data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) *
    classes ccs (cls_ptr ccs) *
    data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
    vmw gv U (fns cs ++ L) [] t stk
  |-- cstate_ps gv U sh s base cs ccs L pv cv i ps.
Proof. intros. unfold cstate_ps. Exists j line t stk. entailer!. Qed.

Ltac close_cstate_ps :=
  match goal with |- context [data_at Ews tParser ?ps (?gv _parser)] =>
  match goal with |- context [scanner_at gv ?base ?i ?j ?line] =>
  match goal with |- context [cstring ?sh ?s base] =>
  match goal with |- context [compilers gv ?U s base i ?cs _] =>
  match goal with |- context [classes ?ccs _] =>
  match goal with |- context [vmw gv U (fns cs ++ ?L) [] ?t ?stk] =>
  match goal with H : parser_in gv s base ?pv ?cv i j ps |- _ =>
    sep_apply (cstate_ps_fold gv U sh s base cs ccs L pv cv i j line ps t stk)
  end end end end end end end.

Lemma body_check : semax_body Vprog Gprog f_check check_spec.
Proof.
  start_function.
  unfold cstate_ps. Intros j line t stk.
  destruct ps as [[cty [cst [clen cln]]] [prev [he pm]]].
  match goal with H : parser_in _ _ _ _ _ _ _ _ |- _ =>
    assert (Hp := H); unfold parser_in, tok_typed in Hp;
    destruct Hp as [? [? [[? [? [? ?]]] _]]] end.
  destruct cty; try contradiction.
  forward. forward.
  Exists (Int.eq i0 (Int.repr ty)).
  assert (Hiff : Int.eq i0 (Int.repr ty) = true <-> tok_type (Vint i0, (cst, (clen, cln))) = vint ty).
  { unfold tok_type; simpl. split; intro E.
    - apply Int.same_if_eq in E. subst. reflexivity.
    - inv E. apply Int.eq_true. }
  unfold cstate_ps. Exists j line t stk.
  entailer!.
  destruct (Int.eq i0 (Int.repr ty)); reflexivity.
Qed.

Lemma body_match : semax_body Vprog Gprog f_match match_spec.
Proof.
  start_function.
  sep_apply (cstate_ps_in gv U sh s base cs ccs L pv true i). Intros ps.
  forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i, ty, ps).
  Intros r. destruct r.
  - forward_if; [dead_br|].
    forward_call (gv, U, sh, s, base, cs, ccs, L, pv, true, i, ps).
    Intros vr. destruct vr as [i' ps']. cbn [fst snd] in *.
    match goal with Hc : true = true <-> tok_type (fst ps) = vint ty,
                    Ha : true = true -> forall k, 0 <= k < 40 -> tok_type (fst ps) = vint k -> _ |- _ =>
      assert (Hlt : 0 <= ty < 38 -> i < i')
        by (intros Hty; apply (Ha eq_refl ty); [lia | apply Hc; reflexivity | lia | lia]) end.
    forward. Exists true i'.
    sep_apply (cstate_ps_out gv U sh s base cs ccs L true true i' ps').
    entailer!.
  - forward_if; [|dead_br].
    forward. Exists false i.
    sep_apply (cstate_ps_out gv U sh s base cs ccs L pv true i ps).
    entailer!.
Qed.

(* advance from cstate, back to cstate *)
Ltac call_advance :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv ?cv ?i] =>
    sep_apply (cstate_ps_in gv U sh s base cs ccs L pv cv i);
    let ps := fresh "ps" in Intros ps;
    forward_call (gv, U, sh, s, base, cs, ccs, L, pv, cv, i, ps);
    let vr := fresh "vr" in let i' := fresh "i" in let ps' := fresh "ps" in
    Intros vr; destruct vr as [i' ps']; cbn [fst snd] in *;
    sep_apply (cstate_ps_out gv U sh s base cs ccs L cv true i' ps')
  end.

Lemma body_consume : semax_body Vprog Gprog f_consume consume_spec.
Proof.
  start_function.
  open_cstate.
  destruct cty; try contradiction.
  forward.
  close_cstate.
  forward_if.
  - call_advance. forward.
    match goal with |- context [cstate _ _ _ _ _ _ _ _ true true ?i2] => Exists i2 end.
    entailer!.
  - sep_apply (cstate_ps_in gv U sh s base cs ccs L true true i). Intros ps0.
    forward_call (gv, U, sh, s, base, cs, ccs, L, true, i, m, ms, ps0).
    Intros vr. sep_apply cstate_ps_out.
    Exists i. entailer!.
Qed.

Lemma body_emitBytes : semax_body Vprog Gprog f_emitBytes emitBytes_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, c, f, n, cs, ccs, L, i, b1).
  forward_call (gv, U, sh, s, base, c, f, n + 1, cs, ccs, L, i, b2).
  replace (n + 1 + 1) with (n + 2) by lia. entailer!.
Qed.

Lemma body_error : semax_body Vprog Gprog f_error error_spec.
Proof.
  start_function.
  sep_apply (cstate_ps_in gv U sh s base cs ccs L true cv i). Intros ps.
  forward_call (gv, U, sh, s, base, cs, ccs, L, true, cv, i, false, m, ms, ps).
  Intros vr.
  sep_apply cstate_ps_out. entailer!.
Qed.

Lemma body_errorAtCurrent : semax_body Vprog Gprog f_errorAtCurrent errorAtCurrent_spec.
Proof.
  start_function.
  assert_PROP (field_compatible tParser [] (gv _parser)) as FC.
  { unfold cstate_ps. Intros j line t stk. entailer!. }
  forward_call (gv, U, sh, s, base, cs, ccs, L, pv, true, i, true, m, ms, ps).
  2: { let vr := fresh "vr" in Intros vr; destruct vr as [he pm]; Exists he pm; entailer!. }
  simpl. rewrite field_address_offset by auto with field_compatible.
  intros. apply prop_right. reflexivity.
Qed.

Lemma body_expression : semax_body Vprog Gprog f_expression expression_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i, 1).
  entailer!.
Qed.

Lemma body_grouping : semax_body Vprog Gprog f_grouping grouping_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, cs, ccs, L, true, i).
  unfold cpost_e at 1. Intros U1 cs1 i1.
  forward_call (gv, U1, sh, s, base, cs1, ccs, L, i1, 1, gv ___stringlit_20, lit_of ___stringlit_20).
  { lit_ok. }
  Intros i2.
  entailer!. cpost_done.
Qed.

(* ---------- the head compiler, piece by piece ---------- *)

Lemma cstate_close1p : forall gv U sh s base (c : val * hinfo) f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  chead_ok gv U s base i n f c ty locs lc ups sd ar uc bs ->
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) (fst c) (gv _current) *
  @data_at CompSpecs Tsh tCompiler (cur_ptr cs, (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) (fst c) *
  compilers gv U s base i cs (cur_ptr cs) *
  data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) * classes ccs (cls_ptr ccs) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
  vmw gv U (f :: fns cs ++ L) [] t stk *
  fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr
  |-- cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i.
Proof.
  intros. eapply derives_trans; [| apply (cstate_close1 gv U sh s base c f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr); auto].
  unfold cpieces. cancel.
Qed.

(* ---------- generic call tactics ---------- *)

Ltac head_stmt := match goal with
  | |- semax _ _ (Ssequence (Ssequence ?c _) _) _ => c
  | |- semax _ _ (Ssequence ?c _) _ => c
  | |- semax _ _ ?c _ => c end.

Ltac cstart := match goal with H : ?cs <> [] |- _ =>
  is_var cs; let c0 := fresh "c" in let f0 := fresh "f" in let n0 := fresh "n" in let r0 := fresh "r" in
  destruct cs as [|[c0 [f0 n0]] r0]; [contradiction|] end.

(* after a call: its cpost (or cpost_e) opened; the new head c1 keeps the
   old head's pointer, depth and arity (fst c1 = fst c ...), or is c *)
Ltac unfold_pre_cpost :=
  let unf R := lazymatch R with
    | context [cpost_e _ _ _ _ _ _ _ _ _] => unfold cpost_e at 1
    | context [cpost _ _ _ _ _ _ _ _ _] => unfold cpost at 1
    end in
  lazymatch goal with
  | |- semax _ (PROPx _ (LOCALx _ (SEPx ?R))) _ _ => unf R
  | |- ENTAIL _, PROPx _ (LOCALx _ (SEPx ?R)) |-- _ => unf R
  | |- _ => first [unfold cpost_e at 1 | unfold cpost at 1]
  end.

Ltac open_cpost :=
  unfold_pre_cpost;
  let U' := fresh "U" in let cs' := fresh "cs" in let i' := fresh "i" in
  Intros U' cs' i';
  match goal with
  | H : cs_ext ((?c, (?f, ?n)) :: ?r) cs' |- _ =>
    let c1 := fresh "c" in let f1 := fresh "f" in let n1 := fresh "n" in let r1 := fresh "r" in
    destruct cs' as [|[c1 [f1 n1]] r1]; [contradiction H | ];
    simpl in H; destruct H as [? [? [? [? [? ?]]]]]; subst f1 r1
  | H : cs_ext_e ((?c, (?f, ?n)) :: ?r) cs' |- _ =>
    let c1 := fresh "c" in let f1 := fresh "f" in let n1 := fresh "n" in let r1 := fresh "r" in
    destruct cs' as [|[c1 [f1 n1]] r1]; [contradiction H | ];
    simpl in H; destruct H as [? [? [? ?]]]; subst c1 f1 r1
  end.

Ltac cfinish :=
  try (match goal with |- semax _ _ _ _ => forward end);
  entailer!;
  cpost_fin_any.

Ltac call_cvoid0 :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i) end; open_cpost.

Ltac call_cvoidpv :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i) end; open_cpost.

Ltac call_prec :=
  let st := head_stmt in
  match st with Scall None (Evar _parsePrecedence _) (Econst_int (Int.repr ?pr) _ :: nil) =>
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i, pr) end end; open_cpost.

Ltac call_consume :=
  let st := head_stmt in
  match st with Scall None (Evar _consume _) (Econst_int (Int.repr ?ty) _ :: Evar ?id _ :: nil) =>
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, ty, gv id, lit_of id);
    [ first [lit_ok | split; [lia | lit_ok]] | ]
  end end;
  let i' := fresh "i" in Intros i'.

Ltac call_emit :=
  let st := head_stmt in
  match st with Scall None (Evar _emitByte _) (Econst_int (Int.repr ?b) _ :: nil) =>
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, b) end end.

Ltac call_emits :=
  let st := head_stmt in
  match st with Scall None (Evar _emitBytes _) (Econst_int (Int.repr ?b1) _ :: Econst_int (Int.repr ?b2) _ :: nil) =>
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, b1, b2) end end.

(* ---------- statements ---------- *)

Lemma body_printStatement : semax_body Vprog Gprog f_printStatement printStatement_spec.
Proof.
  start_function. cstart.
  call_cvoidpv. call_consume. call_emit. cfinish.
Qed.

Lemma body_expressionStatement : semax_body Vprog Gprog f_expressionStatement expressionStatement_spec.
Proof.
  start_function. cstart.
  call_cvoidpv. call_consume. call_emit. cfinish.
Qed.

Lemma body_emitReturn : semax_body Vprog Gprog f_emitReturn emitReturn_spec.
Proof.
  start_function.
  sep_apply cstate_open1.
  Intros j line ps t stk ty locs lc ups sd. Intros ar uc nm bs ls cap code lines vals vcap varr.
  unfold cpieces. Intros.
  forward. forward.
  sep_apply (cstate_close1p gv U sh s base c f n cs ccs L true true i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr).
  all: try (solve [auto]).
  forward_if (EX n' : Z, PROP (n + 1 <= n' <= n + 2) LOCAL (gvars gv)
    SEP (cstate gv U sh s base ((c, (f, n')) :: cs) ccs L true true i)).
  - call_emits. Exists (n + 2). entailer!.
  - call_emit. Exists (n + 1). entailer!.
  - Intros n'. call_emit. Exists (n' + 1). entailer!.
Qed.

Lemma cstate_close1v : forall gv U sh s base (c : val * hinfo) f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  chead_ok gv U s base i n f c ty locs lc ups sd ar uc bs ->
  fb_ok U ar uc nm vals cap vcap ->
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) (fst c) (gv _current) *
  @data_at CompSpecs Tsh tCompiler (cur_ptr cs, (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) (fst c) *
  compilers gv U s base i cs (cur_ptr cs) *
  data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) * classes ccs (cls_ptr ccs) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
  vmw gv U (f :: fns cs ++ L) [] t stk *
  malloc_token Ews (tarray tFunction 1) f * data_at Ews tObj (vint 3, next_of f U) f *
  field_at Ews tFunction (DOT _arity) (vint ar) f *
  field_at Ews tFunction (DOT _upvalueCount) (vint uc) f *
  field_at Ews tFunction (DOT _name) nm f *
  data_at Ews tChunk (chunk_val bs ls cap code lines vals vcap varr) (field_address tFunction (DOT _chunk) f) *
  chunk_heap bs ls cap code lines vals vcap varr
  |-- cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i.
Proof.
  intros. eapply derives_trans; [| apply (cstate_close1 gv U sh s base c f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr); auto].
  unfold cpieces, fun_node, fun_body, fb_ok in *. rewrite chunk_field_eq.
  rewrite prop_true_andp by auto. cancel.
Qed.

Ltac open_head :=
  sep_apply cstate_open1;
  let j := fresh "j" in let line := fresh "line" in let ps := fresh "ps" in
  let t := fresh "t" in let stk := fresh "stk" in let ty := fresh "ty" in
  let locs := fresh "locs" in let lc := fresh "lc" in let ups := fresh "ups" in
  let sd := fresh "sd" in let ar := fresh "ar" in let uc := fresh "uc" in
  let nm := fresh "nm" in let bs := fresh "bs" in let ls := fresh "ls" in
  let cap := fresh "cap" in let code := fresh "code" in let lines := fresh "lines" in
  let vals := fresh "vals" in let vcap := fresh "vcap" in let varr := fresh "varr" in
  Intros j line ps t stk ty locs lc ups sd; Intros ar uc nm bs ls cap code lines vals vcap varr;
  unfold cpieces; Intros.

Ltac open_chunk :=
  unfold fun_node, fun_body; Intros; rewrite <- chunk_field_eq;
  match goal with |- context [chunk_heap ?bs ?ls ?cap _ _ _ _ _] =>
    assert_PROP (Zlength ls = Zlength bs /\ Zlength bs <= cap <= Int.max_signed /\
      Forall (fun b => 0 <= b <= Byte.max_unsigned) bs /\
      Forall (fun l => Int.min_signed <= l <= Int.max_signed) ls)
      by (unfold chunk_heap; entailer!)
  end.

Ltac count_addr :=
  match goal with |- context [data_at Ews tChunk _ (field_address tFunction (DOT _chunk) ?f)] =>
  assert_PROP (offset_val 0 (field_address tFunction (DOT _chunk) f) =
               field_address tChunk (DOT _count) (field_address tFunction (DOT _chunk) f));
  [ entailer!; rewrite (field_address_offset tChunk) by auto with field_compatible;
    change (nested_field_offset tChunk (DOT _count)) with 0;
    rewrite ?isptr_offset_val_zero by (eapply field_compatible_isptr; eauto); reflexivity | ]
  end.

Ltac close_chunk :=
  match goal with |- context [data_at Ews tParser ?ps (?gv _parser)] =>
  match goal with |- context [scanner_at gv ?base ?i ?j ?line] =>
  match goal with |- context [cstring ?sh ?s base] =>
  match goal with |- context [@data_at _ Tsh tCompiler (?enc, (?f, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) ?cp] =>
  match goal with |- context [compilers gv ?U s base i ?cs _] =>
  match goal with |- context [classes ?ccs _] =>
  match goal with |- context [vmw gv U (f :: fns cs ++ ?L) [] ?t ?stk] =>
  match goal with |- context [field_at Ews tFunction (DOT _arity) (vint ?ar) f] =>
  match goal with |- context [field_at Ews tFunction (DOT _upvalueCount) (vint ?uc) f] =>
  match goal with |- context [field_at Ews tFunction (DOT _name) ?nm f] =>
  match goal with |- context [chunk_heap ?bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
  match goal with H : parser_in gv s base ?pv ?cv i j ps |- _ =>
  match goal with H : chead_ok gv U s base i ?n f ?c ty locs lc ups sd ar uc bs |- _ =>
    sep_apply (cstate_close1v gv U sh s base c f n cs ccs L pv cv i
      j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr);
    try (solve [auto]);
    try (solve [unfold fb_ok; repeat split; first [assumption | lia | tauto]])
  end end end end end end end end end end end end end.

Lemma body_emitJump : semax_body Vprog Gprog f_emitJump emitJump_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, c, f, n, cs, ccs, L, i, a).
  forward_call (gv, U, sh, s, base, c, f, n + 1, cs, ccs, L, i, 255).
  forward_call (gv, U, sh, s, base, c, f, n + 1 + 1, cs, ccs, L, i, 255).
  forward_call (gv, U, sh, s, base, c, f, n + 1 + 1 + 1, cs, ccs, L, true, true, i).
  open_head. open_chunk.
  count_addr.
  forward.
  forward.
  match goal with H : chead_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    assert (Hz := H); unfold chead_ok in Hz; decompose [and] Hz end.
  close_chunk.
  replace (n + 1 + 1 + 1) with (n + 3) by lia.
  entailer!.
  unfold chunk_val. simpl. rewrite sub_repr. do 2 f_equal. lia.
Qed.

Lemma cstate_n : forall gv U sh s base c f n cs ccs L pv cv i,
  cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i |-- !! (0 <= n).
Proof.
  intros. sep_apply cstate_open1.
  Intros j line ps t stk ty locs lc ups sd. Intros ar uc nm bs ls cap code lines vals vcap varr.
  apply prop_right. unfold chead_ok in *. decompose [and] H2. subst. apply Zlength_nonneg.
Qed.

Ltac get_n := match goal with |- context [cstate _ _ _ _ _ ((_, (_, ?n)) :: _) _ _ _ _ _] =>
  assert_PROP (0 <= n) by (sep_apply cstate_n; entailer!) end.

Ltac side1 := try (solve [split; lia | lia]).

Lemma body_and_ : semax_body Vprog Gprog f_and_ and__spec.
Proof.
  start_function. cstart. get_n.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, 26) end.
  call_emit. call_prec.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n')) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n', r, ccs, L, i, n + 1) end.
  all: side1.
  cfinish.
Qed.

Lemma body_or_ : semax_body Vprog Gprog f_or_ or__spec.
Proof.
  start_function. cstart. get_n.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, 26) end.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, 25) end.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n')) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n', r, ccs, L, i, n + 1) end.
  all: side1.
  call_emit. call_prec.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n')) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n', r, ccs, L, i, n + 3 + 1) end.
  all: side1.
  cfinish.
Qed.

Ltac call_jump :=
  let st := head_stmt in
  match st with Scall _ (Evar _emitJump _) (Econst_int (Int.repr ?a) _ :: nil) =>
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, a) end end.

Ltac call_patch :=
  let st := head_stmt in
  match st with Scall None (Evar _patchJump _) (Etempvar ?x _ :: nil) =>
  match goal with |- context [temp x (vint ?a)] =>
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, a) end end end.

Ltac cbranch :=
  try (match goal with |- semax _ _ _ _ => forward end);
  entailer!; cpost_fin_any.

Lemma body_literal : semax_body Vprog Gprog f_literal literal_spec.
Proof.
  start_function.
  open_cstate. destruct pty; try contradiction.
  forward.
  close_cstate. cstart.
  replace (Vint i0) with (vint (Int.signed i0)) by (rewrite Int.repr_signed; auto).
  forward_if.
  - call_emit. cbranch.
  - call_emit. cbranch.
  - call_emit. cbranch.
  - cbranch.
Qed.

Lemma body_unary : semax_body Vprog Gprog f_unary unary_spec.
Proof.
  start_function.
  open_cstate. destruct pty; try contradiction.
  forward.
  close_cstate. cstart.
  replace (Vint i0) with (vint (Int.signed i0)) by (rewrite Int.repr_signed; auto).
  call_prec.
  forward_if.
  - call_emit. cbranch.
  - call_emit. cbranch.
  - cbranch.
Qed.

Lemma body_ifStatement : semax_body Vprog Gprog f_ifStatement ifStatement_spec.
Proof.
  start_function. cstart. get_n.
  call_consume. call_cvoidpv. call_consume.
  call_jump. all: side1.
  call_emit. call_cvoidpv.
  call_jump. all: side1.
  call_patch. all: side1.
  call_emit.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, true, i, 24) end.
  let b := fresh "b" in let i' := fresh "i" in let vr := fresh "vr" in
  Intros vr; destruct vr as [b i']; cbn [fst snd] in *;
  try (replace (if b then true else true) with true by (destruct b; auto)).
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
  match goal with |- context [temp _elseJump (vint ?a)] =>
  forward_if (PROP () LOCAL (temp _elseJump (vint a); gvars gv)
    SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i)) end end.
  - match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
      forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i) end.
    entailer!.
  - forward. entailer!. apply cstate_cpost.
  - open_cpost. call_patch. all: side1. cfinish.
Qed.

Ltac chead_facts :=
  match goal with H : chead_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    let Hz := fresh "Hz" in assert (Hz := H); unfold chead_ok in Hz; decompose [and] Hz end.

(* read the head function's chunk count (into the temp the code sets) *)
Ltac read_count :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L ?pv ?cv ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, pv, cv, i) end;
  open_head; open_chunk; count_addr; forward; chead_facts; close_chunk.

(* read current->type *)
Ltac read_type :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L ?pv ?cv ?i] =>
  sep_apply cstate_open1;
  let j := fresh "j" in let line := fresh "line" in let ps := fresh "ps" in
  let t := fresh "t" in let stk := fresh "stk" in let ty := fresh "ty" in
  let locs := fresh "locs" in let lc := fresh "lc" in let ups := fresh "ups" in
  let sd := fresh "sd" in let ar := fresh "ar" in let uc := fresh "uc" in
  let nm := fresh "nm" in let bs := fresh "bs" in let ls := fresh "ls" in
  let cap := fresh "cap" in let code := fresh "code" in let lines := fresh "lines" in
  let vals := fresh "vals" in let vcap := fresh "vcap" in let varr := fresh "varr" in
  Intros j line ps t stk ty locs lc ups sd; Intros ar uc nm bs ls cap code lines vals vcap varr;
  unfold cpieces; Intros; forward; forward;
  sep_apply (cstate_close1p gv U sh s base c f n r ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr);
  try (solve [auto])
  end.

Ltac call_error :=
  let st := head_stmt in
  match st with Scall None (Evar _error _) (Evar ?id _ :: nil) =>
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true ?cv ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, cv, i, gv id, lit_of id); try lit_ok end end.

Ltac fc_match ty :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i, ty) end;
  let b := fresh "b" in let i' := fresh "i" in let vr := fresh "vr" in
  Intros vr; destruct vr as [b i']; cbn [fst snd] in *.

Ltac fc_check ty :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
    sep_apply (cstate_ps_in gv U sh s base cs ccs L pv true i);
    let ps := fresh "ps" in Intros ps;
    forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i, ty, ps);
    let b := fresh "b" in Intros b;
    sep_apply (cstate_ps_out gv U sh s base cs ccs L pv true i ps) end.

(* the head's (scopeDepth, (localCount, arity)) equal to the opened fields *)
Ltac hinfo_eq := repeat match goal with
  | H : snd (?c, (?d, (?l, ?a))) = (?sd, (?lc, ?ar)) |- _ => cbn [snd] in H
  | H : (?d, (?l, ?a)) = (?sd, (?lc, ?ar)) |- _ =>
      let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
      injection H as E1 E2 E3; try subst sd; try subst lc; try subst ar
  end.

Lemma byte_hi : forall x, 0 <= x <= Int.max_signed ->
  Int.and (Int.shr (Int.repr x) (Int.repr 8)) (Int.repr 255) = Int.repr (Z.land (Z.shiftr x 8) 255).
Proof.
  intros. unfold Int.and, Int.shr. rewrite Int.signed_repr by rep_lia.
  rewrite (Int.unsigned_repr 8) by rep_lia.
  rewrite (Int.unsigned_repr 255) by rep_lia.
  rewrite Int.unsigned_repr. reflexivity.
  assert (0 <= Z.shiftr x 8 <= x).
  { rewrite Z.shiftr_div_pow2 by lia. split. apply Z.div_pos; lia.
    apply Z.div_le_upper_bound; [lia|]. change (2 ^ 8) with 256. lia. }
  rep_lia.
Qed.

Lemma byte_lo : forall x, 0 <= x <= Int.max_signed ->
  Int.and (Int.repr x) (Int.repr 255) = Int.repr (Z.land x 255).
Proof.
  intros. unfold Int.and. rewrite !Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma cast_arg : forall i z, i = Int.repr z ->
  Vint (Int.zero_ext 8 i) = vint (Zbits.Zzero_ext 8 (Int.unsigned (Int.repr z))).
Proof. intros; subst; reflexivity. Qed.

Ltac arg8 := entailer!; simpl;
  repeat match goal with |- _ :: _ = _ :: _ => f_equal end;
  apply cast_arg; first [apply byte_hi | apply byte_lo]; rep_lia.

Lemma zext8_range : forall z, 0 <= Zbits.Zzero_ext 8 z <= Byte.max_unsigned.
Proof.
  intros. rewrite Zbits.Zzero_ext_mod by lia.
  pose proof (Z.mod_pos_bound z (two_p 8)). change (two_p 8) with 256 in *. rep_lia.
Qed.

Lemma body_emitLoop : semax_body Vprog Gprog f_emitLoop emitLoop_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, c, f, n, cs, ccs, L, i, 27).
  forward_call (gv, U, sh, s, base, c, f, n + 1, cs, ccs, L, true, true, i).
  open_head. open_chunk. count_addr. forward. chead_facts.
  unfold MAXCAP in *.
  forward.
  close_chunk.
  forward_if (PROP () LOCAL (temp _offset (vint (n + 1 - a + 2)); gvars gv)
    SEP (cstate gv U sh s base ((c, (f, n + 1)) :: cs) ccs L true true i)).
  - call_error. entailer!.
  - forward. entailer!.
  - forward_call (gv, U, sh, s, base, c, f, n + 1, cs, ccs, L, i,
      Zbits.Zzero_ext 8 (Int.unsigned (Int.repr (Z.land (Z.shiftr (n + 1 - a + 2) 8) 255)))).
    all: try apply zext8_range.
    { arg8. }
    forward_call (gv, U, sh, s, base, c, f, n + 1 + 1, cs, ccs, L, i,
      Zbits.Zzero_ext 8 (Int.unsigned (Int.repr (Z.land (n + 1 - a + 2) 255)))).
    all: try apply zext8_range.
    all: try (solve [arg8]).
    replace (n + 1 + 1 + 1) with (n + 3) by lia. entailer!.
Qed.

Lemma if_tt : forall x : bool, (if x then true else true) = true.
Proof. destruct x; auto. Qed.
Lemma if_t : forall x : bool, (if true then true else x) = true.
Proof. auto. Qed.
Lemma if_f : forall x : bool, (if false then true else x) = x.
Proof. auto. Qed.

Ltac case_bool := match goal with
 | H : typed_true _ ?e |- _ => match e with context [?b] => is_var b;
     match type of b with bool => destruct b; try (solve [dead_br]) end end
 | H : typed_false _ ?e |- _ => match e with context [?b] => is_var b;
     match type of b with bool => destruct b; try (solve [dead_br]) end end end;
 rewrite ?if_tt, ?if_t, ?if_f.

Ltac call_loop := let st := head_stmt in
  match st with Scall None (Evar _emitLoop _) (Etempvar ?x _ :: nil) =>
  match goal with |- context [temp x (vint ?a)] =>
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, a) end end end.

Ltac close_cstate_L L :=
  match goal with |- context [data_at Ews tParser ?ps (?gv _parser)] =>
  match goal with |- context [scanner_at gv ?base ?i ?j ?line] =>
  match goal with |- context [cstring ?sh ?s base] =>
  match goal with |- context [compilers gv ?U s base i ?cs _] =>
  match goal with |- context [classes ?ccs _] =>
  match goal with |- context [vmw gv U _ [] ?t ?stk] =>
  match goal with H : parser_in gv s base ?pv ?cv i j ps |- _ =>
    sep_apply (cstate_fold gv U sh s base cs ccs L pv cv i j line ps t stk)
  end end end end end end end.
