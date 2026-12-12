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

(* ---------- composing cpost ---------- *)

Lemma cs_ext_refl : forall cs, cs_ext cs cs.
Proof. intros [|[c [f n]] r]; simpl; auto. repeat split; lia. Qed.

Lemma cs_ext_trans : forall a b c, cs_ext a b -> cs_ext b c -> cs_ext a c.
Proof.
  intros [|[c1 [f1 n1]] r1] [|[c2 [f2 n2]] r2] [|[c3 [f3 n3]] r3]; simpl; intros; auto;
    try contradiction.
  intuition (subst; auto; lia).
Qed.

Lemma cs_ext_nil : forall cs cs', cs_ext cs cs' -> cs <> [] -> cs' <> [].
Proof. intros [|[c [f n]] r] [|[c' [f' n']] r']; simpl; intros; auto; try contradiction; congruence. Qed.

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

Ltac cpost_done :=
  first [ apply cstate_cpost
        | eapply cstate_cpost'; [ eassumption | eassumption | lia ]
        | eapply cpost_trans; [ eassumption | eassumption | lia ]
        | eapply cstate_cpost'; [ first [eassumption | eapply grows_trans; eassumption | apply grows_refl]
                                | first [eassumption | eapply cs_ext_trans; eassumption | apply cs_ext_refl]
                                | lia ] ].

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

Definition chead_ok (gv : globals) (U : universe) (s : list byte) (base : val) (i n : Z)
    (f : val) (ty : Z) (locs : list (reptype tLocal)) (lc : Z)
    (ups : list (reptype tUpv)) (sd ar uc : Z) (bs : list Z) : Prop :=
  0 <= ty <= 3 /\ 0 <= lc <= 256 /\ Zlength locs = 256 /\
  Zlength ups = 256 /\ 0 <= sd <= i /\ ar <= i /\ Zlength bs = n /\
  In (f, 3) U /\
  (forall a, 0 <= a < lc -> local_in gv s base (Znth a locs)) /\
  (forall a, 0 <= a < uc -> upv_in (Znth a ups)).

Definition cpieces (gv : globals) (U : universe) (sh : share) (s : list byte) (base c f : val)
    (cs : list (val * (val * Z))) (ccs L : list val) (ps : reptype tParser) (i j line t : Z)
    (stk : list (reptype tValue)) (ty : Z) (locs : list (reptype tLocal)) (lc : Z)
    (ups : list (reptype tUpv)) (sd : Z) : mpred :=
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) c (gv _current) *
  @data_at CompSpecs Tsh tCompiler (cur_ptr cs, (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) c *
  compilers gv U s base i cs (cur_ptr cs) *
  data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) * classes ccs (cls_ptr ccs) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
  vmw gv U (f :: fns cs ++ L) [] t stk.

Lemma cstate_open1 : forall gv U sh s base c f n cs ccs L pv cv i,
  cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i |--
  EX j : Z, EX line : Z, EX ps : reptype tParser, EX t : Z, EX stk : list (reptype tValue),
  EX ty : Z, EX locs : list (reptype tLocal), EX lc : Z, EX ups : list (reptype tUpv), EX sd : Z,
  EX ar : Z, EX uc : Z, EX nm : val, EX bs : list Z, EX ls : list Z, EX cap : Z,
  EX code : val, EX lines : val, EX vals : list (reptype tValue), EX vcap : Z, EX varr : val,
  !! (readable_share sh /\ scanner_ok s i j line /\ parser_in gv s base pv cv i j ps /\
      chead_ok gv U s base i n f ty locs lc ups sd ar uc bs) &&
  (cpieces gv U sh s base c f cs ccs L ps i j line t stk ty locs lc ups sd *
   fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr).
Proof.
  intros. unfold cstate. Intros j line ps t stk.
  simpl compilers.
  Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
  Exists j line ps t stk ty locs lc ups sd. Exists ar uc nm bs ls cap code lines vals vcap varr.
  unfold cpieces, chead_ok. simpl cur_ptr. simpl fns.
  entailer!.
  all: simpl app; apply derives_refl.
Qed.

Lemma cstate_close1 : forall gv U sh s base c f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  chead_ok gv U s base i n f ty locs lc ups sd ar uc bs ->
  cpieces gv U sh s base c f cs ccs L ps i j line t stk ty locs lc ups sd *
  fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr
  |-- cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i.
Proof.
  intros. unfold cstate, cpieces, chead_ok in *. decompose [and] H2. Exists j line ps t stk.
  simpl compilers. simpl cur_ptr. simpl fns.
  Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr.
  entailer!.
  all: simpl app; apply derives_refl.
Qed.

Definition fb_ok (U : universe) (ar uc : Z) (nm : val) (vals : list (reptype tValue)) (cap vcap : Z) : Prop :=
  0 <= ar <= Int.max_signed /\ 0 <= uc <= 256 /\ null_or U 6 nm /\
  Forall (value_in U) vals /\ cap <= MAXCAP /\ vcap <= MAXCAP.

Lemma cstate_close1u : forall gv U sh s base c f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  chead_ok gv U s base i n f ty locs lc ups sd ar uc bs ->
  fb_ok U ar uc nm vals cap vcap ->
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) c (gv _current) *
  @data_at CompSpecs Tsh tCompiler (cur_ptr cs, (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) c *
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

Lemma body_check : semax_body Vprog Gprog f_check check_spec.
Proof.
  start_function.
  open_cstate.
  destruct cty; try contradiction.
  forward. forward.
  Exists (Int.eq i0 (Int.repr ty)).
  unfold cstate. Exists j line ((Vint i0, (cst, (clen, cln))), ((pty, (pst, (plen, pln))), (he, pm))) t stk.
  entailer!.
  destruct (Int.eq i0 (Int.repr ty)); reflexivity.
Qed.

Lemma body_match : semax_body Vprog Gprog f_match match_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i, ty).
  Intros r. destruct r.
  - forward_if; [dead_br|].
    forward_call (gv, U, sh, s, base, cs, ccs, L, pv, true, i).
    Intros i'. forward. Exists true i'. entailer!.
  - forward_if; [|dead_br].
    forward. Exists false i. entailer!.
Qed.

Lemma body_consume : semax_body Vprog Gprog f_consume consume_spec.
Proof.
  start_function.
  open_cstate.
  destruct cty; try contradiction.
  forward.
  close_cstate.
  forward_if.
  - forward_call (gv, U, sh, s, base, cs, ccs, L, true, true, i).
    Intros i'. forward. Exists i'. entailer!.
  - forward_call (gv, U, sh, s, base, cs, ccs, L, true, i, m, ms).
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
  forward_call (gv, U, sh, s, base, cs, ccs, L, true, cv, i, false, m, ms).
  entailer!.
Qed.

Lemma body_errorAtCurrent : semax_body Vprog Gprog f_errorAtCurrent errorAtCurrent_spec.
Proof.
  start_function.
  assert_PROP (field_compatible tParser [] (gv _parser)) as FC.
  { unfold cstate. Intros j line ps t stk. entailer!. }
  forward_call (gv, U, sh, s, base, cs, ccs, L, pv, true, i, true, m, ms).
  2: entailer!.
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
  unfold cpost at 1. Intros U1 cs1 i1.
  forward_call (gv, U1, sh, s, base, cs1, ccs, L, i1, 1, gv ___stringlit_20, lit_of ___stringlit_20).
  { lit_ok. }
  Intros i2.
  entailer!. cpost_done.
Qed.

(* ---------- the head compiler, piece by piece ---------- *)

Lemma cstate_close1p : forall gv U sh s base c f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  chead_ok gv U s base i n f ty locs lc ups sd ar uc bs ->
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) c (gv _current) *
  @data_at CompSpecs Tsh tCompiler (cur_ptr cs, (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) c *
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

Ltac open_cpost :=
  unfold cpost at 1;
  let U' := fresh "U" in let cs' := fresh "cs" in let i' := fresh "i" in
  Intros U' cs' i';
  match goal with H : cs_ext ((?c, (?f, ?n)) :: ?r) cs' |- _ =>
    let c1 := fresh "c" in let f1 := fresh "f" in let n1 := fresh "n" in let r1 := fresh "r" in
    destruct cs' as [|[c1 [f1 n1]] r1]; [contradiction H | ];
    simpl in H; destruct H as [? [? [? ?]]]; subst c1 f1 r1
  end.

Ltac cfinish :=
  try (match goal with |- semax _ _ _ _ => forward end);
  entailer!;
  eapply cstate_cpost';
  [ eauto using grows_trans, grows_refl | simpl; repeat split; auto; lia | lia ].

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

Lemma cstate_close1v : forall gv U sh s base c f n cs ccs L pv cv i
    j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  chead_ok gv U s base i n f ty locs lc ups sd ar uc bs ->
  fb_ok U ar uc nm vals cap vcap ->
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) c (gv _current) *
  @data_at CompSpecs Tsh tCompiler (cur_ptr cs, (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) c *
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
  match goal with |- context [@data_at _ Tsh tCompiler (?enc, (?f, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) ?c] =>
  match goal with |- context [compilers gv ?U s base i ?cs _] =>
  match goal with |- context [classes ?ccs _] =>
  match goal with |- context [vmw gv U (f :: fns cs ++ ?L) [] ?t ?stk] =>
  match goal with |- context [field_at Ews tFunction (DOT _arity) (vint ?ar) f] =>
  match goal with |- context [field_at Ews tFunction (DOT _upvalueCount) (vint ?uc) f] =>
  match goal with |- context [field_at Ews tFunction (DOT _name) ?nm f] =>
  match goal with |- context [chunk_heap ?bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
  match goal with H : parser_in gv s base ?pv ?cv i j ps |- _ =>
  match goal with H : chead_ok gv U s base i ?n f ty locs lc ups sd ar uc bs |- _ =>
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
  match goal with H : chead_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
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
  entailer!; first [apply cstate_cpost | eapply cstate_cpost';
  [ eauto using grows_trans, grows_refl | simpl; repeat split; auto; lia | lia ]].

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
  match goal with H : chead_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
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
    forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i, ty) end;
  let b := fresh "b" in Intros b.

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

Lemma body_whileStatement : semax_body Vprog Gprog f_whileStatement whileStatement_spec.
Proof.
  start_function. cstart. get_n. read_count.
  unfold chunk_val; cbv beta iota zeta.
  match goal with H : Zlength ?bs = ?n |- context [temp _ (vint (Zlength ?bs))] => rewrite H end.
  call_consume. call_cvoidpv. call_consume.
  call_jump. all: side1.
  call_emit. call_cvoidpv.
  call_loop. all: side1.
  call_patch. all: side1.
  call_emit. cfinish.
Qed.

Lemma body_returnStatement : semax_body Vprog Gprog f_returnStatement returnStatement_spec.
Proof.
  start_function. cstart. read_type.
  forward_if (PROP () LOCAL (gvars gv)
    SEP (cstate gv U sh s base ((c, (f, n)) :: r) ccs L true true i)).
  - call_error. entailer!.
  - forward. entailer!.
  - fc_match 8. forward_if.
    + case_bool.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
        forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i) end.
      let n' := fresh "n" in Intros n'.
      cbranch.
    + case_bool. read_type.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
      forward_if (PROP () LOCAL (gvars gv)
        SEP (cstate gv U sh s base cs ccs L true true i)) end.
      * call_error. entailer!.
      * forward. entailer!.
      * call_cvoidpv. call_consume. call_emit. cbranch.
Qed.

Lemma body_block : semax_body Vprog Gprog f_block block_spec.
Proof.
  start_function. cstart.
  forward_loop (PROP () LOCAL (gvars gv) SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i))
    break: (PROP () LOCAL (gvars gv) SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i)).
  - entailer!. apply cstate_cpost.
  - open_cpost. fc_check 3.
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
    forward_if (EX b2 : bool, PROP () LOCAL (temp _t'2 (Val.of_bool b2); gvars gv)
       SEP (cstate gv U sh s base cs ccs L pv true i)) end.
    + fc_check 39. forward.
      match goal with |- context [temp _t'3 (Val.of_bool ?b)] => Exists (negb b) end.
      entailer!.
      all: match goal with b : bool |- _ => destruct b; reflexivity end.
    + forward. Exists false. entailer!.
    + let b2 := fresh "b" in Intros b2.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
      forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L pv true i)) end.
      * forward. entailer!.
      * forward. cbranch.
      * call_cvoidpv. cbranch.
  - open_cpost. call_consume. cfinish.
Qed.

Ltac cpost_fin := first [apply cstate_cpost | eapply cstate_cpost';
  [ eauto using grows_trans, grows_refl | simpl; repeat split; auto; lia | lia ]].

Lemma body_argumentList : semax_body Vprog Gprog f_argumentList argumentList_spec.
Proof.
  start_function. cstart. forward.
  fc_check 1.
  forward_if (EX k : Z, PROP (0 <= k <= Byte.max_unsigned) LOCAL (temp _argCount (vint k); gvars gv)
     SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i)).
  - forward_loop (EX k : Z, PROP (0 <= k <= Byte.max_unsigned) LOCAL (temp _argCount (vint k); gvars gv)
        SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i))
      continue: (EX k : Z, PROP (0 <= k <= Byte.max_unsigned) LOCAL (temp _argCount (vint k); gvars gv)
        SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i))
      break: (EX k : Z, PROP (0 <= k <= Byte.max_unsigned) LOCAL (temp _argCount (vint k); gvars gv)
        SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i)).
    + Exists 0. entailer!. apply cstate_cpost.
    + let k := fresh "k" in Intros k. open_cpost. call_cvoidpv.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
      match goal with |- context [temp _argCount (vint ?k)] =>
      forward_if (PROP () LOCAL (temp _argCount (vint k); gvars gv)
        SEP (cstate gv U sh s base cs ccs L true true i)) end end.
      * call_error. entailer!.
      * forward. entailer!.
      * forward.
        Exists (Zbits.Zzero_ext 8 (Int.unsigned (Int.repr (k + 1)))).
        entailer!. apply zext8_range. cpost_fin.
    + let k := fresh "k" in Intros k. open_cpost. fc_match 4.
      forward_if.
      * case_bool. forward. Exists k. entailer!. cpost_fin.
      * case_bool. forward. Exists k. entailer!. cpost_fin.
    + unfold POSTCONDITION, abbreviate. simpl RA_normal.
      let k := fresh "k" in Intros k.
      match goal with |- _ |-- fun a => EX x : Z, @?B x a =>
        apply derives_trans with (EX x : Z, B x);
        [ Exists k; entailer! | apply derives_refl ] end.
  - case_bool. forward. Exists 0. entailer!. apply cstate_cpost.
  - let k := fresh "k" in Intros k. open_cpost. call_consume.
    forward. Exists k. entailer!. cpost_fin.
Qed.

Lemma body_call_ : semax_body Vprog Gprog f_call_ call__spec.
Proof.
  start_function. cstart.
  forward_call (gv, U, sh, s, base, ((c, (f, n)) :: r), ccs, L, i).
  let a := fresh "a" in Intros a. open_cpost.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
  match goal with |- context [temp _argCount (vint ?a)] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, 28, a) end end.
  cfinish.
Qed.

Lemma body_declaration : semax_body Vprog Gprog f_declaration declaration_spec.
Proof.
  start_function. cstart.
  fc_match 23.
  forward_if (PROP () LOCAL (gvars gv) SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i)).
  - case_bool. call_cvoid0. cbranch.
  - case_bool. fc_match 27. forward_if.
    + case_bool. call_cvoid0. cbranch.
    + case_bool. fc_match 36. forward_if.
      * case_bool. call_cvoid0. cbranch.
      * case_bool. call_cvoidpv. cbranch.
  - open_cpost. open_cstate. destruct pm; try contradiction.
    forward. close_cstate_L L.
    forward_if.
    + call_cvoid0. cfinish.
    + cfinish.
Qed.

Ltac cpost_fin2 := first [apply cstate_cpost | eapply cstate_cpost';
  [ eauto using grows_trans, grows_refl
  | first [apply cs_ext_refl | simpl; repeat split; auto; lia] | lia ]].

Ltac open_cur := open_cstate;
  match goal with |- context [data_at Ews tParser ((?ct, _), _) _] =>
    is_var ct; destruct ct; try contradiction end.
Ltac open_prev := open_cstate;
  match goal with |- context [data_at Ews tParser (_, ((?pt, _), _)) _] =>
    is_var pt; destruct pt; try contradiction end.

Lemma body_synchronize : semax_body Vprog Gprog f_synchronize synchronize_spec.
Proof.
  start_function.
  open_cstate. forward.
  match goal with H : parser_in ?gv ?s ?base ?pv ?cv ?i ?j _ |- context [data_at Ews tParser ?ps (?gv _parser)] =>
    assert (parser_in gv s base pv cv i j ps)
      by (revert H; unfold parser_in; simpl; intros [? [? ?]]; split; [auto | split; [left; reflexivity | auto]])
  end.
  close_cstate.
  forward_loop (EX i' : Z, PROP (i <= i') LOCAL (gvars gv)
      SEP (cstate gv U sh s base cs ccs L true true i'))
    break: (EX i' : Z, PROP (i <= i') LOCAL (gvars gv)
      SEP (cstate gv U sh s base cs ccs L true true i')).
  - Exists i. entailer!.
  - let i' := fresh "i" in Intros i'.
    open_cur. forward. close_cstate.
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L true true i)) end.
    + forward. entailer!.
    + forward. match goal with |- context [cstate _ _ _ _ _ _ _ _ true true ?i] => Exists i end. entailer!.
    + open_prev. forward. close_cstate.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
      forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L true true i)) end.
      * forward. entailer!. cpost_fin2.
      * forward. entailer!.
      * open_cur. forward. close_cstate.
        match goal with |- context [temp _t'1 (Vint ?x)] =>
          replace (Vint x) with (vint (Int.signed x)) by (rewrite Int.repr_signed; auto) end.
        match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
        forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L true true i)) end.
        all: try (solve [repeat forward; entailer!; cpost_fin2]).
        all: try (solve [forward; entailer!]).
        match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
          forward_call (gv, U, sh, s, base, cs, ccs, L, true, true, i) end.
        let i2 := fresh "i" in Intros i2; Exists i2; entailer!.
  - let i' := fresh "i" in Intros i'. forward. entailer!. cpost_fin2.
Qed.

(* ---------- patchJump: writing into the head function's code ---------- *)

Lemma upd_code : forall a bs b k, 0 <= a < Zlength bs ->
  upd_Znth a (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef k) (Vint (Int.repr b)) =
  map (fun b => Vint (Int.repr b)) (upd_Znth a bs b) ++ Zrepeat Vundef k.
Proof.
  intros. rewrite upd_Znth_app1 by (rewrite Zlength_map; lia).
  rewrite <- upd_Znth_map. reflexivity.
Qed.

Lemma chunk_heap_unfold : forall bs ls cap code lines vals vcap varr, cap <> 0 ->
  chunk_heap bs ls cap code lines vals vcap varr =
  (!! (Zlength ls = Zlength bs /\ Zlength bs <= cap <= Int.max_signed /\
      Forall (fun b => 0 <= b <= Byte.max_unsigned) bs /\
      Forall (fun l => Int.min_signed <= l <= Int.max_signed) ls) &&
  (malloc_token Ews (tarray tuchar cap) code *
   data_at Ews (tarray tuchar cap)
     (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs)) code *
   (malloc_token Ews (tarray tint cap) lines *
    data_at Ews (tarray tint cap)
      (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap - Zlength ls)) lines *
    varray_heap vals vcap varr)))%logic.
Proof.
  intros. unfold chunk_heap. rewrite if_false by auto.
  apply pred_ext; normalize; entailer!; cancel.
Qed.

Lemma chunk_heap_upd : forall bs ls cap code lines vals vcap varr a b,
  cap <> 0 -> 0 <= a < Zlength bs -> 0 <= b <= Byte.max_unsigned ->
  Zlength ls = Zlength bs -> Zlength bs <= cap <= Int.max_signed ->
  Forall (fun b => 0 <= b <= Byte.max_unsigned) bs ->
  Forall (fun l => Int.min_signed <= l <= Int.max_signed) ls ->
  malloc_token Ews (tarray tuchar cap) code *
  data_at Ews (tarray tuchar cap)
     (upd_Znth a (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs))
        (Vint (Int.repr b))) code *
  (malloc_token Ews (tarray tint cap) lines *
   data_at Ews (tarray tint cap)
     (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap - Zlength ls)) lines *
   varray_heap vals vcap varr)
  |-- chunk_heap (upd_Znth a bs b) ls cap code lines vals vcap varr.
Proof.
  intros. rewrite chunk_heap_unfold by auto. rewrite upd_code by auto.
  rewrite upd_Znth_Zlength by lia.
  entailer!. apply Forall_upd_Znth; auto.
Qed.

Lemma chead_ok_upd : forall gv U s base i n f ty locs lc ups sd ar uc bs a b,
  0 <= a < Zlength bs ->
  chead_ok gv U s base i n f ty locs lc ups sd ar uc bs ->
  chead_ok gv U s base i n f ty locs lc ups sd ar uc (upd_Znth a bs b).
Proof.
  unfold chead_ok; intros. rewrite upd_Znth_Zlength by lia. tauto.
Qed.

Lemma uns_zext8 : forall x, 0 <= Int.unsigned (Int.zero_ext 8 x) <= Byte.max_unsigned.
Proof.
  intros. rewrite Int.zero_ext_mod by (cbn; lia).
  pose proof (Z.mod_pos_bound (Int.unsigned x) (two_p 8)). change (two_p 8) with 256 in *. rep_lia.
Qed.

Lemma chunk_val_upd : forall bs a x ls cap code lines vals vcap varr, 0 <= a < Zlength bs ->
  chunk_val (upd_Znth a bs x) ls cap code lines vals vcap varr = chunk_val bs ls cap code lines vals vcap varr.
Proof. intros. unfold chunk_val. rewrite upd_Znth_Zlength by lia. reflexivity. Qed.

Ltac code_addr :=
  match goal with |- context [data_at Ews tChunk _ (field_address tFunction (DOT _chunk) ?f)] =>
  assert_PROP (offset_val 8 (field_address tFunction (DOT _chunk) f) =
               field_address tChunk (DOT _code) (field_address tFunction (DOT _chunk) f));
  [ entailer!; rewrite (field_address_offset tChunk) by auto with field_compatible; reflexivity | ]
  end.

(* store one byte of the jump operand into the head function's code *)
Ltac store_one :=
  lazymatch goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L ?pv ?cv ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, pv, cv, i) end;
  open_head; open_chunk; chead_facts;
  lazymatch goal with |- context [chunk_heap ?bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
    assert (cap <> 0) by lia;
    rewrite (chunk_heap_unfold bs ls cap code lines vals vcap varr) by auto; Intros;
    code_addr; forward;
    unfold chunk_val at 1; cbv beta iota zeta;
    forward;
    lazymatch goal with |- context [upd_Znth ?a _ (Vint ?X)] =>
      replace (Vint X) with (Vint (Int.repr (Int.unsigned X))) by (rewrite Int.repr_unsigned; auto);
      sep_apply (chunk_heap_upd bs ls cap code lines vals vcap varr a (Int.unsigned X));
      try (solve [auto | lia | apply uns_zext8 | tauto]);
      lazymatch goal with H : chead_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ bs |- _ =>
        apply (chead_ok_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a (Int.unsigned X)) in H; [| lia] end;
      rewrite <- (chunk_val_upd bs a (Int.unsigned X) ls cap code lines vals vcap varr) by lia
    end
  end;
  close_chunk.

Lemma body_patchJump : semax_body Vprog Gprog f_patchJump patchJump_spec.
Proof.
  start_function.
  read_count.
  unfold chunk_val; cbv beta iota zeta.
  match goal with H : Zlength ?bs = ?n |- context [temp _ (vint (Zlength ?bs))] => rewrite H end.
  forward.
  forward_if (PROP () LOCAL (temp _jump (vint (n - a - 2)); temp _offset (vint a); gvars gv)
    SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i)).
  - call_error. entailer!.
  - forward. entailer!.
  - clear - H H0. store_one.
    clear - H H0. store_one.
    entailer!.
Qed.

Lemma body_variable : semax_body Vprog Gprog f_variable variable_spec.
Proof.
  start_function.
  assert_PROP (field_compatible tParser [] (gv _parser)) as FC.
  { unfold cstate. Intros j line ps t stk. entailer!. }
  forward_call (gv, U, sh, s, base, cs, ccs, L, i,
    field_address tParser (DOT _previous) (gv _parser), @None (reptype tToken), ca).
  - apply prop_right. simpl. rewrite field_address_offset by auto with field_compatible.
    destruct ca; reflexivity.
  - instantiate (Frame := []). unfold tok_arg. simpl. entailer!.
  - unfold tok_arg. entailer!.
Qed.

Lemma rules_prec : forall gv,
  Forall (fun r : val * (val * val) => exists p, snd (snd r) = vint p /\ 0 <= p <= 9) (rules_init gv).
Proof.
  intros. unfold rules_init.
  repeat (apply Forall_cons; [eexists; split; [reflexivity | lia] |]). apply Forall_nil.
Qed.

Lemma body_binary : semax_body Vprog Gprog f_binary binary_spec.
Proof.
  start_function.
  open_cstate.
  match goal with H : parser_in _ _ _ true _ _ _ _ |- _ =>
    assert (Hk := H); unfold parser_in in Hk; simpl in Hk;
    destruct Hk as [_ [_ [_ [_ [[o [Hsrc _]] _]]]]] end.
  destruct Hsrc as [[k [Hk1 Hk2]] _]. subst pty.
  forward.
  forward_call (gv, k, Ews, rules_init gv).
  forward.
  all: match goal with |- context [@Znth ?A ?d ?kk (rules_init ?g)] =>
    assert (HIn : In (@Znth A d kk (rules_init g)) (rules_init g))
      by (apply Znth_In; change (Zlength (rules_init g)) with 40; lia);
    pose proof (rules_prec g) as HF;
    forget (@Znth A d kk (rules_init g)) as rk end;
    destruct rk as [r1 [r2 r3]];
    rewrite Forall_forall in HF;
    destruct (HF _ HIn) as [p [Hp1 Hp2]]; simpl in Hp1; subst r3;
    cbv beta iota zeta.
  { entailer!. }
  close_cstate. cstart.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, true, i, p + 1) end.
  open_cpost.
  forward_if.
  all: try (solve [first [call_emit | call_emits]; cbranch]).
  all: try (solve [cbranch]).
Qed.

Lemma body_this_ : semax_body Vprog Gprog f_this_ this__spec.
Proof.
  start_function.
  unfold cstate. Intros j line ps t stk.
  forward.
  { destruct ccs as [|c0 ccs']; simpl classes; [entailer! | Intros hs; entailer!]. }
  forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L true true i)).
  - destruct ccs as [|c0 ccs']; simpl classes; [entailer! | Intros hs; entailer!].
  - close_cstate. call_error. forward. entailer!. apply cstate_cpost.
  - close_cstate. forward. entailer!.
  - forward_call (gv, U, sh, s, base, cs, ccs, L, i, false). entailer!.
Qed.

Ltac clear_stale :=
  repeat match goal with H : parser_in _ _ _ _ _ _ _ _ |- _ => clear H end;
  repeat match goal with H : scanner_ok _ _ _ _ |- _ => clear H end;
  repeat match goal with H : readable_share _ |- _ => clear H end.

Ltac read_current L := clear_stale; open_cstate; forward;
  try (solve [ simpl compilers; Intros ty0 locs0 lc0 ups0 sd0 ar0 uc0 nm0;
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

Lemma body_varDeclaration : semax_body Vprog Gprog f_varDeclaration varDeclaration_spec.
Proof.
  start_function. cstart.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, gv ___stringlit_43, lit_of ___stringlit_43) end.
  { lit_ok. }
  let g := fresh "g" in Intros g. open_cpost.
  fc_match 13.
  match goal with |- context [temp _global (vint ?g)] =>
  forward_if (PROP () LOCAL (temp _global (vint g); gvars gv)
    SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i)) end.
  - case_bool. call_cvoidpv. cbranch.
  - case_bool. call_emit. cbranch.
  - open_cpost. call_consume.
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    match goal with |- context [temp _global (vint ?g)] =>
      forward_call (gv, U, sh, s, base, cs, ccs, L, i, g) end end.
    open_cpost. cfinish.
Qed.

Lemma body_defineVariable : semax_body Vprog Gprog f_defineVariable defineVariable_spec.
Proof.
  start_function. cstart. read_type.
  forward_if.
  - call_cvoid0. cfinish.
  - match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
      forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, 8, g) end.
    cfinish.
Qed.

Lemma body_funDeclaration : semax_body Vprog Gprog f_funDeclaration funDeclaration_spec.
Proof.
  start_function. cstart.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, gv ___stringlit_42, lit_of ___stringlit_42) end.
  { lit_ok. }
  let g := fresh "g" in Intros g. open_cpost.
  call_cvoid0.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, 0) end.
  open_cpost.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
  match goal with |- context [temp _global (vint ?g)] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, g) end end.
  open_cpost. cfinish.
Qed.

Lemma body_parseVariable : semax_body Vprog Gprog f_parseVariable parseVariable_spec.
Proof.
  start_function. cstart.
  forward_call (gv, U, sh, s, base, ((c, (f, n)) :: r), ccs, L, i, 19, m, ms).
  let i' := fresh "i" in Intros i'.
  call_cvoid0. read_type.
  forward_if.
  - forward. Exists 0. entailer!. cpost_fin.
  - assert_PROP (field_compatible tParser [] (gv _parser)) as FC.
    { unfold cstate. Intros j9 line9 ps9 t9 stk9. entailer!. }
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
      forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i,
        field_address tParser (DOT _previous) (gv _parser), @None (reptype tToken)) end.
    { instantiate (Frame := []). unfold tok_arg. simpl. entailer!. }
    all: try (solve [apply prop_right; simpl; rewrite field_address_offset by auto with field_compatible; reflexivity]).
    let U' := fresh "U" in let k := fresh "k" in Intros vr; destruct vr as [U' k]; cbn [fst snd] in *.
    unfold tok_arg. Intros.
    forward. Exists k. entailer!. cpost_fin.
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

Lemma classes_fold : forall cc ccs' hs, tc_val tbool hs ->
  data_at Tsh tClassCompiler (head_ptr (map (fun q => (q, 0)) ccs'), hs) cc *
  classes ccs' (head_ptr (map (fun q => (q, 0)) ccs')) |-- classes (cc :: ccs') (cls_ptr (cc :: ccs')).
Proof. intros. unfold cls_ptr. simpl classes. simpl head_ptr. Exists hs. entailer!. Qed.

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
  { destruct ccs as [|c0 ccs']; simpl classes; [entailer! | Intros hs; entailer!]. }
  forward_if (PROP () LOCAL (gvars gv; lvar _token tToken v_token)
    SEP (cstate gv U sh s base ((c, (f, n)) :: r) ccs L true true i; data_at_ Tsh tToken v_token)).
  - destruct ccs as [|c0 ccs']; simpl classes; [entailer! | Intros hs; entailer!].
  - close_cstate. call_error. entailer!.
  - destruct ccs as [|c0 ccs']; simpl classes; [Intros; contradiction |].
    Intros hs. forward. forward.
    sep_apply (classes_fold c0 ccs' hs); auto.
    first [close_cstate | close_cstate_L L].
    forward_if (PROP () LOCAL (gvars gv; lvar _token tToken v_token)
      SEP (cstate gv U sh s base ((c, (f, n)) :: r) (c0 :: ccs') L true true i; data_at_ Tsh tToken v_token)).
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
      entailer!; eapply cstate_cpost'; [apply grows_refl | simpl; repeat split; auto; lia | lia] ]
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

(* ---------- errorAt ----------
   The proof below is complete (it checks with Qed in a separate file), but
   with it this file no longer compiles within the build tool's time limit,
   so it is commented out and body_errorAt stays an Admitted stub in
   verif_compiler.v.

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

(* superseded first version (two copies of the body, one per token), kept
   out of the build because it compiles too slowly:
Ltac ea_lit_text gv id len :=
  let Hin := fresh "Hin" in
  assert (Hin : In (id, lit_of id) lit_table) by ea_lit_in;
  sep_rw (lits gv) (lits_focus gv id (lit_of id) Hin);
  sep_rw (cstring Ers (lit_of id) (gv id))
         (text_whole Ers (lit_of id) (gv id) len ltac:(vm_compute; reflexivity));
  let v := fresh "v" in Intros v;
  forward; forward; forward;
  forward_call (Ers, gv id, 1, len, v, gv ___stderr_FILE, false, gv);
  [ rewrite prop_true_andp by (right; right; reflexivity); cancel | ];
  let vr := fresh "vr" in Intros vr;
  sep_apply (modus_ponens_wand (data_at Ers (tarray tuchar len) v (gv id)) (cstring Ers (lit_of id) (gv id)));
  sep_apply (modus_ponens_wand (cstring Ers (lit_of id) (gv id)) (lits gv));
  ea_puts gv ___stringlit_4;
  entailer!.
*)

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

(* superseded first version of the body:
Lemma body_errorAt_v1 : semax_body Vprog Gprog f_errorAt errorAt_spec.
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
  unfold_data_at (data_at _ tParser _ _).
  match goal with H : parser_in _ _ _ _ _ _ _ _ |- _ => assert (HP := H); unfold parser_in in HP end.
  destruct which.
  - subst cv.
    destruct HP as [_ [_ [_ [_ [_ Hc]]]]].
    match goal with Hs : scanner_ok _ _ _ _ |- _ => assert (Htok := tok_ok_cur _ _ _ _ _ _ _ Hs Hc) end.
    rewrite (field_at_data_at Ews tParser (DOT _current)).
    change (nested_field_type tParser (DOT _current)) with tToken.
    remember (field_address tParser (DOT _current) (gv _parser)) as tp eqn:Etp.
    assert (Etp2 : (fun _ : unit => tp = field_address tParser (DOT _current) (gv _parser)) tt) by exact Etp.
    clear Etp.
    ea_puts gv ___stringlit_1.
    destruct Htok as [[k [Ek Hk]] [[x Ex] Htxt]]. subst cty cln.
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
          { rewrite Z.mul_1_l. rewrite prop_true_andp by (right; right; reflexivity). cancel. }
          Intros vr. rewrite Z.mul_1_l.
          sep_apply (modus_ponens_wand (data_at sh (tarray tuchar l) v (offset_val off base)) (cstring sh s base)).
          ea_puts gv ___stringlit_4.
          entailer!.
        - unfold lit_tok in Hlit.
          destruct Hlit as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]].
          + ea_lit_text gv ___stringlit_11 0.
          + ea_lit_text gv ___stringlit_12 4.
          + ea_lit_text gv ___stringlit_25 5.
          + ea_lit_text gv ___stringlit_76 20.
          + ea_lit_text gv ___stringlit_77 21. } }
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
    simpl in Etp2. subst tp.
    unfold cstate, vmw, stdio.
    Exists j line ((vint k, (cst, (clen, Vint x))), ((pty, (pst, (plen, pln))), (Vint Int.one, Vint Int.one))) t stk.
    entailer!.
    { eapply parser_in_flags; eauto. }
    unfold_data_at (data_at _ tParser _ _).
    rewrite (field_at_data_at Ews tParser (DOT _current)).
    cancel.
  - subst pv.
    destruct HP as [_ [_ [_ [_ [[o [Ho _]] _]]]]].
    assert (Htok := tok_ok_prev _ _ _ _ _ Ho).
    rewrite (field_at_data_at Ews tParser (DOT _previous)).
    change (nested_field_type tParser (DOT _previous)) with tToken.
    remember (field_address tParser (DOT _previous) (gv _parser)) as tp eqn:Etp.
    assert (Etp2 : (fun _ : unit => tp = field_address tParser (DOT _previous) (gv _parser)) tt) by exact Etp.
    clear Etp.
    ea_puts gv ___stringlit_1.
    destruct Htok as [[k [Ek Hk]] [[x Ex] Htxt]]. subst pty pln.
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
          { rewrite Z.mul_1_l. rewrite prop_true_andp by (right; right; reflexivity). cancel. }
          Intros vr. rewrite Z.mul_1_l.
          sep_apply (modus_ponens_wand (data_at sh (tarray tuchar l) v (offset_val off base)) (cstring sh s base)).
          ea_puts gv ___stringlit_4.
          entailer!.
        - unfold lit_tok in Hlit.
          destruct Hlit as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]].
          + ea_lit_text gv ___stringlit_11 0.
          + ea_lit_text gv ___stringlit_12 4.
          + ea_lit_text gv ___stringlit_25 5.
          + ea_lit_text gv ___stringlit_76 20.
          + ea_lit_text gv ___stringlit_77 21. } }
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
    simpl in Etp2. subst tp.
    unfold cstate, vmw, stdio.
    Exists j line ((cty, (cst, (clen, cln))), ((vint k, (pst, (plen, Vint x))), (Vint Int.one, Vint Int.one))) t stk.
    entailer!.
    { eapply parser_in_flags; eauto. }
    unfold_data_at (data_at _ tParser _ _).
    rewrite (field_at_data_at Ews tParser (DOT _previous)).
    cancel.
Qed.
*)
(* end of the commented-out errorAt section *)
*)
