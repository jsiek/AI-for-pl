(* forStatement: beginScope, the three clauses, the body, endScope *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2 Clox.grp_compiler4.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma for_neg1 : Vint (Int.neg (Int.repr 1)) = vint (-1).
Proof. reflexivity. Qed.

(* the chunk count just read into a temp: Zlength of the head's code *)
Local Ltac fix_count :=
  unfold chunk_val; cbv beta iota zeta;
  match goal with |- context [vint (Zlength ?bs)] =>
  match goal with H : Zlength bs = _ |- _ => rewrite H end end.

Local Ltac open_d := open_cpost; dhead_subst.

Local Ltac fin_post := entailer!; repeat first
  [ solve [eauto using grows_trans, grows_refl] | lia | split | (right; lia) ].

Lemma body_forStatement : semax_body Vprog Gprog f_forStatement forStatement_spec.
Proof.
  start_function.
  assert_PROP (0 <= d <= i + 1 /\ 1 <= lc <= 256 /\ a <= i + 1 /\ 0 <= i /\
               i < Int.max_signed /\ 0 <= n) as Hb
    by (sep_apply cstate_hfacts; entailer!).
  (* beginScope on the head *)
  open_h.
  cur_ck ltac:(fun H => apply (chead_ok_sd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (d + 1)) in H; [| lia]).
  change (@data_at CompSpecs Tsh tCompiler _ c) with
    (@data_at CompSpecs Tsh tCompiler (cvalv (cur_ptr cs) f (vint ty) locs (vint lc) ups (vint d)) c).
  sep_apply (sd_focus (cur_ptr cs) f (vint ty) locs (vint lc) ups (vint d) c).
  forward_call (gv, c, d).
  1: cancel.
  all: try rep_lia.
  sep_apply (sd_close (cur_ptr cs) f (vint ty) locs (vint lc) ups c (vint (d + 1))).
  unfold cvalv.
  close_h.
  call_consume.
  (* the initializer clause *)
  fc_match 8.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L _ true ?i] =>
  forward_if (PROP () LOCAL (gvars gv) SEP (cpost gv U sh s base cs ccs L i)) end.
  { case_bool. forward. entailer!. apply cstate_cpost. }
  { case_bool. fc_match 36. forward_if.
    + case_bool. call_cvoid0. cbranch.
    + case_bool. call_cvoidpv. cbranch. }
  open_d. get_n.
  read_count. fix_count.
  forward. rewrite for_neg1.
  (* the condition clause *)
  fc_match 8.
  match goal with |- context [cstate ?gv ?U1 ?sh ?s ?base (((c, (_, (_, _))), (f, ?n1)) :: cs) ?ccs ?L _ true ?i1] =>
  forward_if (EX ej : Z, EX U2 : universe, EX lc2 : Z, EX n2 : Z, EX i2 : Z,
     PROP (grows U1 U2; n1 <= n2; i1 <= i2; ej = -1 \/ (0 <= ej /\ ej + 2 <= n2))
     LOCAL (temp _exitJump (vint ej); temp _loopStart (vint n1); gvars gv)
     SEP (cstate gv U2 sh s base (((c, (d + 1, (lc2, a))), (f, n2)) :: cs) ccs L true true i2)) end.
  { case_bool. call_cvoidpv. try dhead_subst. call_consume.
    call_jump. all: side1.
    call_emit.
    match goal with |- context [cstate _ ?U2 _ _ _ (((_, (_, (?lc2, _))), (_, ?n2)) :: _) _ _ _ _ ?i2] =>
    match goal with |- context [temp _exitJump (vint ?ej)] => Exists ej U2 lc2 n2 i2 end end.
    fin_post. }
  { case_bool. forward.
    match goal with |- context [cstate _ ?U2 _ _ _ (((_, (_, (?lc2, _))), (_, ?n2)) :: _) _ _ _ _ ?i2] =>
      Exists (-1) U2 lc2 n2 i2 end.
    fin_post. }
  Intros ej Uc lcc nc ic.
  (* the increment clause *)
  fc_match 1.
  match goal with |- context [temp _loopStart (vint ?ls)] =>
  match goal with |- context [cstate ?gv Uc ?sh ?s ?base _ ?ccs ?L _ true ?i3] =>
  forward_if (EX ls' : Z, EX U3 : universe, EX lc3 : Z, EX n3 : Z, EX i4 : Z,
     PROP (grows Uc U3; nc <= n3; i3 <= i4; 0 <= ls' <= n3)
     LOCAL (temp _exitJump (vint ej); temp _loopStart (vint ls'); gvars gv)
     SEP (cstate gv U3 sh s base (((c, (d + 1, (lc3, a))), (f, n3)) :: cs) ccs L true true i4)) end end.
  { case_bool. call_jump. all: side1.
    get_n. read_count. fix_count.
    call_cvoidpv. try dhead_subst. call_emit. call_consume. call_loop. all: side1.
    forward. call_patch. all: side1.
    match goal with |- context [cstate _ ?U3 _ _ _ (((_, (_, (?lc3, _))), (_, ?n3)) :: _) _ _ _ _ ?i3] =>
    match goal with |- context [temp _loopStart (vint ?ls')] => Exists ls' U3 lc3 n3 i3 end end.
    fin_post. }
  { case_bool. forward.
    match goal with |- context [cstate _ ?U3 _ _ _ (((_, (_, (?lc3, _))), (_, ?n3)) :: _) _ _ _ _ ?i3] =>
    match goal with |- context [temp _loopStart (vint ?ls')] => Exists ls' U3 lc3 n3 i3 end end.
    fin_post. }
  Intros ls' Ui lci ni ii.
  (* the body *)
  call_cvoidpv. try dhead_subst.
  call_loop. all: side1.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((c, (_, (?lcx, _))), (f, ?nx)) :: cs) ?ccs ?L true true ?ix] =>
  forward_if (EX n4 : Z, PROP (nx <= n4) LOCAL (gvars gv)
    SEP (cstate gv U sh s base (((c, (d + 1, (lcx, a))), (f, n4)) :: cs) ccs L true true ix)) end.
  { assert (Hej : ej <> -1) by (intro E; subst ej;
      match goal with Hn : Int.repr _ <> _ |- _ => apply Hn; reflexivity end).
    assert (0 <= ej /\ ej + 2 <= nc) by tauto.
    call_patch. all: side1. call_emit.
    match goal with |- context [cstate _ _ _ _ _ ((_, (_, ?n4)) :: _) _ _ _ _ _] => Exists n4 end.
    fin_post. }
  { forward.
    match goal with |- context [cstate _ _ _ _ _ ((_, (_, ?n4)) :: _) _ _ _ _ _] => Exists n4 end.
    fin_post. }
  Intros n4.
  call_endscope.
  cfinish.
Qed.
