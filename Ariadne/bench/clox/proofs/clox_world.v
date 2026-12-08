(* Opening and closing `world` in proofs. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds.
Local Open Scope logic.

Lemma world_unfold_all : forall gv,
  world gv =
  EX ps : reptype tParser, EX sc : reptype tScanner, EX c : val, EX cc : val,
  EX rs : list (reptype tRule),
    !! (parser_ok ps /\ is_pointer_or_null c /\ is_pointer_or_null cc /\ Forall rule_ok rs) &&
    (data_at Ews tParser ps (gv _parser) * vm_rep gv *
     data_at Ews tScanner sc (gv _scanner) *
     data_at Ews (tptr tCompiler) c (gv _current) *
     data_at Ews (tptr tClassCompiler) cc (gv _currentClass) *
     data_at Ews (tarray tRule 40) rs (gv _rules)).
Proof.
  intros. unfold world, wrest. apply pred_ext.
  - normalize.
    match goal with
    | ps : reptype tParser, sc : reptype tScanner, rs : list (reptype tRule),
      H1 : is_pointer_or_null ?c, H2 : is_pointer_or_null ?cc
      |- context [data_at Ews (tptr tCompiler) ?c _] =>
      Exists ps sc c cc rs
    end.
    entailer!.
  - normalize.
    repeat (rewrite exp_sepcon1 || rewrite exp_sepcon2). Exists rs.
    repeat (rewrite exp_sepcon1 || rewrite exp_sepcon2). Exists ps.
    repeat (rewrite exp_sepcon1 || rewrite exp_sepcon2). Exists cc.
    repeat (rewrite exp_sepcon1 || rewrite exp_sepcon2). Exists c.
    repeat (rewrite exp_sepcon1 || rewrite exp_sepcon2). Exists sc.
    entailer!.
Qed.

Lemma world_fold_all : forall gv ps sc c cc rs,
  parser_ok ps -> is_pointer_or_null c -> is_pointer_or_null cc -> Forall rule_ok rs ->
  data_at Ews tParser ps (gv _parser) * vm_rep gv *
  data_at Ews tScanner sc (gv _scanner) *
  data_at Ews (tptr tCompiler) c (gv _current) *
  data_at Ews (tptr tClassCompiler) cc (gv _currentClass) *
  data_at Ews (tarray tRule 40) rs (gv _rules) |-- world gv.
Proof.
  intros. rewrite world_unfold_all. Exists ps sc c cc rs. entailer!.
Qed.

Lemma vm_rep_unfold : forall gv,
  vm_rep gv = EX v : reptype tVM, EX objs : list (val * Z),
    !! isptr (vm_stackTop v) &&
    (data_at Ews tVM v (gv _vm) *
     table_heap_of (vm_globals v) * table_heap_of (vm_strings v) *
     objlist objs (vm_objects v)).
Proof.
  intros. unfold vm_rep. apply pred_ext.
  - Intros v objs. Exists v objs. entailer!.
  - Intros v objs. Exists v objs. entailer!.
Qed.

Lemma vm_rep_fold : forall gv v objs,
  isptr (vm_stackTop v) ->
  data_at Ews tVM v (gv _vm) *
  table_heap_of (vm_globals v) * table_heap_of (vm_strings v) *
  objlist objs (vm_objects v) |-- vm_rep gv.
Proof. intros. unfold vm_rep. Exists v objs. entailer!. Qed.

(* Locals are owned with Tsh; the specs take Ews. *)
Lemma data_at_Tsh_split : forall t v p,
  data_at Tsh t v p = data_at Ews t v p * data_at (Share.comp Ews) t v p.
Proof. intros. symmetry. apply data_at_share_join. apply comp_join_top. Qed.

Lemma data_at__Tsh_split : forall t p,
  data_at_ Tsh t p = data_at_ Ews t p * data_at_ (Share.comp Ews) t p.
Proof. intros. unfold data_at_. apply data_at_Tsh_split. Qed.

Lemma data_at_Tsh_join : forall t v1 v2 p,
  data_at Ews t v1 p * data_at (Share.comp Ews) t v2 p |-- data_at_ Tsh t p.
Proof.
  intros. rewrite data_at__Tsh_split.
  sep_apply (data_at_data_at_ Ews t v1 p).
  sep_apply (data_at_data_at_ (Share.comp Ews) t v2 p). cancel.
Qed.

Lemma data_at__Tsh_join : forall t p,
  data_at_ Ews t p * data_at_ (Share.comp Ews) t p |-- data_at_ Tsh t p.
Proof. intros. rewrite data_at__Tsh_split. cancel. Qed.

(* ---------- tactics ---------- *)

Ltac open_world :=
  rewrite world_unfold_all;
  let ps := fresh "ps" in let sc := fresh "sc" in let c := fresh "cur" in
  let cc := fresh "ccl" in let rs := fresh "rs" in
  Intros ps sc c cc rs;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  match goal with H : parser_ok ps |- _ =>
    destruct ps as [[?ty1 [?st1 [?len1 ?ln1]]] [[?ty2 [?st2 [?len2 ?ln2]]] [?he ?pm]]];
    destruct H as [[[?k1 [? ?Hk1]] [?Hs1 [?Hl1 ?Hn1]]] [[[?k2 [? ?Hk2]] [?Hs2 [?Hl2 ?Hn2]]] [?Hhe ?Hpm]]];
    subst
  end.

Ltac pok := unfold parser_ok, token_ok; repeat split; try eassumption; eauto;
  try (simpl; first [left; reflexivity | right; reflexivity]).

Ltac close_world :=
  try unfold scanner_at;
  match goal with |- context [data_at Ews tParser ?ps (?gv _parser)] =>
  match goal with |- context [data_at Ews tScanner ?sc (gv _scanner)] =>
  match goal with |- context [data_at Ews (tptr tCompiler) ?c (gv _current)] =>
  match goal with |- context [data_at Ews (tptr tClassCompiler) ?cc (gv _currentClass)] =>
  match goal with |- context [data_at Ews (tarray tRule 40) ?rs (gv _rules)] =>
    let H := fresh in assert (H : parser_ok ps) by pok;
    sep_apply (world_fold_all gv ps sc c cc rs H ltac:(assumption) ltac:(assumption) ltac:(assumption));
    clear H
  end end end end end.

Ltac bool_val r :=
  let Hr := fresh "Hr" in
  assert_PROP (tc_val tbool r) as Hr by entailer!;
  destruct r; try contradiction; simpl in Hr; destruct Hr as [-> | ->].

Ltac int_val r t :=
  let Hr := fresh "Hr" in
  assert_PROP (tc_val t r) as Hr by entailer!;
  destruct r; try contradiction.

(* start_function for main without expanding the global variables *)
Ltac expand_main_pre_keep :=
  match goal with |- semax _ (main_pre_old _ _ _ * _) _ _ => rewrite main_pre_start_old end;
  match goal with |- semax _ (?A * ?B * ?C) _ _ => rewrite (sepcon_comm A B); rewrite insert_SEP end.
