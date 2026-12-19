(* Shares of locals, and small tactics used by the clox proofs. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds.
Local Open Scope logic.

(* Locals are owned with Tsh; some specs take Ews. *)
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
