Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.





Lemma fa_globals_data_at_ : forall p v,
  field_at Ews tVM (DOT _globals) v p |-- data_at_ Ews tTable (field_address tVM (DOT _globals) p).
Proof. intros. rewrite field_at_data_at. apply data_at_data_at_. Qed.
Lemma fa_strings_data_at_ : forall p v,
  field_at Ews tVM (DOT _strings) v p |-- data_at_ Ews tTable (field_address tVM (DOT _strings) p).
Proof. intros. rewrite field_at_data_at. apply data_at_data_at_. Qed.
Lemma data_at_fa_globals : forall p (v : reptype tTable),
  data_at Ews tTable v (field_address tVM (DOT _globals) p) |-- field_at Ews tVM (DOT _globals) v p.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma data_at_fa_strings : forall p (v : reptype tTable),
  data_at Ews tTable v (field_address tVM (DOT _strings) p) |-- field_at Ews tVM (DOT _strings) v p.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma fa_stack_isptr : forall sh v p,
  field_at sh tVM (DOT _stack) v p |-- !! isptr (field_address tVM (DOT _stack) p).
Proof.
  intros. rewrite field_at_compatible'. Intros. apply prop_right.
  unfold field_address. rewrite if_true by auto.
  destruct H as [Hp _]. destruct p; try contradiction; simpl; auto.
Qed.

Lemma body_initVM : semax_body Vprog Gprog f_initVM initVM_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
