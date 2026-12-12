Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

Lemma entry_split : forall x : reptype tEntry, exists k vt vb vn vo : val,
  x = (k, (vt, (vb, (vn, vo)))).
Proof. intros [k [vt [vb [vn vo]]]]. eauto 10. Qed.

Lemma offset0_key : forall p, field_compatible tEntry [] p ->
  offset_val 0 p = field_address tEntry (DOT _key) p.
Proof.
  intros. unfold field_address. rewrite if_true by auto with field_compatible. reflexivity.
Qed.

Lemma offset_type2 : forall p, field_compatible tEntry [] p ->
  field_compatible tValue [] (field_address tEntry (DOT _value) p) ->
  offset_val 0 (offset_val 8 p) = field_address tValue (DOT _type) (field_address tEntry (DOT _value) p).
Proof.
  intros. unfold field_address at 1. rewrite if_true by auto with field_compatible.
  unfold field_address. rewrite if_true by auto with field_compatible.
  simpl. rewrite offset_offset_val. reflexivity.
Qed.

Lemma entry_split3 : forall sh (x : reptype tEntry) p,
  data_at sh tEntry x p =
  field_at sh tEntry (DOT _key) (fst x) p * field_at sh tEntry (DOT _value) (snd x) p.
Proof. intros. destruct x as [k v]. unfold_data_at (data_at sh tEntry _ p). reflexivity. Qed.

Lemma fa_nil_da : forall sh t (v : reptype t) p, field_at sh t [] v p = data_at sh t v p.
Proof. reflexivity. Qed.

Lemma fc_elem : forall c i ne, 0 <= i < c -> field_compatible (tarray tEntry c) [] ne ->
  field_compatible tEntry [] (field_address (tarray tEntry c) (SUB i) ne).
Proof.
  intros. apply (field_compatible_app [] (tarray tEntry c) (SUB i)).
  simpl app. auto with field_compatible.
Qed.

Lemma entry_value_split2 : forall sh (x : reptype tEntry) p,
  data_at sh tEntry x p =
  field_at sh tEntry (DOT _key) (fst x) p *
  data_at sh tValue (snd x) (field_address tEntry (DOT _value) p).
Proof.
  intros. destruct x as [k v]. unfold_data_at (data_at sh tEntry _ p).
  rewrite (field_at_data_at sh tEntry (DOT _value)). reflexivity.
Qed.


Definition hide (P : Prop) : Prop := P.

Lemma entry_join : forall sh k v p,
  field_at sh tEntry (DOT _key) k p * data_at sh tValue v (field_address tEntry (DOT _value) p)
  |-- data_at sh tEntry (k, v) p.
Proof. intros. rewrite (entry_value_split2 sh (k, v) p). simpl. cancel. Qed.

Lemma value_fa_da : forall sh v p,
  field_at sh tEntry (DOT _value) v p = data_at sh tValue v (field_address tEntry (DOT _value) p).
Proof. intros. rewrite (field_at_data_at sh tEntry (DOT _value)). reflexivity. Qed.





Lemma body_tableSet : semax_body Vprog Gprog f_tableSet tableSet_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
