Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

Lemma Znth_indep_d' : forall {A} (d1 d2 : Inhabitant A) (l : list A) i,
  0 <= i < Zlength l -> @Znth A d1 i l = @Znth A d2 i l.
Proof.
  intros. unfold Znth. destruct (Z_lt_dec i 0); [lia|]. apply nth_indep.
  rewrite Zlength_correct in H. lia.
Qed.

Lemma entry_split : forall x : reptype tEntry, exists k vt vb vn vo : val,
  x = (k, (vt, (vb, (vn, vo)))).
Proof. intros [k [vt [vb [vn vo]]]]. eauto 10. Qed.

Lemma offset0_key : forall p, field_compatible tEntry [] p ->
  offset_val 0 p = field_address tEntry (DOT _key) p.
Proof.
  intros. unfold field_address. rewrite if_true by auto with field_compatible. reflexivity.
Qed.

Lemma eval_field_value : forall p, field_compatible tEntry [] p ->
  eval_field tEntry _value p = field_address tEntry (DOT _value) p.
Proof.
  intros. unfold field_address. rewrite if_true by auto with field_compatible. reflexivity.
Qed.

Lemma fa_nil_da : forall sh t (v : reptype t) p, field_at sh t [] v p = data_at sh t v p.
Proof. reflexivity. Qed.

Lemma entry_value_split: forall sh (x : reptype tEntry) p,
  data_at sh tEntry x p =
  field_at sh tEntry (DOT _key) (fst x) p *
  data_at sh tValue (snd x) (field_address tEntry (DOT _value) p).
Proof.
  intros. destruct x as [k v]. unfold_data_at (data_at sh tEntry _ p).
  rewrite (field_at_data_at sh tEntry (DOT _value)). reflexivity.
Qed.

Lemma body_tableGet : semax_body Vprog Gprog f_tableGet tableGet_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_tableDelete : semax_body Vprog Gprog f_tableDelete tableDelete_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
