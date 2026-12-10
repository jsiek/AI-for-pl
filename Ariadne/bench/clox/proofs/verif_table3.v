Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

Definition nil_entry : reptype tEntry :=
  (nullval, (vint 1, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), nullval)))).

Lemma Znth_indep_d' : forall {A} (d1 d2 : Inhabitant A) (l : list A) i,
  0 <= i < Zlength l -> @Znth A d1 i l = @Znth A d2 i l.
Proof.
  intros. unfold Znth. destruct (Z_lt_dec i 0); [lia|]. apply nth_indep.
  rewrite Zlength_correct in H. lia.
Qed.

Lemma entry_value_split2 : forall sh (x : reptype tEntry) p,
  data_at sh tEntry x p =
  field_at sh tEntry (DOT _key) (fst x) p *
  data_at sh tValue (snd x) (field_address tEntry (DOT _value) p).
Proof.
  intros. destruct x as [k v]. unfold_data_at (data_at sh tEntry _ p).
  rewrite (field_at_data_at sh tEntry (DOT _value)). reflexivity.
Qed.

Lemma Forall_Zrepeat' : forall {A} (P : A -> Prop) x n, P x -> Forall P (Zrepeat x n).
Proof. intros. unfold Zrepeat. induction (Z.to_nat n); simpl; constructor; auto. Qed.

Lemma eval_field_value : forall p, field_compatible tEntry [] p ->
  eval_field tEntry _value p = field_address tEntry (DOT _value) p.
Proof.
  intros. unfold field_address. rewrite if_true by auto with field_compatible. reflexivity.
Qed.

Lemma arr_addr : forall c i ne, 0 <= i < c -> c <= Int.max_signed -> field_compatible (tarray tEntry c) [] ne ->
  eval_binop Oadd (tptr tEntry) tint ne (vint i) = field_address (tarray tEntry c) (SUB i) ne.
Proof.
  intros. rewrite field_address_offset by auto with field_compatible.
  destruct ne; try (destruct H1; contradiction). simpl. f_equal.
  replace (Ptrofs.of_ints (Int.repr i)) with (Ptrofs.repr i).
  2:{ unfold Ptrofs.of_ints. f_equal. symmetry. apply Int.signed_repr. rep_lia. }
  rewrite ptrofs_mul_repr. f_equal.
Qed.

Lemma fc_elem : forall c i ne, 0 <= i < c -> field_compatible (tarray tEntry c) [] ne ->
  field_compatible tEntry [] (field_address (tarray tEntry c) (SUB i) ne).
Proof.
  intros. apply (field_compatible_app [] (tarray tEntry c) (SUB i)).
  simpl app. auto with field_compatible.
Qed.

Lemma arr_addr2 : forall c i ne, 0 <= i < c -> field_compatible (tarray tEntry c) [] ne ->
  offset_val (sizeof tEntry * i) ne = field_address (tarray tEntry c) (SUB i) ne.
Proof.
  intros. rewrite field_address_offset by auto with field_compatible. simpl. f_equal.
Qed.

Lemma arr_addr3 : forall c i e, 0 <= i < c -> c <= Int.max_signed -> field_compatible (tarray tEntry c) [] e ->
  force_val (sem_binary_operation' Oadd (tptr tEntry) tint e (vint i)) = field_address (tarray tEntry c) (SUB i) e.
Proof. intros. rewrite <- (arr_addr c i e) by auto. reflexivity. Qed.

Lemma entry_split : forall x : reptype tEntry, exists k vt vb vn vo : val,
  x = (k, (vt, (vb, (vn, vo)))).
Proof. intros [k [vt [vb [vn vo]]]]. eauto 10. Qed.

Lemma offset0_key : forall p, field_compatible tEntry [] p ->
  offset_val 0 p = field_address tEntry (DOT _key) p.
Proof.
  intros. unfold field_address. rewrite if_true by auto with field_compatible. reflexivity.
Qed.

Lemma fa_nil_da : forall sh t (v : reptype t) p, field_at sh t [] v p = data_at sh t v p.
Proof. reflexivity. Qed.

Lemma init_unfocus : forall c i ne (x : reptype tEntry), 0 <= i < c ->
  field_compatible (tarray tEntry c) [] ne ->
  data_at Ews (tarray tEntry i)
    (sublist 0 i (upd_Znth i (Zrepeat nil_entry i ++ Zrepeat (default_val tEntry) (c - i)) x)) ne *
  field_at Ews tEntry (DOT _key) nullval (field_address (tarray tEntry c) (SUB i) ne) *
  data_at Ews tValue (vint 1, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), nullval)))
    (field_address tEntry (DOT _value) (field_address (tarray tEntry c) (SUB i) ne)) *
  data_at Ews (tarray tEntry (c - (i + 1)))
    (sublist (i + 1) c (upd_Znth i (Zrepeat nil_entry i ++ Zrepeat (default_val tEntry) (c - i)) x))
    (field_address0 (tarray tEntry c) (SUB (i + 1)) ne)
  |-- data_at Ews (tarray tEntry c) (Zrepeat nil_entry (i + 1) ++ Zrepeat (default_val tEntry) (c - (i + 1))) ne.
Proof.
  intros.
  rewrite (focus_elem Ews tEntry c i (Zrepeat nil_entry (i + 1) ++ Zrepeat (default_val tEntry) (c - (i + 1))) ne)
    by (auto; list_solve).
  replace (Znth i (Zrepeat nil_entry (i + 1) ++ Zrepeat (default_val tEntry) (c - (i + 1)))) with nil_entry
    by list_solve.
  rewrite (entry_value_split2 Ews nil_entry).
  replace (sublist 0 i (Zrepeat nil_entry (i + 1) ++ Zrepeat (default_val tEntry) (c - (i + 1))))
    with (sublist 0 i (upd_Znth i (Zrepeat nil_entry i ++ Zrepeat (default_val tEntry) (c - i)) x))
    by list_solve.
  replace (sublist (i + 1) c (Zrepeat nil_entry (i + 1) ++ Zrepeat (default_val tEntry) (c - (i + 1))))
    with (sublist (i + 1) c (upd_Znth i (Zrepeat nil_entry i ++ Zrepeat (default_val tEntry) (c - i)) x))
    by list_solve.
  unfold nil_entry. simpl fst. simpl snd. cancel.
Qed.

Lemma body_adjustCapacity : semax_body Vprog Gprog f_adjustCapacity adjustCapacity_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
