Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.



Lemma and_bound : forall x m, 0 <= m <= Int.max_unsigned ->
  0 <= Int.unsigned (Int.and x (Int.repr m)) <= m.
Proof.
  intros. rewrite Int.and_commut. pose proof (Int.and_le (Int.repr m) x).
  rewrite Int.unsigned_repr in H0 by lia. pose proof (Int.unsigned_range (Int.and (Int.repr m) x)). lia.
Qed.

Lemma entry_split : forall x : reptype tEntry, exists k vt vb vn vo : val,
  x = (k, (vt, (vb, (vn, vo)))).
Proof. intros [k [vt [vb [vn vo]]]]. eauto 10. Qed.

Lemma Znth_indep_d : forall {A} (d1 d2 : Inhabitant A) (l : list A) i,
  0 <= i < Zlength l -> @Znth A d1 i l = @Znth A d2 i l.
Proof.
  intros. unfold Znth. destruct (Z_lt_dec i 0); [lia|]. apply nth_indep.
  rewrite Zlength_correct in H. lia.
Qed.

Ltac fixZ :=
  match goal with Ez : @Znth _ _ ?i ?l = ?v |- _ =>
    let E2 := fresh in
    assert (E2 : Znth i l = v) by (rewrite <- Ez; apply Znth_indep_d; lia);
    rewrite ?E2; clear E2 end.

Lemma arr_elem_valid : forall sh n (es : list (reptype tEntry)) e j R,
  readable_share sh -> 0 <= j < n -> Zlength es = n ->
  data_at sh (tarray tEntry n) es e * R |-- valid_pointer (field_address (tarray tEntry n) (SUB j) e).
Proof.
  intros. apply sepcon_valid_pointer1.
  assert_PROP (field_compatible (tarray tEntry n) [] e) by entailer!.
  rewrite (focus_elem sh tEntry n j es e) by auto.
  apply sepcon_valid_pointer1. apply sepcon_valid_pointer2.
  apply data_at_valid_ptr; auto. simpl. lia.
Qed.

Lemma body_findEntry :semax_body Vprog Gprog f_findEntry findEntry_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
