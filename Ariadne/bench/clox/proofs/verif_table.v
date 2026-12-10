Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

Lemma objlist_string_hash : forall objs p q, In (q, 6) objs ->
  objlist objs p |-- EX h : int, field_at Ews tString (DOT _hash) (Vint h) q *
     (field_at Ews tString (DOT _hash) (Vint h) q -* objlist objs p).
Proof.
  intros. sep_apply (objlist_focus objs p q 6 H). Intros nxt.
  set (N := obj_node q 6 nxt).
  assert (HN : N = obj_node q 6 nxt) by reflexivity. clearbody N.
  rewrite HN at 1. unfold obj_node. simpl obj_body. Intros s cp h. Exists h.
  rewrite sepcon_comm. cancel.
  rewrite <- wand_sepcon_adjoint.
  eapply derives_trans; [| apply (modus_ponens_wand N)].
  rewrite HN. unfold obj_node. simpl obj_body. Exists s cp h. entailer!. apply derives_refl.
Qed.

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
Proof.
  start_function.
  assert_PROP (isptr e) as He by entailer!.
  assert (H0' : Zlength es <= cap /\ cap <= Zlength es) by lia. clear H0.
  sep_apply (objlist_string_hash objs ob key H3). Intros h.
  forward.
  sep_apply (modus_ponens_wand (field_at Ews tString (DOT _hash) (Vint h) key) (objlist objs ob)).
  forward.
  forward.
  set (i0 := Int.unsigned (Int.and h (Int.repr (cap - 1)))).
  assert (Hi0 : 0 <= i0 <= cap - 1) by (apply and_bound; rep_lia).
  forward_loop (EX idx : Z, EX tomb : val,
    PROP (0 <= idx < cap;
          tomb = nullval \/ exists j, 0 <= j < cap /\
            tomb = field_address (tarray tEntry cap) (SUB j) e /\ fst (Znth j es) = nullval)
    LOCAL (temp _index (Vint (Int.repr idx)); temp _tombstone tomb; temp _entries e;
           temp _capacity (vint cap); temp _key key)
    SEP (data_at sh (tarray tEntry cap) es e; objlist objs ob))%assert.
  { Exists i0 nullval. entailer!.
    unfold i0. rewrite Int.repr_unsigned. f_equal. }
  Intros idx tomb.
  match goal with H : tomb = nullval \/ _ |- _ => rename H into Htomb end.
  match goal with H : 0 <= idx < cap |- _ => rename H into Hidx end.
  assert_PROP (field_compatible (tarray tEntry cap) [] e) as Hfc by entailer!.
  forward.
  assert_PROP (force_val (sem_binary_operation' Oadd (tptr tEntry) tuint e (vint idx)) =
               field_address (tarray tEntry cap) (SUB idx) e) as Hent.
  { entailer!. rewrite field_address_offset by auto with field_compatible.
    destruct e; try contradiction. simpl. f_equal. }
  rewrite Hent. clear Hent.
  forward.
  { entailer!.
    match goal with |- context [@Znth ?A ?d idx es] =>
      assert (HH : entry_ok (@Znth A d idx es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
      destruct (entry_split (@Znth A d idx es)) as (k & vt & vb & vn & vo & Ez);
      rewrite Ez in *; destruct HH; auto end. }
  match goal with |- context [@Znth ?A ?d idx es] =>
    assert (Hk : key_ok objs (@Znth A d idx es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
    assert (Ho : entry_ok (@Znth A d idx es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
    destruct (entry_split (@Znth A d idx es)) as (k & vt & vb & vn & vo & Ez);
    rewrite Ez in *
  end.
  destruct Ho as [Hk1 [Hvt [Hvb [Hvn Hvo]]]]. simpl in Hk1.
  forward_if (EX tomb' : val, PROP (tomb' = nullval \/ exists j, 0 <= j < cap /\
         tomb' = field_address (tarray tEntry cap) (SUB j) e /\ fst (Znth j es) = nullval)
       LOCAL (temp _index (vint idx); temp _tombstone tomb'; temp _entries e;
              temp _capacity (vint cap); temp _key key)
       SEP (data_at sh (tarray tEntry cap) es e; objlist objs ob))%assert.
  { destruct Hk as [Hk | Hk]; simpl in Hk.
    - subst k. entailer!.
    - sep_apply (objlist_In_valid objs ob k 6 Hk). entailer!. }
  - (* an empty slot or a tombstone *)
    subst k.
    forward.
    { rewrite Ez. entailer!. }
    rewrite Ez.
    forward_if.
    + destruct Htomb as [-> | [j [Hj [-> Hjn]]]].
      * forward_if (PROP () LOCAL (temp _t'1 (field_address (tarray tEntry cap) (SUB idx) e))
                    SEP (data_at sh (tarray tEntry cap) es e; objlist objs ob)).
        { forward. entailer!. }
        { forward. entailer!. }
        forward. Exists idx. entailer!. fixZ. auto.
      * forward_if (PROP () LOCAL (temp _t'1 (field_address (tarray tEntry cap) (SUB j) e))
                    SEP (data_at sh (tarray tEntry cap) es e; objlist objs ob)).
        { entailer!. apply denote_tc_test_eq_split; [apply arr_elem_valid; auto; lia | auto with valid_pointer]. }
        { forward. entailer!. }
        { assert_PROP (isptr (field_address (tarray tEntry cap) (SUB j) e)) as Hp
            by (entailer!; apply field_address_isptr; auto with field_compatible).
          match goal with H : _ = nullval |- _ => rewrite H in Hp; contradiction end. }
        forward. Exists j. entailer!.
    + forward_if.
      { destruct Htomb as [-> | [j [Hj [-> Hjn]]]]; entailer!.
        apply denote_tc_test_eq_split; [apply arr_elem_valid; auto; lia | auto with valid_pointer]. }
      { forward. Exists (field_address (tarray tEntry cap) (SUB idx) e). entailer!.
        right. exists idx. split; [lia|]. split; auto. fixZ. auto. }
      { forward. Exists tomb. entailer!. }
  - forward.
    { rewrite Ez. entailer!. }
    rewrite Ez.
    forward_if.
    { entailer!. apply denote_tc_test_eq_split.
      - destruct Hk as [Hk | Hk]; simpl in Hk; [subst; auto with valid_pointer |].
        apply sepcon_valid_pointer2. apply (objlist_In_valid objs ob k 6 Hk).
      - apply sepcon_valid_pointer2. apply (objlist_In_valid objs ob key 6 H3). }
    + forward. Exists idx. entailer!. fixZ. auto.
    + forward. Exists tomb. entailer!.
  - Intros tomb'. forward.
    assert (Hb := and_bound (Int.add (Int.repr idx) (Int.repr 1)) (cap - 1) ltac:(rep_lia)).
    rewrite sub_repr.
    Exists (Int.unsigned (Int.and (Int.add (Int.repr idx) (Int.repr 1)) (Int.repr (cap - 1)))) tomb'.
    entailer!. rewrite Int.repr_unsigned. auto.
Qed.
