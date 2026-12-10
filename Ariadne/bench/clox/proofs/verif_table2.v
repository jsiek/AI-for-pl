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
Proof.
  start_function. unfold table_val.
  forward.
  forward_if (PROP (cnt <> 0) LOCAL (temp _table t; temp _key key; temp _value vp)
    SEP (data_at sht tTable (vint cnt, (vint cap, e)) t; table_heap cap es e;
         objlist objs ob; data_at_ Ews tValue vp)).
  - forward. Exists false (default_val tValue). entailer!.
  - forward. entailer!.
  - unfold table_heap. Intros.
    destruct (zeq cap 0) as [Hc|Hc]; [tauto|]. Intros.
    forward. forward.
    forward_call (Ews, e, cap, es, key, objs, ob).
    Intros i.
    assert_PROP (field_compatible (tarray tEntry cap) [] e) by entailer!.
    rewrite (focus_elem Ews tEntry cap i es e) by auto. Intros.
    forward.
    fold (field_address (tarray tEntry cap) (SUB i) e).
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB i) e)) as Hfe by entailer!.
    match goal with |- context [data_at Ews tEntry (@Znth ?A ?d i es) _] =>
      assert (Hok : entry_ok (@Znth A d i es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
      assert (Hko : key_ok objs (@Znth A d i es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
      destruct (entry_split (@Znth A d i es)) as (k & vt & vb & vn & vo & Ez);
      rewrite Ez in *
    end.
    destruct Hok as [Hk Hv]. set (v := (vt, (vb, (vn, vo)))) in *.
    remember (field_address (tarray tEntry cap) (SUB i) e) as ent eqn:Hent.
    assert (Hk0 : offset_val 0 ent = field_address tEntry (DOT _key) ent) by (apply offset0_key; auto).
    forward.
    forward_if.
    { clear H10. destruct Hko as [Hn | Hin].
      - simpl in Hn. rewrite Hn. entailer!.
      - simpl in Hin. sep_apply (objlist_In_valid objs ob k 6 Hin). entailer!. }
    + try subst ent. forward. Exists false (default_val tValue). entailer!.
      unfold table_heap. rewrite if_false by auto. entailer!.
      rewrite <- Ez.
      rewrite <- (focus_elem Ews tEntry _ i es e) by auto. cancel.
    + try subst ent. rewrite (entry_value_split Ews (k, v)). simpl fst. simpl snd. Intros.
      match goal with |- context [data_at Ews tValue v ?p] => forward_call (Ews, vp, p, v) end.
      { entailer!. rewrite eval_field_value by auto. reflexivity. }
      forward. Exists true v. entailer!.
      unfold table_heap. rewrite if_false by auto. entailer!.
      rewrite (focus_elem Ews tEntry _ i es e) by auto.
      rewrite (entry_value_split Ews (Znth i es)). rewrite Ez. simpl fst. simpl snd. cancel.
Qed.

Lemma body_tableDelete : semax_body Vprog Gprog f_tableDelete tableDelete_spec.
Proof.
  start_function. unfold table_val.
  forward.
  forward_if (PROP (cnt <> 0) LOCAL (temp _table t; temp _key key)
    SEP (data_at Ews tTable (vint cnt, (vint cap, e)) t; table_heap cap es e;
         objlist objs ob)).
  - forward. Exists false es. entailer!.
  - forward. entailer!.
  - unfold table_heap. Intros.
    destruct (zeq cap 0) as [Hc|Hc]; [tauto|]. Intros.
    forward. forward.
    forward_call (Ews, e, cap, es, key, objs, ob).
    Intros i.
    assert_PROP (field_compatible (tarray tEntry cap) [] e) by entailer!.
    rewrite (focus_elem Ews tEntry cap i es e) by auto. Intros.
    forward.
    fold (field_address (tarray tEntry cap) (SUB i) e).
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB i) e)) as Hfe by entailer!.
    match goal with |- context [data_at Ews tEntry (@Znth ?A ?d i es) _] =>
      assert (Hok : entry_ok (@Znth A d i es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
      assert (Hko : key_ok objs (@Znth A d i es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
      destruct (entry_split (@Znth A d i es)) as (k & vt & vb & vn & vo & Ez);
      rewrite Ez in *
    end.
    destruct Hok as [Hk Hv]. set (v := (vt, (vb, (vn, vo)))) in *.
    remember (field_address (tarray tEntry cap) (SUB i) e) as ent eqn:Hent.
    assert (Hk0 : offset_val 0 ent = field_address tEntry (DOT _key) ent) by (apply offset0_key; auto).
    forward.
    forward_if.
    { clear H9. destruct Hko as [Hn | Hin].
      - simpl in Hn. rewrite Hn. entailer!.
      - simpl in Hin. sep_apply (objlist_In_valid objs ob k 6 Hin). entailer!. }
    + try subst ent. forward. Exists false es. entailer!.
      unfold table_heap. rewrite if_false by auto. entailer!.
      rewrite <- Ez.
      rewrite <- (focus_elem Ews tEntry _ i es e) by auto. cancel.
    + forward.
      rewrite (fa_nil_da Ews tEntry). rewrite (entry_value_split Ews). simpl fst. simpl snd. Intros.
      sep_apply (data_at_data_at_ Ews tValue v (field_address tEntry (DOT _value) ent)).
      forward_call (field_address tEntry (DOT _value) ent, 0, true, Float.of_int (Int.repr 0), nullval).
      forward.
      Exists true (upd_Znth i es (nullval, (vint 0, (Val.of_bool true, (Vfloat (Float.of_int (Int.repr 0)), nullval))))).
      try subst ent.
      entailer!.
      { apply Forall_upd_Znth; auto. left; reflexivity. }
      unfold table_heap. rewrite if_false by auto.
      assert (Hne : entry_ok (nullval, (vint 0, (Val.of_bool true, (Vfloat (Float.of_int (Int.repr 0)), nullval))))).
      { simpl. split; [auto|]. repeat split; simpl; auto. }
      entailer!.
      { split; [list_solve|]. apply Forall_upd_Znth; auto. }
      rewrite <- (focus_elem_upd Ews tEntry _ i es _ e) by (auto; lia).
      rewrite (entry_value_split Ews). simpl fst. simpl snd.
      change (Vlong (Int64.repr 0)) with nullval. cancel.
Qed.
