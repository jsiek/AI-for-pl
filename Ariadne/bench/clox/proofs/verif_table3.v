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
Proof.
  start_function. unfold table_val, table_heap. Intros.
  forward_call (existT (fun t => list (reptype t)) tEntry [], nullval, 0, c, 0, gv).
  { destruct (eq_dec nullval nullval); [|contradiction]. cancel. }
  { simpl. rep_lia. }
  destruct (zeq c 0); [lia|]. Intros ne.
  simpl projT1. simpl projT2.
  replace (Z.min 0 c) with 0 by lia.
  change (sublist 0 0 (@nil (reptype tEntry))) with (@nil (reptype tEntry)). rewrite app_nil_l.
  forward_for_simple_bound c (EX i : Z, PROP ()
     LOCAL (temp _entries ne; temp _table t; temp _capacity (vint c); gvars gv)
     SEP (mem_mgr gv; data_at Ews tTable (vint cnt, (vint cap, e)) t;
          if zeq cap 0 then !! (e = nullval) && emp
          else (malloc_token Ews (tarray tEntry cap) e * data_at Ews (tarray tEntry cap) es e);
          objlist objs ob; malloc_token Ews (tarray tEntry c) ne;
          data_at Ews (tarray tEntry c) (Zrepeat nil_entry i ++ Zrepeat (default_val tEntry) (c - i)) ne))%assert.
  - entailer!.
  - forward.
    assert_PROP (field_compatible (tarray tEntry c) [] ne) by entailer!.
    match goal with |- context [@Znth ?A ?d i (Zrepeat nil_entry i ++ Zrepeat (default_val tEntry) (c - i))] =>
      replace (@Znth A d i (Zrepeat nil_entry i ++ Zrepeat (default_val tEntry) (c - i)))
        with (default_val tEntry) by (symmetry; list_solve)
    end.
    change (Vlong (Int64.repr (Int.signed (Int.repr 0)))) with nullval.
    rewrite (focus_elem Ews tEntry c i) by (auto; list_solve). Intros.
    rewrite upd_Znth_same by list_solve.
    rewrite (entry_value_split2 Ews). simpl fst. simpl snd. Intros.
    forward_call (field_address tEntry (DOT _value) (field_address (tarray tEntry c) (SUB i) ne),
                  1, false, Float.of_int (Int.repr 0), nullval).
    { entailer!. rewrite (arr_addr2 c i ne) by auto.
      rewrite eval_field_value by (apply fc_elem; auto). reflexivity. }
    entailer!.
    sep_apply (init_unfocus c i ne). cancel.
  - replace (c - c) with 0 by lia. change (Zrepeat (default_val tEntry) 0) with (@nil (reptype tEntry)).
    rewrite app_nil_r.
    forward. forward.
    forward_loop (EX i : Z, EX k : Z, EX es2 : list (reptype tEntry),
      PROP (0 <= i <= cap; 0 <= k <= i; Zlength es2 = c; Forall entry_ok es2; Forall (key_ok objs) es2)
      LOCAL (temp _i__1 (vint i); temp _entries ne; temp _table t; temp _capacity (vint c); gvars gv)
      SEP (mem_mgr gv; data_at Ews tTable (vint k, (vint cap, e)) t;
           if zeq cap 0 then !! (e = nullval) && emp
           else (malloc_token Ews (tarray tEntry cap) e * data_at Ews (tarray tEntry cap) es e);
           objlist objs ob; malloc_token Ews (tarray tEntry c) ne;
           data_at Ews (tarray tEntry c) es2 ne))%assert
    continue: (EX i : Z, EX k : Z, EX es2 : list (reptype tEntry),
      PROP (0 <= i < cap; 0 <= k <= i + 1; Zlength es2 = c; Forall entry_ok es2; Forall (key_ok objs) es2)
      LOCAL (temp _i__1 (vint i); temp _entries ne; temp _table t; temp _capacity (vint c); gvars gv)
      SEP (mem_mgr gv; data_at Ews tTable (vint k, (vint cap, e)) t;
           if zeq cap 0 then !! (e = nullval) && emp
           else (malloc_token Ews (tarray tEntry cap) e * data_at Ews (tarray tEntry cap) es e);
           objlist objs ob; malloc_token Ews (tarray tEntry c) ne;
           data_at Ews (tarray tEntry c) es2 ne))%assert
    break: (EX k : Z, EX es2 : list (reptype tEntry),
      PROP (0 <= k <= cap; Zlength es2 = c; Forall entry_ok es2; Forall (key_ok objs) es2)
      LOCAL (temp _entries ne; temp _table t; temp _capacity (vint c); gvars gv)
      SEP (mem_mgr gv; data_at Ews tTable (vint k, (vint cap, e)) t;
           if zeq cap 0 then !! (e = nullval) && emp
           else (malloc_token Ews (tarray tEntry cap) e * data_at Ews (tarray tEntry cap) es e);
           objlist objs ob; malloc_token Ews (tarray tEntry c) ne;
           data_at Ews (tarray tEntry c) es2 ne))%assert.
    + assert (Hn1 : Forall entry_ok (Zrepeat nil_entry c))
        by (apply Forall_Zrepeat'; unfold nil_entry; simpl; split; [auto | repeat split; simpl; auto]).
      assert (Hn2 : Forall (key_ok objs) (Zrepeat nil_entry c))
        by (apply Forall_Zrepeat'; left; reflexivity).
      Exists 0 0 (Zrepeat nil_entry c). entailer!.
    + Intros i k es2. forward.
      forward_if.
      2:{ forward. Exists k es2. entailer!. }
      destruct (zeq cap 0) as [Hc0|Hc0]; [lia|]. Intros.
      forward. forward.
      assert_PROP (field_compatible (tarray tEntry cap) [] e) by entailer!.
      rewrite (arr_addr3 cap i e) by (auto; lia).
      rewrite (focus_elem Ews tEntry cap i es e) by (auto; lia). Intros.
      assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB i) e)) as Hfe
        by (apply prop_right; apply fc_elem; auto; lia).
      match goal with |- context [data_at Ews tEntry (@Znth ?A ?d i es) _] =>
        assert (Hok : entry_ok (@Znth A d i es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
        assert (Hko : key_ok objs (@Znth A d i es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
        destruct (entry_split (@Znth A d i es)) as (k0 & vt & vb & vn & vo & Ez);
        rewrite Ez in *
      end.
      destruct Hok as [Hk Hv]. set (v0 := (vt, (vb, (vn, vo)))) in *.
      remember (field_address (tarray tEntry cap) (SUB i) e) as ent eqn:Hent.
      assert (Hk0 : offset_val 0 ent = field_address tEntry (DOT _key) ent) by (apply offset0_key; auto).
      forward.
      forward_if.
      { destruct Hko as [Hn | Hin].
        - simpl in Hn. rewrite Hn. entailer!.
        - simpl in Hin. sep_apply (objlist_In_valid objs ob k0 6 Hin). entailer!. }
      * forward. Exists i k es2. subst ent. entailer!.
        rewrite (focus_elem Ews tEntry _ i es e) by (auto; lia). rewrite Ez. cancel.
      * destruct Hko as [Hn | Hin]; [simpl in Hn; contradiction | simpl in Hin].
        forward.
        forward_call (Ews, ne, c, es2, k0, objs, ob).
        Intros j.
        forward. forward.
        fold (field_address (tarray tEntry c) (SUB j) ne).
        assert_PROP (field_compatible (tarray tEntry c) [] ne) by entailer!.
        rewrite (focus_elem Ews tEntry c j es2 ne) by auto. Intros.
        assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry c) (SUB j) ne)) as Hfd
          by (apply prop_right; apply fc_elem; auto; lia).
        match goal with |- context [data_at Ews tEntry (@Znth ?A ?d j es2) _] =>
          destruct (entry_split (@Znth A d j es2)) as (k2 & wt & wb & wn & wo & Ez2);
          rewrite Ez2 in *
        end.
        remember (field_address (tarray tEntry c) (SUB j) ne) as dest eqn:Hdest.
        assert (Hk1 : offset_val 0 dest = field_address tEntry (DOT _key) dest) by (apply offset0_key; auto).
        forward.
        rewrite (fa_nil_da Ews tEntry).
        rewrite (entry_value_split2 Ews _ dest). rewrite (entry_value_split2 Ews _ ent).
        simpl fst. simpl snd. Intros.
        sep_apply (data_at_data_at_ Ews tValue (wt, (wb, (wn, wo))) (field_address tEntry (DOT _value) dest)).
        forward_call (Ews, field_address tEntry (DOT _value) dest, field_address tEntry (DOT _value) ent, v0).
        forward. forward.
        Exists i (k + 1) (upd_Znth j es2 (k0, v0)).
        subst ent dest.
        assert (Hok0 : entry_ok (k0, v0)) by (split; auto).
        assert (Hko0 : key_ok objs (k0, v0)) by (right; auto).
        entailer!.
        { split; [list_solve|]. split; apply Forall_upd_Znth; auto. }
        rewrite <- (focus_elem_upd Ews tEntry _ j es2 _ ne) by (auto; lia).
        rewrite (entry_value_split2 Ews (k0, v0)). simpl fst. simpl snd.
        rewrite (focus_elem Ews tEntry _ i es e) by (auto; lia).
        rewrite (entry_value_split2 Ews (Znth i es)). rewrite Ez. simpl fst. simpl snd.
        cancel.
    + Intros i k es2. forward. Exists (i + 1) k es2. entailer!.
    + Intros k es2.
      destruct (zeq cap 0) as [Hc0|Hc0].
      * Intros. subst e.
        assert (es = []) by (apply Zlength_nil_inv; lia). subst es.
        forward. forward.
        forward_call (existT (fun t => list (reptype t)) tEntry [], nullval, 0, 0, (sizeof tEntry * 0)%Z, gv).
        { subst cap. entailer!. }
        { destruct (eq_dec nullval nullval); [|contradiction]. cancel. }
        Intros vret.
        forward. forward.
        Exists k es2 ne. unfold table_heap. entailer!. rewrite if_false by lia. cancel.
      * Intros.
        assert_PROP (e <> nullval) by (entailer!; destruct e; try contradiction; discriminate).
        forward. forward.
        forward_call (existT (fun t => list (reptype t)) tEntry es, e, cap, 0, (sizeof tEntry * cap)%Z, gv).
        { destruct (eq_dec e nullval); [contradiction|]. simpl. cancel. }
        Intros vret.
        forward. forward.
        Exists k es2 ne. unfold table_heap. entailer!. rewrite if_false by lia. cancel.
Qed.
