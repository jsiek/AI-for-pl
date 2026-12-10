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

Lemma objlist_key_ptr : forall objs p q, In (q, 6) objs -> objlist objs p |-- !! isptr q.
Proof.
  intros. sep_apply (objlist_string_hash objs p q H). Intros h.
  rewrite field_at_isptr. Intros. apply prop_right. auto.
Qed.

Lemma body_tableSet : semax_body Vprog Gprog f_tableSet tableSet_spec.
Proof.
  start_function. unfold table_val.
  assert_PROP (0 <= cap) by (unfold table_heap; entailer!).
  forward. forward.
  forward_if (EX cnt1 : Z, EX cap1 : Z, EX es1 : list (reptype tEntry), EX e1 : val,
    PROP (0 <= cnt1 <= Z.max cnt cap; 0 < cap1 <= Z.max 8 (2 * cap); cap1 <= 16777216;
          Forall (key_ok objs) es1)
    LOCAL (temp _table t; temp _key key; temp _value vp; gvars gv)
    SEP (mem_mgr gv; data_at Ews tTable (vint cnt1, (vint cap1, e1)) t; table_heap cap1 es1 e1;
         objlist objs ob; data_at shv tValue v vp))%assert.
  - forward.
    forward_if (PROP () LOCAL (temp _t'1 (vint (if zlt cap 8 then 8 else 2 * cap));
                               temp _table t; temp _key key; temp _value vp; gvars gv)
       SEP (mem_mgr gv; data_at Ews tTable (vint cnt, (vint cap, e)) t; table_heap cap es e;
            objlist objs ob; data_at shv tValue v vp)).
    + forward. destruct (zlt cap 8); [|lia]. entailer!.
    + forward. forward. destruct (zlt cap 8); [lia|]. entailer!. f_equal. f_equal. lia.
    + forward.
      forward_call (gv, t, cnt, cap, es, e, objs, ob, if zlt cap 8 then 8 else (2 * cap)%Z).
      { destruct (zlt cap 8); lia. }
      Intros r. destruct r as [[cnt' es'] e']. simpl fst in *. simpl snd in *.
      Exists cnt' (if zlt cap 8 then 8 else (2 * cap)%Z) es' e'. unfold table_val. entailer!.
      destruct (zlt cap 8); lia.
  - forward.
    assert (cap <> 0).
    { intro Hz. assert (cnt = 0) by auto. subst cap cnt. vm_compute in H6. discriminate. }
    Exists cnt cap es e. entailer!.
  - Intros cnt1 cap1 es1 e1.
    unfold table_heap. Intros. destruct (zeq cap1 0) as [Hz|Hz]; [lia|]. Intros.
    forward. forward.
    forward_call (Ews, e1, cap1, es1, key, objs, ob).
    Intros j.
    forward.
    fold (field_address (tarray tEntry cap1) (SUB j) e1).
    assert_PROP (field_compatible (tarray tEntry cap1) [] e1) by entailer!.
    rewrite (focus_elem Ews tEntry cap1 j es1 e1) by auto. Intros.
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap1) (SUB j) e1)) as Hfe
      by (apply prop_right; apply fc_elem; auto; lia).
    match goal with |- context [data_at Ews tEntry (@Znth ?A ?d j es1) _] =>
      assert (Hok : entry_ok (@Znth A d j es1)) by (eapply (proj1 (@Forall_Znth A d es1 _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es1) by reflexivity end; lia]);
      assert (Hko : key_ok objs (@Znth A d j es1)) by (eapply (proj1 (@Forall_Znth A d es1 _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es1) by reflexivity end; lia]);
      destruct (entry_split (@Znth A d j es1)) as (k2 & wt & wb & wn & wo & Ez);
      rewrite Ez in *
    end.
    destruct Hok as [Hk Hv]. destruct Hv as [Hwt [Hwb [Hwn Hwo]]].
    remember (field_address (tarray tEntry cap1) (SUB j) e1) as ent eqn:Hent.
    assert (Hk0 : offset_val 0 ent = field_address tEntry (DOT _key) ent) by (apply offset0_key; auto).
    forward.
    destruct (eq_dec k2 nullval) as [Hkn|Hkn].
    + subst k2. destruct wt; try contradiction. rename i into ti.
      assert (Hent' : hide (ent = field_address (tarray tEntry cap1) (SUB j) e1)) by exact Hent.
      clear Hent.
      rewrite (entry_split3 Ews _ ent). simpl fst. simpl snd. Intros.
      forward.
      forward_if (EX b3 : bool, PROP ()
        LOCAL (temp _t'3 (Val.of_bool b3); temp _isNewKey (Val.of_bool true); temp _entry ent;
               temp _table t; temp _key key; temp _value vp; gvars gv)
        SEP (data_at Ews (tarray tEntry j) (sublist 0 j es1) e1;
             field_at Ews tEntry (DOT _key) nullval ent;
             field_at Ews tEntry (DOT _value) (Vint ti, (wb, (wn, wo))) ent;
             data_at Ews (tarray tEntry (cap1 - (j + 1))) (sublist (j + 1) cap1 es1)
               (field_address0 (tarray tEntry cap1) (SUB (j + 1)) e1);
             objlist objs ob; mem_mgr gv; data_at Ews tTable (vint cnt1, (vint cap1, e1)) t;
             malloc_token Ews (tarray tEntry cap1) e1; data_at shv tValue v vp))%assert.
      * forward. forward. Exists (Int.eq ti (Int.repr 1)).
        clear Hent' Hk0 Ez Hko H16; entailer!.
       
        all: first [reflexivity | (unfold Int.eq; destruct (zeq _ _); reflexivity) | (destruct (Int.eq ti (Int.repr 1)); reflexivity)].
      * exfalso. match goal with H : typed_false _ _ |- _ =>
          rewrite Int64.eq_true in H; unfold typed_false in H; simpl in H; discriminate end.
      * Intros b3.
        forward_if (EX cnt2 : Z, PROP (cnt1 <= cnt2 <= cnt1 + 1)
          LOCAL (temp _isNewKey (Val.of_bool true); temp _entry ent;
                 temp _table t; temp _key key; temp _value vp; gvars gv)
          SEP (data_at Ews (tarray tEntry j) (sublist 0 j es1) e1;
               field_at Ews tEntry (DOT _key) nullval ent;
               field_at Ews tEntry (DOT _value) (Vint ti, (wb, (wn, wo))) ent;
               data_at Ews (tarray tEntry (cap1 - (j + 1))) (sublist (j + 1) cap1 es1)
                 (field_address0 (tarray tEntry cap1) (SUB (j + 1)) e1);
               objlist objs ob; mem_mgr gv; data_at Ews tTable (vint cnt2, (vint cap1, e1)) t;
               malloc_token Ews (tarray tEntry cap1) e1; data_at shv tValue v vp))%assert.
        -- forward. forward. Exists (cnt1 + 1). entailer!.
        -- forward. Exists cnt1. entailer!.
        -- Intros cnt2.
           forward.
           rewrite value_fa_da.
           sep_apply (data_at_data_at_ Ews tValue (Vint ti, (wb, (wn, wo))) (field_address tEntry (DOT _value) ent)).
           forward_call (shv, field_address tEntry (DOT _value) ent, vp, v).
           forward.
           match goal with |- context [data_at Ews tTable (vint cnt2, (vint ?c, e1)) t] =>
             Exists true cnt2 c (upd_Znth j es1 (key, v)) e1 end.
           assert_PROP (isptr key) as Hkp by (match goal with H : In (key, 6) objs |- _ => sep_apply (objlist_key_ptr objs ob key H) end; entailer!).
           sep_apply (entry_join Ews key v ent).
           unfold hide in Hent'. subst ent.
           unfold table_val, table_heap. rewrite if_false by lia.
           rewrite <- (focus_elem_upd Ews tEntry _ j es1 (key, v) e1) by (auto; lia).
          
           try clear Hk0. try clear Ez. try clear Hko.
           entailer!.
           all: try (repeat split).
           all: try lia.
           all: try (apply Forall_upd_Znth; [assumption | unfold key_ok; simpl; right; assumption]).
           all: try (apply Forall_upd_Znth; [assumption | split; [destruct key; try contradiction; simpl; auto | assumption]]).
           all: try list_solve.
    + destruct Hko as [Hn|Hin]; [simpl in Hn; contradiction|simpl in Hin].
      assert (Hent' : hide (ent = field_address (tarray tEntry cap1) (SUB j) e1)) by exact Hent.
      clear Hent.
      assert_PROP (isptr k2) as Hk2 by (sep_apply (objlist_key_ptr objs ob k2 Hin); entailer!).
      destruct k2 as [ | ? | ? | ? | ? | kb ki]; try contradiction.
      rewrite (entry_split3 Ews _ ent). simpl fst. simpl snd. Intros.
      forward.
      all: lazymatch goal with |- semax _ _ _ _ => idtac | _ =>
             entailer!; sep_apply (objlist_In_valid objs ob (Vptr kb ki) 6 Hin); entailer! end.
     
      forward_if (PROP ()
        LOCAL (temp _t'3 (Val.of_bool false); temp _isNewKey (Val.of_bool false); temp _entry ent;
               temp _table t; temp _key key; temp _value vp; gvars gv)
        SEP (data_at Ews (tarray tEntry j) (sublist 0 j es1) e1;
             field_at Ews tEntry (DOT _key) (Vptr kb ki) ent;
             field_at Ews tEntry (DOT _value) (wt, (wb, (wn, wo))) ent;
             data_at Ews (tarray tEntry (cap1 - (j + 1))) (sublist (j + 1) cap1 es1)
               (field_address0 (tarray tEntry cap1) (SUB (j + 1)) e1);
             objlist objs ob; mem_mgr gv; data_at Ews tTable (vint cnt1, (vint cap1, e1)) t;
             malloc_token Ews (tarray tEntry cap1) e1; data_at shv tValue v vp)).
      * exfalso. match goal with H : typed_true _ _ |- _ =>
          unfold typed_true in H; simpl in H; discriminate end.
      * forward. clear Hent' Hk0 Ez; entailer!.
      *
        forward_if (PROP ()
          LOCAL (temp _isNewKey (Val.of_bool false); temp _entry ent;
                 temp _table t; temp _key key; temp _value vp; gvars gv)
          SEP (data_at Ews (tarray tEntry j) (sublist 0 j es1) e1;
               field_at Ews tEntry (DOT _key) (Vptr kb ki) ent;
               field_at Ews tEntry (DOT _value) (wt, (wb, (wn, wo))) ent;
               data_at Ews (tarray tEntry (cap1 - (j + 1))) (sublist (j + 1) cap1 es1)
                 (field_address0 (tarray tEntry cap1) (SUB (j + 1)) e1);
               objlist objs ob; mem_mgr gv; data_at Ews tTable (vint cnt1, (vint cap1, e1)) t;
               malloc_token Ews (tarray tEntry cap1) e1; data_at shv tValue v vp)).
        -- exfalso. match goal with H : Int.zero <> Int.zero |- _ => apply H; reflexivity end.
        -- forward. clear Hent' Hk0 Ez; entailer!.
        -- forward.
           rewrite value_fa_da.
           sep_apply (data_at_data_at_ Ews tValue (wt, (wb, (wn, wo))) (field_address tEntry (DOT _value) ent)).
           forward_call (shv, field_address tEntry (DOT _value) ent, vp, v).
           forward.
           match goal with |- context [data_at Ews tTable (vint cnt1, (vint ?c, e1)) t] =>
             Exists false cnt1 c (upd_Znth j es1 (key, v)) e1 end.
           assert_PROP (isptr key) as Hkp by (match goal with H : In (key, 6) objs |- _ => sep_apply (objlist_key_ptr objs ob key H) end; entailer!).
           sep_apply (entry_join Ews key v ent).
           unfold hide in Hent'. subst ent.
           unfold table_val, table_heap. rewrite if_false by lia.
           rewrite <- (focus_elem_upd Ews tEntry _ j es1 (key, v) e1) by (auto; lia).
          
           try clear Hk0. try clear Ez.
           entailer!.
           all: try (repeat split).
           all: try lia.
           all: try (apply Forall_upd_Znth; [assumption | unfold key_ok; simpl; right; assumption]).
           all: try (apply Forall_upd_Znth; [assumption | split; [destruct key; try contradiction; simpl; auto | assumption]]).
           all: try list_solve.
Qed.
