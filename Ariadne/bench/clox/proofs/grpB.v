(* Proofs of one group of a split run (ariadne/split.py). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.verif_object.
Require Import Clox.grpA.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.
Lemma vm_top_ramif : forall (p : val) (frs : list (reptype tFrame)) (cnt : val)
    (stk : list (reptype tValue)) (sp : val) (gl st : reptype tTable) (ini ou ob : val),
  data_at Ews tVM (frs, (cnt, (stk, (sp, (gl, (st, (ini, (ou, ob)))))))) p |--
  field_at Ews tVM (DOT _stackTop) sp p *
  (ALL q : val, field_at Ews tVM (DOT _stackTop) q p -*
     data_at Ews tVM (frs, (cnt, (stk, (q, (gl, (st, (ini, (ou, ob)))))))) p).
Proof.
  intros.
  apply (prop_from _ _ (field_compatible tVM [] p)).
  { eapply derives_trans; [apply data_at_local_facts | apply prop_derives; tauto]. }
  intro Hfc.
  unfold data_at at 1.
  eapply derives_trans.
  { eapply (nested_field_ramif Ews tVM [] [StructField _stackTop] _ _ p).
    - apply JMeq_refl.
    - simpl app. apply field_compatible_cons. split; [|exact Hfc].
      unfold in_members. vm_compute. repeat (try (left; reflexivity); right). }
  apply sepcon_derives; [apply derives_refl|].
  apply allp_right; intro q. apply (allp_left _ q). apply (allp_left _ q).
  rewrite prop_imp by apply JMeq_refl.
  apply wand_derives; [apply derives_refl|].
  unfold data_at. apply derives_refl.
Qed.

Lemma vm_data_top : forall gv frs js t stk gl st ini ou ob,
  vm_data gv frs js t stk gl st ini ou ob |--
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
  (ALL q : val, field_at Ews tVM (DOT _stackTop) q (gv _vm) -*
     data_at Ews tVM (frs, (vint (Zlength js), (stk, (q, (gl, (st, (ini, (ou, ob)))))))) (gv _vm)).
Proof. intros. unfold vm_data. apply vm_top_ramif. Qed.

Lemma stack_slot_pred : forall gv t,
  offset_val (- sizeof tValue) (stack_slot gv (t + 1)) = stack_slot gv t.
Proof.
  intros. unfold stack_slot. rewrite offset_offset_val. f_equal. simpl. lia.
Qed.

Lemma val_arg_none : forall gv stk sh vp v,
  data_at sh tValue v vp |-- val_arg gv stk sh vp v None.
Proof. intros. apply derives_refl. Qed.

Lemma val_arg_none' : forall gv stk sh vp v,
  val_arg gv stk sh vp v None |-- data_at sh tValue v vp.
Proof. intros. apply derives_refl. Qed.

Lemma const_fa : forall c x,
  field_at Ews tChunk (DOT _constants) x c |--
  data_at Ews tVArr x (field_address tChunk (DOT _constants) c).
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma const_af : forall c x,
  data_at Ews tVArr x (field_address tChunk (DOT _constants) c) |--
  field_at Ews tChunk (DOT _constants) x c.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma stack_slot_isptr : forall gv j,
  field_compatible tVM (DOT _stackTop) (gv _vm) -> isptr (stack_slot gv j).
Proof.
  intros gv j H. unfold stack_slot, field_address.
  rewrite if_true.
  - destruct (gv _vm); try (destruct H; contradiction). simpl. auto.
  - apply field_compatible_cons. split.
    + unfold in_members. vm_compute. repeat (try (left; reflexivity); right).
    + eapply fc_base; eauto.
Qed.

Lemma vm_top_back : forall p (frs : list (reptype tFrame)) (cnt : val)
    (stk : list (reptype tValue)) (gl st : reptype tTable) (ini ou ob : val) (r : val),
  field_at Ews tVM (DOT _stackTop) r p *
  (ALL q : val, field_at Ews tVM (DOT _stackTop) q p -*
     data_at Ews tVM (frs, (cnt, (stk, (q, (gl, (st, (ini, (ou, ob)))))))) p) |--
  data_at Ews tVM (frs, (cnt, (stk, (r, (gl, (st, (ini, (ou, ob)))))))) p.
Proof.
  intros. eapply derives_trans.
  - apply sepcon_derives; [apply derives_refl | apply (allp_left _ r); apply derives_refl].
  - rewrite sepcon_comm. apply wand_sepcon_adjoint. apply derives_refl.
Qed.

Lemma vm_props_t : forall gv U L t1 t2 s frs ini os,
  vm_props gv U L [] t1 s frs ini os -> 0 <= t2 <= 16384 -> vm_props gv U L [] t2 s frs ini os.
Proof.
  unfold vm_props. intros. intuition.
Qed.

Lemma vmw_t_nonneg : forall gv U L js t stk,
  vmw gv U L js t stk |-- !! (0 <= t).
Proof.
  intros. unfold vmw. rewrite vm_state_unfold. Intros frs gl st ini os.
  match goal with H : vm_props _ _ _ _ _ _ _ _ _ |- _ =>
    destruct H as (_&_&_&_&_&_&_&Ht&_) end.
  entailer!.
Qed.

Lemma body_addConstant: semax_body Vprog Gprog f_addConstant addConstant_spec.
Proof.
  start_function.
  assert_PROP (0 <= t) as Ht0 by (sep_apply (vmw_t_nonneg gv U L [] t stk); entailer!).
  sep_apply (push_res_cell gv U sh vp v).
  forward_call (gv, U, L, @nil Z, t, stk, vp, sh, v, @None Z, @None (val * Z), L).
  all: try solve [push_side].
  Intros.
  sep_apply (push_res_cell' gv U sh vp v).
  unfold vmw. repeat flatten_sepcon_in_SEP.
  assert (Hok : value_ok v) by (eapply value_in_ok; eauto).
  assert_PROP (field_compatible tChunk (DOT _constants) c) by entailer!.
  sep_apply (const_fa c (varray_val vals vcap varr)).
  forward_call (field_address tChunk (DOT _constants) c, vals, vcap, varr, sh, vp, v, gv).
  Intros vr. destruct vr as [vc va]. simpl fst in *. simpl snd in *.
  rewrite vm_state_unfold. Intros frs gl st ini os.
  match goal with H : vm_props _ _ _ _ _ _ _ _ _ |- _ => rename H into Hp end.
  sep_apply (vm_data_top gv frs [] (t + 1) (upd_Znth t stk v) gl st ini (head_ptr os) (head_ptr U)).
  assert_PROP (isptr (stack_slot gv (t + 1))) by (entailer!; apply stack_slot_isptr; auto).
  forward_call (gv, stack_slot gv (t + 1)).
  { cancel. }
  rewrite stack_slot_pred.
  sep_apply (vm_top_back (gv _vm) frs (vint (Zlength (@nil Z))) (upd_Znth t stk v) gl st ini (head_ptr os) (head_ptr U) (stack_slot gv t)).
  sep_apply (const_af c (varray_val (vals ++ [v]) vc va)).
  assert (Hl1 : Zlength (vals ++ [v]) = Zlength vals + 1)
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert_PROP (Zlength (vals ++ [v]) <= vc <= Int.max_signed) as Hlen
    by (unfold varray_heap; entailer!).
  pose proof (Zlength_nonneg vals).
  forward.
  forward.
  Exists vc va (upd_Znth t stk v). unfold vmw. rewrite vm_state_unfold.
  Exists frs gl st ini os. unfold vm_data.
  assert (Hp' : vm_props gv U L [] t (upd_Znth t stk v) frs ini os)
    by (eapply vm_props_t; eauto; lia).
  unfold varray_val at 3. simpl.
  entailer!.
  f_equal. rewrite Hl1. f_equal. lia.
Qed.

Lemma nodup_kind : forall (U : universe) x a b,
  NoDup (map fst U) -> In (x, a) U -> In (x, b) U -> a = b.
Proof.
  induction U as [|[y c] U IH]; intros x a b Hnd Ha Hb; [destruct Ha|].
  simpl in Hnd. inv Hnd. destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb].
  - inv Ha; inv Hb; auto.
  - inv Ha. exfalso. apply H1. apply (in_map fst) in Hb. auto.
  - inv Hb. exfalso. apply H1. apply (in_map fst) in Ha. auto.
  - eauto.
Qed.

Lemma string_not_lent : forall U L key,
  U_ok U -> lent_ok U L -> In (key, 6) U -> ~ In key L.
Proof.
  intros U L key [Hnd _] [_ HL] Hk Hin.
  rewrite Forall_forall in HL. destruct (HL key Hin) as [k [Hk6 Hk']].
  apply Hk6. eapply nodup_kind; eauto.
Qed.

Lemma string_hash_focus : forall gv U q,
  obj_body gv U 6 q |-- EX h : int, field_at Ews tString (DOT _hash) (Vint h) q *
    (field_at Ews tString (DOT _hash) (Vint h) q -* obj_body gv U 6 q).
Proof.
  intros. unfold obj_body. Intros s cp h. Exists h. cancel.
  rewrite <- wand_sepcon_adjoint. Exists s cp h. entailer!.
Qed.

Lemma objlist_hash_focus : forall gv U L key,
  In (key, 6) U -> ~ In key L -> NoDup (map fst U) ->
  objlist_l gv U L U |-- EX h : int, field_at Ews tString (DOT _hash) (Vint h) key *
    (field_at Ews tString (DOT _hash) (Vint h) key -* objlist_l gv U L U).
Proof.
  intros gv U L key Hin HL Hnd.
  rewrite (objlist_l_lend gv U L U key 6 Hin HL Hnd). unfold node.
  sep_apply (string_hash_focus gv U key). Intros h. Exists h. cancel.
  rewrite <- wand_sepcon_adjoint.
  cancel.
  rewrite sepcon_comm. apply modus_ponens_wand.
Qed.

Lemma and_bound' : forall x m, 0 <= m <= Int.max_unsigned ->
  0 <= Int.unsigned (Int.and x (Int.repr m)) <= m.
Proof.
  intros. rewrite Int.and_commut. pose proof (Int.and_le (Int.repr m) x).
  rewrite Int.unsigned_repr in H0 by lia. pose proof (Int.unsigned_range (Int.and (Int.repr m) x)). lia.
Qed.

Lemma entry_split' : forall x : reptype tEntry, exists k vt vb vn vo : val,
  x = (k, (vt, (vb, (vn, vo)))).
Proof. intros [k [vt [vb [vn vo]]]]. eauto 10. Qed.

Lemma Znth_indep_d' : forall {A} (d1 d2 : Inhabitant A) (l : list A) i,
  0 <= i < Zlength l -> @Znth A d1 i l = @Znth A d2 i l.
Proof.
  intros. unfold Znth. destruct (Z_lt_dec i 0); [lia|]. apply nth_indep.
  rewrite Zlength_correct in H. lia.
Qed.

Ltac fixZk Ek :=
  match type of Ek with @Znth _ _ ?i ?l = ?v =>
    let Hr := fresh in assert (Hr : 0 <= i < Zlength l) by lia;
    repeat match goal with |- context [@Znth ?A ?d i l] =>
      let E2 := fresh in
      assert (E2 : @Znth A d i l = v) by (rewrite <- Ek; apply Znth_indep_d'; exact Hr);
      rewrite E2; clear E2 end; clear Hr end.

Lemma arr_elem_valid0 : forall sh n (es : list (reptype tEntry)) e j,
  readable_share sh -> 0 <= j < n -> Zlength es = n ->
  data_at sh (tarray tEntry n) es e |-- valid_pointer (field_address (tarray tEntry n) (SUB j) e).
Proof.
  intros.
  assert_PROP (field_compatible (tarray tEntry n) [] e) by entailer!.
  rewrite (focus_elem sh tEntry n j es e) by auto.
  apply sepcon_valid_pointer1. apply sepcon_valid_pointer2.
  apply data_at_valid_ptr; auto. simpl. lia.
Qed.

Definition tomb_ok (cap : Z) (es : list (reptype tEntry)) (e tb : val) : Prop :=
  tb = nullval \/ exists j, 0 <= j < cap /\ tb = field_address (tarray tEntry cap) (SUB j) e /\
                            fst (Znth j es) = nullval.

Lemma entry_value_split' : forall sh (x : reptype tEntry) p,
  data_at sh tEntry x p =
  field_at sh tEntry (DOT _key) (fst x) p *
  data_at sh tValue (snd x) (field_address tEntry (DOT _value) p).
Proof.
  intros. destruct x as [k v]. unfold_data_at (data_at sh tEntry _ p).
  rewrite (field_at_data_at sh tEntry (DOT _value)). reflexivity.
Qed.

Lemma entry_join : forall sh k (v : reptype tValue) p,
  field_at sh tEntry (DOT _key) k p * data_at sh tValue v (field_address tEntry (DOT _value) p)
  |-- data_at sh tEntry (k, v) p.
Proof. intros. rewrite (entry_value_split' sh (k, v) p). apply derives_refl. Qed.

Lemma table_heap_pos: forall cap es e, cap <> 0 ->
  table_heap cap es e =
  !! (0 <= cap <= Int.max_signed /\ Zlength es = cap /\ Forall entry_ok es) &&
  (malloc_token Ews (tarray tEntry cap) e * data_at Ews (tarray tEntry cap) es e).
Proof. intros. unfold table_heap. rewrite if_false by auto. reflexivity. Qed.

Lemma unfocus_entry : forall sh cap i (es : list (reptype tEntry)) e (x : reptype tEntry),
  0 <= i < cap -> Zlength es = cap -> field_compatible (tarray tEntry cap) [] e ->
  Znth i es = x ->
  data_at sh (tarray tEntry i) (sublist 0 i es) e *
  data_at sh tEntry x (field_address (tarray tEntry cap) [ArraySubsc i] e) *
  data_at sh (tarray tEntry (cap - (i+1))) (sublist (i+1) cap es)
    (field_address0 (tarray tEntry cap) [ArraySubsc (i+1)] e)
  |-- data_at sh (tarray tEntry cap) es e.
Proof. intros. subst x. rewrite (focus_elem sh tEntry cap i es e) by auto. apply derives_refl. Qed.

Lemma unfocus_entry_upd : forall sh cap i (es : list (reptype tEntry)) e (x : reptype tEntry),
  0 <= i < cap -> Zlength es = cap -> field_compatible (tarray tEntry cap) [] e ->
  data_at sh (tarray tEntry i) (sublist 0 i es) e *
  data_at sh tEntry x (field_address (tarray tEntry cap) [ArraySubsc i] e) *
  data_at sh (tarray tEntry (cap - (i+1))) (sublist (i+1) cap es)
    (field_address0 (tarray tEntry cap) [ArraySubsc (i+1)] e)
  |-- data_at sh (tarray tEntry cap) (upd_Znth i es x) e.
Proof. intros. rewrite (focus_elem_upd sh tEntry cap i es x e) by auto. apply derives_refl. Qed.

Ltac vp_find tac :=
  first [ tac
        | apply sepcon_valid_pointer1; vp_find tac
        | apply sepcon_valid_pointer2; vp_find tac ].

Lemma off0_fa: forall p, field_compatible tEntry [] p -> offset_val 0 p = field_address tEntry (DOT _key) p.
Proof. intros. rewrite field_compatible_field_address by auto with field_compatible. reflexivity. Qed.

Lemma field_address_eq_fold: forall cap i e,
  field_address (tarray tEntry cap) (SUB i) e =
  (if field_compatible_dec (tarray tEntry cap) (SUB i) e
   then offset_val (nested_field_offset (tarray tEntry cap) (SUB i)) e else Vundef).
Proof. reflexivity. Qed.

Lemma body_tableGet: semax_body Vprog Gprog f_tableGet tableGet_spec.
Proof.
  start_function.
  destruct H as [Hc [Hcap Hes]].
  unfold table_val.
  forward.
  forward_if.
  { forward. Exists false (default_val tValue). entailer!. }
  assert (Hc0 : cnt <> 0) by (intro; subst; contradiction).
  rewrite table_heap_pos by lia. Intros.
  forward. forward.
  forward_call (Ews, e, cap, es, key, gv, U, L).
  Intros i.
  assert (HL : ~ In key L) by (eapply string_not_lent; eauto).
  assert (Hnd : NoDup (map fst U)) by (match goal with H : U_ok U |- _ => destruct H; auto end).
  match goal with H : fst (Znth i es) = nullval \/ _ |- _ => rename H into Hk end.
  assert_PROP (field_compatible (tarray tEntry cap) [] e) as Hfc by entailer!.
  rewrite (focus_elem Ews tEntry cap i es e) by (auto; lia).
  destruct (entry_split' (Znth i es)) as (k & vt & vb & vn & vo & Ek).
  assert (Hein : entry_in U (Znth i es))
    by (rewrite Forall_forall in Hes; apply Hes; apply Znth_In; lia).
  assert (Heok : entry_ok (Znth i es))
    by (match goal with H : Forall entry_ok es |- _ => rewrite Forall_forall in H; apply H end;
        apply Znth_In; lia).
  assert (Hin_e : In (Znth i es) es) by (apply Znth_In; lia).
  rewrite Ek in Hk, Hein, Heok, Hin_e. simpl in Hk. destruct Hein as [_ Hvin]. destruct Heok as [Hktc Hvok].
  simpl snd in Hvin, Hvok.
  fixZk Ek. Intros.
  forward.
  rewrite <- (field_address_eq_fold cap i e).
  assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB i) e)) as Hfe
    by entailer!.
  pose proof (off0_fa _ Hfe) as Eo.
  forward.
  forward_if.
  { destruct Hk as [-> | ->].
    - apply denote_tc_test_eq_split; apply valid_pointer_null.
    - apply denote_tc_test_eq_split; [| apply valid_pointer_null].
      vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto]). }
  { sep_apply (unfocus_entry Ews cap i es e (k, (vt, (vb, (vn, vo)))) ltac:(lia) ltac:(auto) Hfc
      ltac:(rewrite <- Ek; apply Znth_indep_d'; lia)).
    forward. Exists false (default_val tValue). rewrite table_heap_pos by lia. entailer!. }
  rewrite (entry_value_split' Ews (k, (vt, (vb, (vn, vo))))). simpl fst. simpl snd.
  assert (Ev : field_address tEntry (DOT _value) (field_address (tarray tEntry cap) (SUB i) e) =
               offset_val 8 (field_address (tarray tEntry cap) (SUB i) e))
    by (rewrite field_compatible_field_address by auto with field_compatible; reflexivity).
  rewrite Ev.
  forward_call (Ews, vp, offset_val 8 (field_address (tarray tEntry cap) (SUB i) e),
                (vt, (vb, (vn, vo))), false).
  { cbv iota. cancel. }
  cbv iota. rewrite <- Ev.
  sep_apply (entry_join Ews k (vt, (vb, (vn, vo))) (field_address (tarray tEntry cap) (SUB i) e)).
  sep_apply (unfocus_entry Ews cap i es e (k, (vt, (vb, (vn, vo)))) ltac:(lia) ltac:(auto) Hfc
      ltac:(rewrite <- Ek; apply Znth_indep_d'; lia)).
  forward. Exists true (vt, (vb, (vn, vo))). rewrite table_heap_pos by lia. entailer!.
  all: destruct Hk as [Ekn | Ekk];
    [ subst k; exfalso;
      match goal with H : _ |- _ =>
        solve [ inv H | simpl in H; inv H | apply H; reflexivity | contradiction ] end
    | subst k; first [ exact Hin_e | intros _; exact Hin_e ] ].
Qed.

Definition tomb_v : reptype tValue :=
  (vint 0, (Val.of_bool true, (Vfloat (Float.of_int (Int.repr 0)), nullval))).

Lemma body_tableDelete: semax_body Vprog Gprog f_tableDelete tableDelete_spec.
Proof.
  start_function.
  destruct H as [Hc [Hcap Hes]].
  unfold table_val.
  forward.
  forward_if.
  { forward. Exists false es. entailer!. split; auto. }
  assert (Hc0 : cnt <> 0) by (intro; subst; contradiction).
  rewrite table_heap_pos by lia. Intros.
  forward. forward.
  forward_call (Ews, e, cap, es, key, gv, U, L).
  Intros i.
  assert (HL : ~ In key L) by (eapply string_not_lent; eauto).
  assert (Hnd : NoDup (map fst U)) by (match goal with H : U_ok U |- _ => destruct H; auto end).
  match goal with H : fst (Znth i es) = nullval \/ _ |- _ => rename H into Hk end.
  assert_PROP (field_compatible (tarray tEntry cap) [] e) as Hfc by entailer!.
  rewrite (focus_elem Ews tEntry cap i es e) by (auto; lia).
  destruct (entry_split' (Znth i es)) as (k & vt & vb & vn & vo & Ek).
  assert (Heok : entry_ok (Znth i es))
    by (match goal with H : Forall entry_ok es |- _ => rewrite Forall_forall in H; apply H end;
        apply Znth_In; lia).
  rewrite Ek in Hk, Heok. simpl in Hk. destruct Heok as [Hktc Hvok].
  fixZk Ek. Intros.
  forward.
  rewrite <- (field_address_eq_fold cap i e).
  assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB i) e)) as Hfe
    by entailer!.
  pose proof (off0_fa _ Hfe) as Eo.
  forward.
  forward_if.
  { destruct Hk as [-> | ->].
    - apply denote_tc_test_eq_split; apply valid_pointer_null.
    - apply denote_tc_test_eq_split; [| apply valid_pointer_null].
      vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto]). }
  { sep_apply (unfocus_entry Ews cap i es e (k, (vt, (vb, (vn, vo)))) ltac:(lia) ltac:(auto) Hfc
      ltac:(rewrite <- Ek; apply Znth_indep_d'; lia)).
    forward. Exists false es. rewrite table_heap_pos by lia. entailer!. split; auto. }
  rewrite (entry_value_split' Ews (k, (vt, (vb, (vn, vo))))). simpl fst. simpl snd. Intros.
  forward.
  assert (Ev : field_address tEntry (DOT _value) (field_address (tarray tEntry cap) (SUB i) e) =
               offset_val 8 (field_address (tarray tEntry cap) (SUB i) e))
    by (rewrite field_compatible_field_address by auto with field_compatible; reflexivity).
  rewrite Ev.
  sep_apply (data_at_data_at_ Ews tValue (vt, (vb, (vn, vo)))
               (offset_val 8 (field_address (tarray tEntry cap) (SUB i) e))).
  forward_call (offset_val 8 (field_address (tarray tEntry cap) (SUB i) e), 0, true,
                Float.of_int (Int.repr 0), nullval).
  rewrite <- Ev.
  pose (x := tomb_v).
  sep_apply (entry_join Ews nullval x (field_address (tarray tEntry cap) (SUB i) e)).
  sep_apply (unfocus_entry_upd Ews cap i es e (nullval, x) ltac:(lia) ltac:(auto) Hfc).
  forward.
  Exists true (upd_Znth i es (nullval, x)). rewrite table_heap_pos by lia.
  entailer!.
  all: repeat split; try lia; auto.
  all: apply Forall_upd_Znth; auto.
  - split; [left; reflexivity|]. unfold x, tomb_v, value_in.
    split; [exists 0; split; [reflexivity | lia]|].
    repeat split; simpl; auto.
    intro Hc3. apply Vint_inj in Hc3. apply (f_equal Int.unsigned) in Hc3.
    rewrite !Int.unsigned_repr in Hc3 by rep_lia. lia.
  - unfold x, tomb_v, entry_ok, value_ok. simpl. repeat split; auto.
    all: rewrite Int.signed_repr by rep_lia; rep_lia.
Qed.

Lemma entry_add_ptr : forall cap e i,
  field_compatible (tarray tEntry cap) [] e -> 0 <= i < cap -> cap <= Int.max_signed ->
  force_val (sem_binary_operation' Oadd (tptr tEntry) tint e (vint i)) =
  field_address (tarray tEntry cap) (SUB i) e.
Proof.
  intros. rewrite field_address_offset by auto with field_compatible.
  destruct e; try (destruct H; contradiction). simpl. f_equal.
  unfold Ptrofs.of_ints. rewrite Int.signed_repr by rep_lia. rewrite ptrofs_mul_repr. f_equal.
Qed.

Lemma body_tableAddAll: semax_body Vprog Gprog f_tableAddAll tableAddAll_spec.
Proof.
  start_function.
  destruct H as [Hca [Hcapa Hesa]]. unfold MAXCAP in Hcapa.
  unfold table_val.
  assert_PROP (0 <= capa) as Hc0 by (unfold table_heap; entailer!).
  forward.
  forward_loop
   (EX i : Z, EX cnt' : Z, EX cap' : Z, EX es' : list (reptype tEntry), EX e' : val,
    PROP (0 <= i <= capa; table_in U cnt' cap' es';
          forall x, In x es' -> fst x <> nullval -> In x esb \/ In x esa)
    LOCAL (temp _i (vint i); temp _from a; temp _to b; gvars gv)
    SEP (mem_mgr gv; data_at Ews tTable (vint cnta, (vint capa, ea)) a; table_heap capa esa ea;
         data_at Ews tTable (table_val cnt' cap' e') b; table_heap cap' es' e';
         objlist_l gv U L U))%assert
  continue:
   (EX i : Z, EX cnt' : Z, EX cap' : Z, EX es' : list (reptype tEntry), EX e' : val,
    PROP (0 <= i < capa; table_in U cnt' cap' es';
          forall x, In x es' -> fst x <> nullval -> In x esb \/ In x esa)
    LOCAL (temp _i (vint i); temp _from a; temp _to b; gvars gv)
    SEP (mem_mgr gv; data_at Ews tTable (vint cnta, (vint capa, ea)) a; table_heap capa esa ea;
         data_at Ews tTable (table_val cnt' cap' e') b; table_heap cap' es' e';
         objlist_l gv U L U))%assert.
  { Exists 0 cntb capb esb eb. entailer!. all: intros; auto. }
  { Intros i cnt' cap' es' e'.
    forward.
    forward_if.
    2: { forward. Exists cnt' cap' es' e'. entailer!. }
    assert (Hcap0 : capa <> 0) by lia.
    rewrite (table_heap_pos capa) by auto. Intros.
    assert_PROP (field_compatible (tarray tEntry capa) [] ea) as Hfc by entailer!.
    forward.
    forward.
    rewrite (entry_add_ptr capa ea i) by (auto; lia).
    destruct (entry_split' (Znth i esa)) as (k & vt & vb & vn & vo & Ek).
    assert (Hein : entry_in U (Znth i esa))
      by (rewrite Forall_forall in Hesa; apply Hesa; apply Znth_In; lia).
    assert (Heok : entry_ok (Znth i esa))
      by (match goal with H : Forall entry_ok esa |- _ => rewrite Forall_forall in H; apply H end;
          apply Znth_In; lia).
    assert (Hia : In (Znth i esa) esa) by (apply Znth_In; lia).
    rewrite Ek in Hein, Heok, Hia. destruct Hein as [Hkn Hvin]. destruct Heok as [Hktc Hvok].
    simpl in Hkn, Hvin, Hvok.
    assert (Hnd : NoDup (map fst U)) by (destruct H2; auto).
    rewrite (focus_elem Ews tEntry capa i esa ea) by (auto; lia).
    fixZk Ek. Intros.
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry capa) (SUB i) ea)) as Hfe
      by entailer!.
    pose proof (off0_fa _ Hfe) as Eo.
    forward.
    forward_if
      (EX cnt2 : Z, EX cap2 : Z, EX es2 : list (reptype tEntry), EX e2 : val,
       PROP (table_in U cnt2 cap2 es2;
             forall x, In x es2 -> fst x <> nullval -> In x esb \/ In x esa)
       LOCAL (temp _i (vint i); temp _from a; temp _to b; gvars gv)
       SEP (mem_mgr gv; data_at Ews tTable (vint cnta, (vint capa, ea)) a;
            malloc_token Ews (tarray tEntry capa) ea; data_at Ews (tarray tEntry capa) esa ea;
            data_at Ews tTable (table_val cnt2 cap2 e2) b; table_heap cap2 es2 e2;
            objlist_l gv U L U))%assert.
    { destruct Hkn as [-> | Hk6].
      - apply denote_tc_test_eq_split; apply valid_pointer_null.
      - apply denote_tc_test_eq_split; [| apply valid_pointer_null].
        vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto;
                             eapply string_not_lent; eauto]). }
    { destruct Hkn as [-> | Hk6]; [contradiction|].
      forward.
      rewrite (entry_value_split' Ews (k, (vt, (vb, (vn, vo))))). simpl fst. simpl snd. Intros.
      assert (Ev : field_address tEntry (DOT _value) (field_address (tarray tEntry capa) (SUB i) ea) =
                   offset_val 8 (field_address (tarray tEntry capa) (SUB i) ea))
        by (rewrite field_compatible_field_address by auto with field_compatible; reflexivity).
      rewrite Ev.
      forward_call (gv, b, cnt', cap', es', e', k, U, L, Ews,
                    offset_val 8 (field_address (tarray tEntry capa) (SUB i) ea), (vt, (vb, (vn, vo)))).
      Intros vr. destruct vr as [[[[bb c2] p2] s2] e2]. simpl fst in *. simpl snd in *.
      rewrite <- Ev.
      sep_apply (entry_join Ews k (vt, (vb, (vn, vo))) (field_address (tarray tEntry capa) (SUB i) ea)).
      sep_apply (unfocus_entry Ews capa i esa ea (k, (vt, (vb, (vn, vo)))) ltac:(lia) ltac:(auto) Hfc
        ltac:(rewrite <- Ek; apply Znth_indep_d'; lia)).
      Exists c2 p2 s2 e2. entailer!.
      all: match goal with
           | Hs : forall x, In x ?l2 -> fst x <> nullval -> In x ?l1 \/ _ ,
             Hi : forall x, In x ?l1 -> fst x <> nullval -> _ |- _ =>
               let x := fresh "x" in let Hx := fresh "Hx" in let Hn := fresh "Hn" in
               intros x Hx Hn; destruct (Hs x Hx Hn) as [Hy | Hy];
               [ apply (Hi x Hy Hn) | subst x; right; exact Hia ] end. }
    { forward.
      sep_apply (unfocus_entry Ews capa i esa ea (k, (vt, (vb, (vn, vo)))) ltac:(lia) ltac:(auto) Hfc
        ltac:(rewrite <- Ek; apply Znth_indep_d'; lia)).
      Exists cnt' cap' es' e'. entailer!. }
    Intros c2 p2 s2 e2.
    Exists i c2 p2 s2 e2. entailer!. }
  { Intros i cnt' cap' es' e'. forward. Exists (i + 1) cnt' cap' es' e'. entailer!. }
Qed.

Lemma off8_fa : forall p, field_compatible tEntry [] p ->
  offset_val 0 (offset_val 8 p) = field_address tEntry (DOT _value DOT _type) p.
Proof.
  intros. rewrite field_compatible_field_address by auto with field_compatible.
  rewrite offset_offset_val. reflexivity.
Qed.

Lemma fa_entry_isptr : forall cap j e,
  field_compatible (tarray tEntry cap) [] e -> 0 <= j < cap ->
  isptr (field_address (tarray tEntry cap) (SUB j) e).
Proof. intros. apply field_address_isptr. auto with field_compatible. Qed.

Ltac null_ptr_contra :=
  match goal with H : ?x = ?n, Hp : isptr ?x |- _ =>
    rewrite H in Hp; simpl in Hp; contradiction end.

Ltac unf sh cap idx es e Hfc Ek :=
  match goal with |- context [data_at sh tEntry ?x (field_address (tarray tEntry cap) (SUB idx) e)] =>
    sep_apply (unfocus_entry sh cap idx es e x ltac:(lia) ltac:(auto) Hfc
                 ltac:(rewrite <- Ek; apply Znth_indep_d'; lia)) end.

Lemma body_findEntry: semax_body Vprog Gprog f_findEntry findEntry_spec.
Proof.
  start_function.
  assert (HL : ~ In key L) by (eapply string_not_lent; eauto).
  assert (Hnd : NoDup (map fst U)) by (destruct H4; auto).
  sep_apply (objlist_hash_focus gv U L key H2 HL Hnd). Intros h.
  forward.
  forward.
  sep_apply (modus_ponens_wand (field_at Ews tString (DOT _hash) (Vint h) key) (objlist_l gv U L U)).
  replace (Int.sub (Int.repr cap) (Int.repr 1)) with (Int.repr (cap - 1))
    by (unfold Int.sub; rewrite !Int.unsigned_repr by rep_lia; auto).
  assert_PROP (field_compatible (tarray tEntry cap) [] e) as Hfc by entailer!.
  forward.
  forward_loop
    (EX idx : Z, EX tb : val,
     PROP (0 <= idx < cap; tomb_ok cap es e tb)
     LOCAL (temp _index (Vint (Int.repr idx)); temp _tombstone tb; temp _entries e;
            temp _capacity (vint cap); temp _key key)
     SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e))%assert
  continue:
    (EX idx : Z, EX tb : val,
     PROP (0 <= idx < cap; tomb_ok cap es e tb)
     LOCAL (temp _index (Vint (Int.repr idx)); temp _tombstone tb; temp _entries e;
            temp _capacity (vint cap); temp _key key)
     SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e))%assert.
  { pose proof (and_bound' h (cap - 1) ltac:(rep_lia)).
    Exists (Int.unsigned (Int.and h (Int.repr (cap - 1)))) nullval.
    rewrite Int.repr_unsigned. entailer!. unfold tomb_ok. auto. }
  { Intros idx tb.
    forward. forward.
    assert (Ea : force_val (sem_binary_operation' Oadd (tptr tEntry) tuint e (vint idx)) = field_address (tarray tEntry cap) (SUB idx) e).
    { rewrite field_address_offset by auto with field_compatible.
      destruct e; try (destruct Hfc; contradiction). simpl. f_equal.
      unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Int.unsigned_repr by rep_lia. rewrite ptrofs_mul_repr. f_equal. }
    rewrite Ea. clear Ea.
    destruct (entry_split' (Znth idx es)) as (k & vt & vb & vn & vo & Ek).
    assert (Hein : entry_in U (Znth idx es))
      by (rewrite Forall_forall in H1; apply H1; apply Znth_In; lia).
    rewrite Ek in Hein. destruct Hein as [Hkn Hvin].
    simpl in Hvin. destruct Hvin as [[z [Hvt Hz]] _]. subst vt.
    assert (Hkp : k = nullval \/ (In (k, 6) U /\ isptr k)).
    { destruct Hkn as [Hkn | Hkn]; [auto | right; split; auto].
      destruct H4 as [_ Hfa]. rewrite Forall_forall in Hfa. apply (Hfa _ Hkn). }
    assert (Hktc : tc_val (tptr tString) k).
    { destruct Hkp as [-> | [_ Hp]]; [simpl; auto|]. destruct k; try contradiction; simpl; auto. }
    rewrite (focus_elem sh tEntry cap idx es e) by (auto; lia).
    fixZk Ek. Intros.
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB idx) e)) as Hfe
      by entailer!.
    pose proof (off0_fa _ Hfe) as Eo.
    pose proof (off8_fa _ Hfe) as Eo8.
    pose proof (fa_entry_isptr cap idx e Hfc ltac:(lia)) as Hep.
    forward.
    forward_if (EX tb2 : val,
      PROP (tomb_ok cap es e tb2)
      LOCAL (temp _index (vint idx); temp _tombstone tb2; temp _entries e;
             temp _capacity (vint cap); temp _key key)
      SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e))%assert.
    { destruct Hkp as [-> | [Hk6 _]].
      - apply denote_tc_test_eq_split; apply valid_pointer_null.
      - apply denote_tc_test_eq_split; [| apply valid_pointer_null].
        vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto;
                             eapply string_not_lent; eauto]). }
    { (* key == NULL *)
      subst k.
      forward.
      unf sh cap idx es e Hfc Ek.
      forward_if.
      - (* nil value: return *)
        destruct H6 as [-> | (j & Hj & -> & Hjn)].
        + forward_if (PROP () LOCAL (temp _t'1 (field_address (tarray tEntry cap) (SUB idx) e))
                      SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e)).
          all: try solve [apply denote_tc_test_eq_split; apply valid_pointer_null].
          all: try solve [exfalso; first [discriminate | solve [auto]]].
          all: try solve [forward; entailer!].
          forward. Exists idx. entailer!. left. rewrite Ek. reflexivity.
        + pose proof (fa_entry_isptr cap j e Hfc Hj) as Hjp.
          forward_if (PROP () LOCAL (temp _t'1 (field_address (tarray tEntry cap) (SUB j) e))
                      SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e)).
          all: try solve [apply denote_tc_test_eq_split; [| apply valid_pointer_null];
                          vp_find ltac:(solve [apply arr_elem_valid0; auto])].
          all: try solve [exfalso; first [discriminate | solve [auto] | null_ptr_contra]].
          all: try solve [forward; entailer!].
          forward. Exists j. entailer!.
      - (* deleted entry: a tombstone *)
        destruct H6 as [-> | (j & Hj & -> & Hjn)].
        + forward_if.
          all: try solve [apply denote_tc_test_eq_split; apply valid_pointer_null].
          all: try solve [exfalso; first [discriminate | solve [auto]]].
          forward. Exists (field_address (tarray tEntry cap) (SUB idx) e). entailer!.
          right. exists idx. split; [lia|]. split; auto. rewrite Ek. reflexivity.
        + pose proof (fa_entry_isptr cap j e Hfc Hj) as Hjp.
          forward_if.
          all: try solve [apply denote_tc_test_eq_split; [| apply valid_pointer_null];
                          vp_find ltac:(solve [apply arr_elem_valid0; auto])].
          all: try solve [exfalso; first [discriminate | solve [auto] | null_ptr_contra]].
          forward. Exists (field_address (tarray tEntry cap) (SUB j) e). entailer!.
          all: try (unfold tomb_ok; first [right; exists j; auto | eauto]).
    }
    { (* key <> NULL *)
      destruct Hkp as [Hk0 | [Hk6 Hkp]]; [contradiction|].
      assert (HkL : ~ In k L) by (eapply string_not_lent; eauto).
      forward.
      unf sh cap idx es e Hfc Ek.
      forward_if.
      { apply denote_tc_test_eq_split.
        - vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto]).
        - vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto]). }
      - forward. Exists idx. entailer!. right. rewrite Ek. reflexivity.
      - forward. Exists tb. entailer!.
    }
    { Intros tb2. forward.
      replace (Int.sub (Int.repr cap) (Int.repr 1)) with (Int.repr (cap - 1))
        by (unfold Int.sub; rewrite !Int.unsigned_repr by rep_lia; auto).
      rewrite add_repr.
      pose proof (and_bound' (Int.repr (idx + 1)) (cap - 1) ltac:(rep_lia)).
      Exists (Int.unsigned (Int.and (Int.repr (idx + 1)) (Int.repr (cap - 1)))) tb2.
      rewrite Int.repr_unsigned. entailer!. }
  }
Qed.

Lemma pv_focus : forall gv stk sh vp (v : reptype tValue) src U js t,
  readable_share sh ->
  val_arg gv stk sh vp v src * vm_state gv U [] js t stk |--
  EX sh' : share, !! readable_share sh' && (data_at sh' tValue v vp *
    (data_at sh' tValue v vp -* (val_arg gv stk sh vp v src * vm_state gv U [] js t stk))).
Proof.
  intros. destruct src as [k|].
  - unfold val_arg. Intros. subst vp v.
    match goal with H : (0 <= k < 16384)%Z |- _ => rename H into Hk end.
    Exists Ews. rewrite vm_state_unfold. Intros frs gl st ini os.
    match goal with Hp : vm_props _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof Hp as Hp'; destruct Hp' as (_&_&_&_&_&Hl&_) end.
    sep_apply (vm_slot_focus gv frs js t stk gl st ini (head_ptr os) (head_ptr U) k Hk Hl).
    entailer!.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tValue (Znth k stk) (stack_slot gv k))
                 (vm_data gv frs js t stk gl st ini (head_ptr os) (head_ptr U))).
    Exists frs gl st ini os. entailer!.
  - unfold val_arg. Exists sh. entailer!.
    rewrite <- wand_sepcon_adjoint. cancel.
Qed.

Lemma tsh_join : forall t p,
  data_at_ Ews t p * data_at_ (Share.comp Ews) t p |-- data_at_ Tsh t p.
Proof. intros. rewrite pv_tsh_split. apply derives_refl. Qed.

Lemma vmw_fold : forall gv U L js t stk,
  vm_state gv U L js t stk * lits gv * stdio gv * mem_mgr gv |-- vmw gv U L js t stk.
Proof. intros. unfold vmw. apply derives_refl. Qed.

Lemma stdio_fold : forall gv,
  data_at Ers FILEp (gv ___stdin_FILE) (gv _stdin) *
  data_at Ers FILEp (gv ___stdout_FILE) (gv _stdout) *
  data_at Ers FILEp (gv ___stderr_FILE) (gv _stderr) |-- stdio gv.
Proof. intros. unfold stdio. apply derives_refl. Qed.

Lemma lit_in : forall id, In id (map fst lit_table) -> exists s, In (id, s) lit_table.
Proof.
  intros id H. apply list_in_map_inv in H. destruct H as [[i s] [E H]]. simpl in E. subst. eauto.
Qed.

Lemma lits_focus' : forall gv m s, is_lit gv m s ->
  lits gv |-- cstring Ers s m * (cstring Ers s m -* lits gv).
Proof. intros gv m s [id [Hin ->]]. apply lits_focus; auto. Qed.

Ltac no_default_pv := exfalso; match goal with H : ?x <> ?x |- _ => apply H; reflexivity end.

Ltac get_lit id :=
  let s := fresh "s" in let Hs := fresh "Hs" in
  destruct (lit_in id ltac:(simpl; tauto)) as [s Hs].

Lemma body_printValue : semax_body Vprog Gprog f_printValue printValue_spec.
Proof.
  start_function.
  unfold vmw. repeat flatten_sepcon_in_SEP.
  sep_apply (pv_focus gv stk sh vp v src U js t SH). Intros sh'.
  remember (data_at sh' tValue v vp -* (val_arg gv stk sh vp v src * vm_state gv U [] js t stk)) as W eqn:EW.
  pose proof H as Hvin.
  destruct v as [vt [vb [vn vo]]]. destruct H as [[z [-> Hz]] [Hb [Hn [Ho Hobj]]]].
  forward.
  assert (Hz4 : z = 0 \/ z = 1 \/ z = 2 \/ z = 3) by lia.
  unfold stdio. repeat flatten_sepcon_in_SEP.
  destruct Hz4 as [-> | [-> | [-> | ->]]].
  - (* bool *)
    forward_if; try discriminate.
    + forward.
      forward_if (EX m : val,
        PROP (exists s, is_lit gv m s)
        LOCAL (temp _t'1 m; temp _value vp; gvars gv; lvar _buf (tarray tschar 32) v_buf)
        SEP (data_at sh' tValue (vint 0, (vb, (vn, vo))) vp; W; lits gv;
             data_at Ers FILEp (gv ___stdin_FILE) (gv _stdin);
             data_at Ers FILEp (gv ___stdout_FILE) (gv _stdout);
             data_at Ers FILEp (gv ___stderr_FILE) (gv _stderr); mem_mgr gv;
             data_at_ Tsh (tarray tschar 32) v_buf))%assert.
      { forward. Exists (gv ___stringlit_80). entailer!.
        get_lit ___stringlit_80. exists s. exists ___stringlit_80. auto. }
      { forward. Exists (gv ___stringlit_79). entailer!.
        get_lit ___stringlit_79. exists s. exists ___stringlit_79. auto. }
      Intros m. match goal with H : exists s, is_lit gv m s |- _ => destruct H as (s & Hm) end.
      replace_SEP 2 (cstring Ers s m * (cstring Ers s m -* lits gv)).
      { go_lowerx. rewrite sepcon_emp. apply lits_focus'; auto. }
      flatten_sepcon_in_SEP.
      forward.
      forward_call (Ers, m, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      sep_apply (modus_ponens_wand (cstring Ers s m) (lits gv)).
      forward.
      sep_apply (modus_ponens_wand (data_at sh' tValue (vint 0, (vb, (vn, vo))) vp)
        (val_arg gv stk sh vp (vint 0, (vb, (vn, vo))) src * vm_state gv U [] js t stk)).
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* nil *)
    forward_if; try discriminate.
    + forward.
      get_lit ___stringlit_78.
      replace_SEP 3 (cstring Ers s (gv ___stringlit_78) * (cstring Ers s (gv ___stringlit_78) -* lits gv)).
      { go_lowerx. rewrite sepcon_emp. apply lits_focus; auto. }
      flatten_sepcon_in_SEP.
      forward_call (Ers, gv ___stringlit_78, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      sep_apply (modus_ponens_wand (cstring Ers s (gv ___stringlit_78)) (lits gv)).
      forward.
      try rewrite EW; sep_apply (modus_ponens_wand (data_at sh' tValue (vint 1, (vb, (vn, vo))) vp)
        (val_arg gv stk sh vp (vint 1, (vb, (vn, vo))) src * vm_state gv U [] js t stk)).
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* number *)
    forward_if; try discriminate.
    + destruct vn; try contradiction.
      forward.
      rewrite pv_tsh_split. Intros.
      forward_call (v_buf, 32, f).
      Intros s.
      sep_apply (pv_cstringn_split Ews s 32 v_buf). Intros.
      forward.
      forward_call (Ews, v_buf, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      sep_apply (pv_cstringn_join Ews s 32 v_buf ltac:(auto)).
      sep_apply (tsh_join (tarray tschar 32) v_buf).
      forward.
      try rewrite EW; sep_apply (modus_ponens_wand (data_at sh' tValue (vint 2, (vb, (Vfloat f, vo))) vp)
        (val_arg gv stk sh vp (vint 2, (vb, (Vfloat f, vo))) src * vm_state gv U [] js t stk)).
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* object *)
    forward_if; try discriminate.
    + destruct (Hobj eq_refl) as [k Hk].
      try rewrite EW; sep_apply (modus_ponens_wand (data_at sh' tValue (vint 3, (vb, (vn, vo))) vp)
        (val_arg gv stk sh vp (vint 3, (vb, (vn, vo))) src * vm_state gv U [] js t stk)).
      flatten_sepcon_in_SEP.
      sep_apply (stdio_fold gv).
      sep_apply (vmw_fold gv U [] js t stk).
      forward_call (gv, U, js, t, stk, vp, sh, (vint 3, (vb, (vn, vo))), src, k).
      { try unfold obj_val. exists vb, vn, vo. auto. }
      forward.
      entailer!.
    + no_default_pv.
Qed.

Definition str_parts (k : val) (s : list byte) (cp : val) (h : int) : mpred :=
  field_at Ews tString (DOT _length) (vint (Zlength s)) k *
  field_at Ews tString (DOT _chars) cp k *
  field_at Ews tString (DOT _hash) (Vint h) k *
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp.

Lemma objlist_str_focus : forall gv U L k,
  In (k, 6) U -> ~ In k L -> NoDup (map fst U) ->
  objlist_l gv U L U |-- EX s : list byte, EX cp : val, EX h : int,
    !! (~ In Byte.zero s /\ Zlength s < Int.max_signed) &&
    (str_parts k s cp h * (str_parts k s cp h -* objlist_l gv U L U)).
Proof.
  intros gv U L k Hin HL Hnd.
  rewrite (objlist_l_lend gv U L U k 6 Hin HL Hnd) at 1. unfold node at 1.
  unfold obj_body at 1. Intros s cp h. Exists s cp h. unfold str_parts. entailer!.
  rewrite <- wand_sepcon_adjoint.
  rewrite (objlist_l_lend gv U L U k 6 Hin HL Hnd). unfold node. unfold obj_body.
  Exists s cp h. entailer!.
Qed.

Lemma chars_split : forall s cp,
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp =
  data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp *
  data_at Ews (tarray tschar (Zlength s + 1 - Zlength s)) (map Vbyte [Byte.zero])
    (field_address0 (tarray tschar (Zlength s + 1)) (SUB (Zlength s)) cp).
Proof.
  intros. rewrite map_app.
  apply (split2_data_at_Tarray_app (Zlength s) (Zlength s + 1) Ews tschar (map Vbyte s) (map Vbyte [Byte.zero])).
  - list_solve.
  - list_solve.
Qed.

Lemma chars_join : forall s cp,
  data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp *
  data_at Ews (tarray tschar (Zlength s + 1 - Zlength s)) (map Vbyte [Byte.zero])
    (field_address0 (tarray tschar (Zlength s + 1)) (SUB (Zlength s)) cp)
  |-- data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp.
Proof. intros. rewrite (chars_split s cp). apply derives_refl. Qed.

Lemma str_back : forall k s cp h P,
  field_at Ews tString (DOT _length) (vint (Zlength s)) k *
  field_at Ews tString (DOT _chars) cp k *
  field_at Ews tString (DOT _hash) (Vint h) k *
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp *
  (str_parts k s cp h -* P) |-- P.
Proof.
  intros. fold (str_parts k s cp h). apply modus_ponens_wand.
Qed.

Lemma body_tableFindString: semax_body Vprog Gprog f_tableFindString tableFindString_spec.
Proof.
  start_function.
  destruct H0 as [Hc [Hcap Hes]]. unfold MAXCAP in Hcap.
  assert (Hnd : NoDup (map fst U)) by (destruct H2; auto).
  unfold table_val.
  forward.
  forward_if.
  { forward. Exists nullval. entailer!. left. auto. }
  assert (Hc0 : cnt <> 0) by (intro; subst; contradiction).
  rewrite table_heap_pos by lia. Intros.
  forward.
  forward.
  replace (Int.sub (Int.repr cap) (Int.repr 1)) with (Int.repr (cap - 1))
    by (unfold Int.sub; rewrite !Int.unsigned_repr by rep_lia; auto).
  assert_PROP (field_compatible (tarray tEntry cap) [] e) as Hfc by entailer!.
  forward_loop
    (EX idx : Z,
     PROP (0 <= idx < cap)
     LOCAL (temp _index (Vint (Int.repr idx)); temp _table t; temp _chars c;
            temp _length (vint (Zlength b)); temp _hash (Vint h))
     SEP (data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
          data_at Ews (tarray tEntry cap) es e; objlist_l gv U L U;
          data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert
  continue:
    (EX idx : Z,
     PROP (0 <= idx < cap)
     LOCAL (temp _index (Vint (Int.repr idx)); temp _table t; temp _chars c;
            temp _length (vint (Zlength b)); temp _hash (Vint h))
     SEP (data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
          data_at Ews (tarray tEntry cap) es e; objlist_l gv U L U;
          data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert.
  { pose proof (and_bound' h (cap - 1) ltac:(rep_lia)).
    Exists (Int.unsigned (Int.and h (Int.repr (cap - 1)))).
    rewrite Int.repr_unsigned. entailer!. }
  { Intros idx.
    forward. forward. forward.
    assert (Ea : force_val (sem_binary_operation' Oadd (tptr tEntry) tuint e (vint idx)) = field_address (tarray tEntry cap) (SUB idx) e).
    { rewrite field_address_offset by auto with field_compatible.
      destruct e; try (destruct Hfc; contradiction). simpl. f_equal.
      unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Int.unsigned_repr by rep_lia. rewrite ptrofs_mul_repr. f_equal. }
    rewrite Ea. clear Ea.
    destruct (entry_split' (Znth idx es)) as (k & vt & vb & vn & vo & Ek).
    assert (Hein : entry_in U (Znth idx es))
      by (rewrite Forall_forall in Hes; apply Hes; apply Znth_In; lia).
    rewrite Ek in Hein. destruct Hein as [Hkn Hvin].
    simpl in Hvin. destruct Hvin as [[z [Hvt Hz]] _]. subst vt.
    assert (Hkp : k = nullval \/ (In (k, 6) U /\ isptr k)).
    { destruct Hkn as [Hkn | Hkn]; [auto | right; split; auto].
      destruct H2 as [_ Hfa]. rewrite Forall_forall in Hfa. apply (Hfa _ Hkn). }
    assert (Hktc : tc_val (tptr tString) k).
    { destruct Hkp as [-> | [_ Hp]]; [simpl; auto|]. destruct k; try contradiction; simpl; auto. }
    rewrite (focus_elem Ews tEntry cap idx es e) by (auto; lia).
    fixZk Ek. Intros.
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB idx) e)) as Hfe
      by entailer!.
    pose proof (off0_fa _ Hfe) as Eo.
    pose proof (off8_fa _ Hfe) as Eo8.
    forward.
    forward_if
      (PROP ()
       LOCAL (temp _index (vint idx); temp _table t; temp _chars c;
              temp _length (vint (Zlength b)); temp _hash (Vint h))
       SEP (data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
            data_at Ews (tarray tEntry cap) es e; objlist_l gv U L U;
            data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c)).
    { destruct Hkp as [-> | [Hk6 _]].
      - apply denote_tc_test_eq_split; apply valid_pointer_null.
      - apply denote_tc_test_eq_split; [| apply valid_pointer_null].
        vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto;
                             eapply string_not_lent; eauto]). }
    { (* key == NULL *)
      subst k.
      forward.
      unf Ews cap idx es e Hfc Ek.
      forward_if.
      - forward. Exists nullval. rewrite table_heap_pos by lia. entailer!; try (left; auto).
      - forward. entailer!. }
    { (* key <> NULL *)
      destruct Hkp as [Hk0 | [Hk6 Hkp]]; [contradiction|].
      assert (HkL : ~ In k L) by (eapply string_not_lent; eauto).
      forward.
      replace_SEP 5 (EX s : list byte, EX cp : val, EX h : int,
        !! (~ In Byte.zero s /\ Zlength s < Int.max_signed) &&
        (str_parts k s cp h * (str_parts k s cp h -* objlist_l gv U L U))).
      { go_lowerx. rewrite sepcon_emp. apply objlist_str_focus; auto. }
      Intros s cp hs.
      Intros. unfold str_parts at 1. Intros.
      forward.
      forward_if
        (EX v1 : int,
         PROP (v1 <> Int.zero -> Zlength s = Zlength b)
         LOCAL (temp _t'1 (Vint v1); temp _t'9 k;
                temp _entry (field_address (tarray tEntry cap) (SUB idx) e);
                temp _index (vint idx); temp _table t; temp _chars c;
                temp _length (vint (Zlength b)); temp _hash (Vint h))
         SEP (data_at Ews (tarray tEntry idx) (sublist 0 idx es) e;
              data_at Ews tEntry (k, (vint z, (vb, (vn, vo)))) (field_address (tarray tEntry cap) (SUB idx) e);
              data_at Ews (tarray tEntry (cap - (idx + 1))) (sublist (idx + 1) cap es)
                (field_address0 (tarray tEntry cap) (SUB (idx + 1)) e);
              field_at Ews tString (DOT _length) (vint (Zlength s)) k;
              field_at Ews tString (DOT _chars) cp k;
              field_at Ews tString (DOT _hash) (Vint hs) k;
              data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp;
              str_parts k s cp hs -* objlist_l gv U L U;
              data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
              data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert.
      { forward. forward. forward.
        Exists (if Int.eq hs h then Int.one else Int.zero). entailer!.
        all: try (destruct (Int.eq hs h); reflexivity).
        all: try (intros _; first [assumption | apply repr_inj_signed; try rep_lia; congruence]). }
      { forward. Exists Int.zero. entailer!. }
      Intros v1.
      forward_if
        (EX v2 : int,
         PROP ()
         LOCAL (temp _t'2 (Vint v2); temp _t'9 k;
                temp _entry (field_address (tarray tEntry cap) (SUB idx) e);
                temp _index (vint idx); temp _table t; temp _chars c;
                temp _length (vint (Zlength b)); temp _hash (Vint h))
         SEP (data_at Ews (tarray tEntry idx) (sublist 0 idx es) e;
              data_at Ews tEntry (k, (vint z, (vb, (vn, vo)))) (field_address (tarray tEntry cap) (SUB idx) e);
              data_at Ews (tarray tEntry (cap - (idx + 1))) (sublist (idx + 1) cap es)
                (field_address0 (tarray tEntry cap) (SUB (idx + 1)) e);
              field_at Ews tString (DOT _length) (vint (Zlength s)) k;
              field_at Ews tString (DOT _chars) cp k;
              field_at Ews tString (DOT _hash) (Vint hs) k;
              data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp;
              str_parts k s cp hs -* objlist_l gv U L U;
              data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
              data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert.
      { assert (Hlen : Zlength s = Zlength b)
          by (match goal with H : v1 <> Int.zero -> _ |- _ => apply H end; auto).
        forward. forward.
        rewrite (chars_split s cp). Intros.
        replace (data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp)
          with (data_at Ews (tarray tschar (Zlength b)) (map Vbyte s) cp) by (rewrite Hlen; reflexivity).
        forward_call (Ews, shc, cp, c, Zlength b, s, b).
        Intros i.
        replace (data_at Ews (tarray tschar (Zlength b)) (map Vbyte s) cp)
          with (data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp) by (rewrite Hlen; reflexivity).
        sep_apply (chars_join s cp).
        forward.
        Exists (if Int.eq i Int.zero then Int.one else Int.zero). entailer!.
        all: try (change (Int.repr 0) with Int.zero; destruct (Int.eq i Int.zero); reflexivity). }
      { forward. Exists Int.zero. entailer!. }
      Intros v2.
      forward_if.
      { forward.
        sep_apply (str_back k s cp hs (objlist_l gv U L U)).
        unf Ews cap idx es e Hfc Ek.
        forward.
        Exists k. rewrite table_heap_pos by lia. entailer!; try (right; auto). }
      { forward.
        sep_apply (str_back k s cp hs (objlist_l gv U L U)).
        unf Ews cap idx es e Hfc Ek.
        entailer!. } }
    { forward. forward.
      replace (Int.sub (Int.repr cap) (Int.repr 1)) with (Int.repr (cap - 1))
        by (unfold Int.sub; rewrite !Int.unsigned_repr by rep_lia; auto).
      rewrite add_repr.
      pose proof (and_bound' (Int.repr (idx + 1)) (cap - 1) ltac:(rep_lia)).
      Exists (Int.unsigned (Int.and (Int.repr (idx + 1)) (Int.repr (cap - 1)))).
      rewrite Int.repr_unsigned. entailer!. }
  }
Qed.
