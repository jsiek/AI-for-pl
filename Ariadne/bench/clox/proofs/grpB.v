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
  ni_pre.
  forward_call (gv, U, L, @nil Z, t, stk, vp, sh, v, @None Z, @None (val * Z), L, false).
  all: try solve [push_side].
  Intros. ni_post.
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
