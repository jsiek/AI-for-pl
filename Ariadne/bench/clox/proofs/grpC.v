Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.verif_object.
Require Import Clox.grpA Clox.grpB Clox.grpB2.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

Lemma vm_strings_ramif : forall (p : val) (frs : list (reptype tFrame)) (cnt : val)
    (stk : list (reptype tValue)) (sp : val) (gl st : reptype tTable) (ini ou ob : val),
  data_at Ews tVM (frs, (cnt, (stk, (sp, (gl, (st, (ini, (ou, ob)))))))) p |--
  field_at Ews tVM (DOT _strings) st p *
  (ALL q : reptype tTable, field_at Ews tVM (DOT _strings) q p -*
     data_at Ews tVM (frs, (cnt, (stk, (sp, (gl, (q, (ini, (ou, ob)))))))) p).
Proof.
  intros.
  apply (prop_from _ _ (field_compatible tVM [] p)).
  { eapply derives_trans; [apply data_at_local_facts | apply prop_derives; tauto]. }
  intro Hfc.
  unfold data_at at 1.
  eapply derives_trans.
  { eapply (nested_field_ramif Ews tVM [] [StructField _strings] _ _ p).
    - apply JMeq_refl.
    - simpl app. apply field_compatible_cons. split; [|exact Hfc].
      unfold in_members. vm_compute. repeat (try (left; reflexivity); right). }
  apply sepcon_derives; [apply derives_refl|].
  apply allp_right; intro q. apply (allp_left _ q). apply (allp_left _ q).
  rewrite prop_imp by apply JMeq_refl.
  apply wand_derives; [apply derives_refl|].
  unfold data_at. apply derives_refl.
Qed.

Definition strings_addr (gv : globals) : val := field_address tVM (DOT _strings) (gv _vm).

Lemma vm_strings_focus : forall gv U frs js t stk gl st ini ou ob,
  vm_data gv frs js t stk gl st ini ou ob * table_at U st |--
  EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    !! table_in U cnt cap es &&
    (data_at Ews tTable (table_val cnt cap e) (strings_addr gv) * table_heap cap es e *
     (ALL q : reptype tTable, data_at Ews tTable q (strings_addr gv) -*
        vm_data gv frs js t stk gl q ini ou ob)).
Proof.
  intros. unfold vm_data, table_at. Intros cnt cap es e. subst st.
  Exists cnt cap es e.
  sep_apply (vm_strings_ramif (gv _vm) frs (vint (Zlength js)) stk (stack_slot gv t) gl
               (table_val cnt cap e) ini ou ob).
  rewrite field_at_data_at. unfold strings_addr.
  entailer!.
  apply allp_right; intro q. apply (allp_left _ q).
  apply wand_derives; [|apply derives_refl].
  rewrite field_at_data_at. apply derives_refl.
Qed.

Lemma vm_strings_back : forall gv frs js t stk gl ini ou ob q,
  data_at Ews tTable q (strings_addr gv) *
  (ALL q' : reptype tTable, data_at Ews tTable q' (strings_addr gv) -*
        vm_data gv frs js t stk gl q' ini ou ob) |--
  vm_data gv frs js t stk gl q ini ou ob.
Proof.
  intros. eapply derives_trans.
  - apply sepcon_derives; [apply derives_refl | apply (allp_left _ q); apply derives_refl].
  - rewrite sepcon_comm. apply wand_sepcon_adjoint. apply derives_refl.
Qed.

Lemma table_at_fold : forall U cnt cap es e,
  table_in U cnt cap es -> table_heap cap es e |-- table_at U (table_val cnt cap e).
Proof. intros. unfold table_at. Exists cnt cap es e. entailer!. Qed.

Lemma str_body : forall gv U r bs c h,
  ~ In Byte.zero bs -> Zlength bs < Int.max_signed ->
  field_at Ews tString (DOT _length) (vint (Zlength bs)) r *
  field_at Ews tString (DOT _chars) c r *
  field_at Ews tString (DOT _hash) (Vint h) r *
  spacer Ews 20 24 r * spacer Ews 36 40 r *
  malloc_token Ews (tarray tschar (Zlength bs + 1)) c *
  data_at Ews (tarray tschar (Zlength bs + 1)) (map Vbyte (bs ++ [Byte.zero])) c
  |-- obj_body gv U 6 r.
Proof. intros. unfold obj_body. Exists bs c h. entailer!. Qed.

Lemma nodup_app_L : forall (L M : list val),
  NoDup L -> NoDup M -> Forall (fun q => ~ In q M) L -> NoDup (L ++ M).
Proof.
  induction L as [|a L IH]; intros M HL HM HF; simpl; auto.
  inv HL. inv HF. constructor; auto.
  intro X. apply in_app_or in X. destruct X; contradiction.
Qed.

Lemma lent_ok_os : forall gv U L js t stk frs ini os,
  vm_props gv U L js t stk frs ini os -> NoDup (map fst os) ->
  Forall (fun e => In (fst e, 7) U) os -> lent_ok U (L ++ map fst os).
Proof.
  intros gv U L js t stk frs ini os Hp Hnd Hos.
  unfold vm_props in Hp.
  destruct Hp as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [HnL HfL] & H12).
  split.
  - apply nodup_app_L; auto.
  - apply Forall_app. split; auto.
    rewrite Forall_map. eapply Forall_impl; [|exact Hos].
    intros [u i] Hu. exists 7. split; [lia | exact Hu].
Qed.

Lemma vm_props_dec : forall gv U L js t stk frs ini os,
  vm_props gv U L js (t + 1) stk frs ini os -> Forall (fun j => 0 <= j <= t) js -> 0 <= t ->
  vm_props gv U L js t stk frs ini os.
Proof. unfold vm_props. intros. intuition lia. Qed.

Lemma vm_props_js : forall gv U L js t stk frs ini os,
  vm_props gv U L js t stk frs ini os -> Forall (fun j => 0 <= j <= t) js /\ 0 <= t.
Proof. unfold vm_props. intros. intuition lia. Qed.

(* ---------- the VM, or (ni = true) the VM inside initVM ---------- *)

Definition vm_props_ni (ni : bool) (gv : globals) (U : universe) (L : list val) (js : list Z)
    (t : Z) (stk : list (reptype tValue)) (frs : list (reptype tFrame)) (ini : val)
    (os : list (val * Z)) : Prop :=
  Zlength frs = 64 /\ Zlength js <= 64 /\
  (forall a, 0 <= a < Zlength js -> frame_in gv U (Znth a frs) (Znth a js)) /\
  (forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) /\
  Forall (fun j => 0 <= j <= t) js /\
  Zlength stk = 16384 /\ Forall (value_in U) stk /\ 0 <= t <= 16384 /\
  ini_ok ni U ini /\ U_ok U /\ lent_ok U L /\
  Forall (fun q => ~ In q (map fst os)) L.

Lemma vm_state_ni_unfold : forall ni gv U L js t stk,
  vm_state_ni ni gv U L js t stk =
  EX frs : list (reptype tFrame), EX gl : reptype tTable, EX st : reptype tTable,
  EX ini : val, EX os : list (val * Z),
    !! vm_props_ni ni gv U L js t stk frs ini os &&
    vm_data gv frs js t stk gl st ini (head_ptr os) (head_ptr U) *
     table_at U gl * table_at U st *
     open_chain gv U os (head_ptr os) *
     objlist_l gv U (L ++ map fst os) U.
Proof. intros. rewrite vm_state_ni_eq. reflexivity. Qed.

Lemma vmw_ni_split : forall ni gv U L js t stk,
  vmw_ni ni gv U L js t stk = vm_state_ni ni gv U L js t stk * lits gv * stdio gv * mem_mgr gv.
Proof. intros. destruct ni; reflexivity. Qed.

Lemma vmw_ni_fold : forall ni gv U L js t stk,
  vm_state_ni ni gv U L js t stk * lits gv * stdio gv * mem_mgr gv |-- vmw_ni ni gv U L js t stk.
Proof. intros. rewrite vmw_ni_split. apply derives_refl. Qed.

Lemma vm_props_ni_Uok : forall ni gv U L js t stk frs ini os,
  vm_props_ni ni gv U L js t stk frs ini os -> U_ok U.
Proof. intros. unfold vm_props_ni in H. tauto. Qed.

Lemma vm_props_ni_js : forall ni gv U L js t stk frs ini os,
  vm_props_ni ni gv U L js t stk frs ini os -> Forall (fun j => 0 <= j <= t) js /\ 0 <= t.
Proof. unfold vm_props_ni. intros. intuition lia. Qed.

Lemma vm_props_ni_dec : forall ni gv U L js t stk frs ini os,
  vm_props_ni ni gv U L js (t + 1) stk frs ini os -> Forall (fun j => 0 <= j <= t) js -> 0 <= t ->
  vm_props_ni ni gv U L js t stk frs ini os.
Proof. unfold vm_props_ni. intros. intuition lia. Qed.

Lemma lent_ok_os_ni : forall ni gv U L js t stk frs ini os,
  vm_props_ni ni gv U L js t stk frs ini os -> NoDup (map fst os) ->
  Forall (fun e => In (fst e, 7) U) os -> lent_ok U (L ++ map fst os).
Proof.
  intros ni gv U L js t stk frs ini os Hp Hnd Hos.
  destruct Hp as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [HnL HfL] & H12).
  split.
  - apply nodup_app_L; auto.
  - apply Forall_app. split; auto.
    rewrite Forall_map. eapply Forall_impl; [|exact Hos].
    intros [u i] Hu. exists 7. split; [lia | exact Hu].
Qed.

Lemma vm_state_fold_ni : forall ni gv U L js t stk frs gl st ini os,
  vm_props_ni ni gv U L js t stk frs ini os ->
  vm_data gv frs js t stk gl st ini (head_ptr os) (head_ptr U) * table_at U gl * table_at U st *
  open_chain gv U os (head_ptr os) * objlist_l gv U (L ++ map fst os) U |--
  vm_state_ni ni gv U L js t stk.
Proof. intros. rewrite vm_state_ni_unfold. Exists frs gl st ini os. entailer!. Qed.

Lemma vm_alloc_ni : forall ni gv U L js t stk q k frs gl st ini os,
  0 <= k <= 7 -> isptr q -> ~ In q L ->
  vm_props_ni ni gv U L js t stk frs ini os ->
  vm_data gv frs js t stk gl st ini (head_ptr os) q *
  table_at U gl * table_at U st * open_chain gv U os (head_ptr os) *
  objlist_l gv U (L ++ map fst os) U *
  node gv ((q, k) :: U) q k (head_ptr U)
  |-- !! (~ In q (map fst U)) && vm_state_ni ni gv ((q, k) :: U) L js t stk.
Proof.
  intros ni gv U L js t stk q k frs gl st ini os Hk Hq HqL Hp.
  apply (prop_from _ _ (~ In q (map fst os))).
  { unfold node. sep_apply (open_chain_fresh gv U os (head_ptr os) q (vint k, head_ptr U)).
    Intros. apply prop_right. auto. }
  intros Hqo.
  apply (prop_from _ _ (forall x k', In (x, k') U -> ~ In x (L ++ map fst os) -> x <> q)).
  { unfold node. sep_apply (objlist_fresh gv U (L ++ map fst os) U q (vint k, head_ptr U)).
    Intros. apply prop_right. auto. }
  intros Hqu.
  assert (Hfresh : ~ In q (map fst U)).
  { intros X. apply list_in_map_inv in X. destruct X as [[x k'] [E X]]. simpl in E. subst x.
    destruct (in_dec Val.eq q (L ++ map fst os)) as [I|I].
    - apply in_app_or in I. destruct I; contradiction.
    - exact (Hqu q k' X I eq_refl). }
  unfold vm_props_ni in Hp.
  destruct Hp as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & [Hnd Hfa] & [HnL HfL] & H12).
  assert (Hg : grows U ((q, k) :: U)) by apply grows_cons.
  assert (Hi : incl U ((q, k) :: U)) by (apply grows_incl; auto).
  assert (Hnd' : NoDup (map fst ((q, k) :: U))) by (simpl; constructor; auto).
  apply andp_right; [apply prop_right; auto|].
  rewrite vm_state_ni_unfold. Exists frs gl st ini os.
  rewrite (objlist_l_cons gv ((q, k) :: U) (L ++ map fst os) q k U).
  rewrite if_false by (intro I; apply in_app_or in I; destruct I; contradiction).
  sep_apply (objlist_l_mono gv U ((q, k) :: U) (L ++ map fst os) U Hi).
  sep_apply (open_chain_mono gv U ((q, k) :: U) os (head_ptr os) Hg Hnd').
  sep_apply (table_at_mono U ((q, k) :: U) gl Hi).
  sep_apply (table_at_mono U ((q, k) :: U) st Hi).
  change (head_ptr ((q, k) :: U)) with q.
  rewrite ?sepcon_andp_prop'. apply andp_right; [apply prop_right | cancel].
  unfold vm_props_ni, U_ok, lent_ok.
  refine (conj H1 (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj _ (conj H8 (conj _
           (conj (conj Hnd' _) (conj (conj HnL _) H12))))))))))).
  - intros a Ha. eapply frame_in_mono; eauto.
  - eapply Forall_impl; [|exact H7]. intros. eapply value_in_mono; eauto.
  - eapply ini_ok_mono; eauto.
  - constructor; try assumption. simpl. split; auto.
  - eapply Forall_impl; [|exact HfL]. intros x [k' [Hk' Hx]]. exists k'. split; auto.
Qed.

Ltac vm_open_ni :=
  rewrite vmw_ni_split, vm_state_ni_unfold;
  Intros frs gl st ini os;
  match goal with H : vm_props_ni _ _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof (head_ptr_pon _ (vm_props_ni_Uok _ _ _ _ _ _ _ _ _ _ H)) as Hh end;
  match goal with |- context [vm_data ?g ?f ?j ?t ?s ?a ?b ?c ?d ?e] =>
    sep_apply (vm_data_ramif g f j t s a b c d e) end.

Lemma body_allocateString : semax_body Vprog Gprog f_allocateString allocateString_spec.
Proof.
  start_function.
  match goal with H : ni = true -> _ |- _ => rename H into Hni end.
  rewrite pv_tsh_split. Intros.
  vm_open_ni.
  match goal with H : vm_props_ni _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct (vm_props_ni_js _ _ _ _ _ _ _ _ _ _ H) as [Hjs Ht0] end.
  forward_call (gv, 6, head_ptr U).
  { cancel. } Intros r.
  assert_PROP (~ In r (map fst hs)) as Hrh
    by (sep_apply (lent_hdrs_fresh hs r (vint 6, head_ptr U)); entailer!).
  assert (HrL : ~ In r L) by auto.
  unfold obj_fields_. repeat flatten_sepcon_in_SEP.
  forward. forward. forward.
  sep_apply (vm_data_back gv frs js t stk gl st ini (head_ptr os) r).
  sep_apply (str_body gv ((r, 6) :: U) r bs c h); auto.
  sep_apply (node_fold gv ((r, 6) :: U) r 6 (head_ptr U)).
  sep_apply (vm_alloc_ni ni gv U L js t stk r 6 frs gl st ini os); auto.
  { lia. }
  Intros.
  sep_apply (vmw_ni_fold ni gv ((r, 6) :: U) L js t stk).
  set (U' := (r, 6) :: U).
  forward_call (v_value, 3, false, Float.zero, r).
  set (vo := (vint 3, (Val.of_bool false, (Vfloat Float.zero, r)))).
  assert (Hvo : value_in U' vo).
  { unfold vo, value_in. split; [exists 3; split; auto; lia|].
    simpl. repeat split; auto. intros _. exists 6. left; auto. }
  sep_apply (push_res_cell gv U' Ews v_value vo).
  forward_call (gv, U', L, js, t, stk, v_value, Ews, vo, @None Z, @None (val * Z), L, ni).
  all: try solve [push_side].
  Intros.
  sep_apply (push_res_cell' gv U' Ews v_value vo).
  sep_apply (data_at_data_at_ Ews tValue vo v_value).
  forward_call (v_value, 1, false, Float.zero, nullval).
  set (vn := (vint 1, (Val.of_bool false, (Vfloat Float.zero, nullval)))).
  clear dependent frs. clear dependent gl. clear dependent st. clear dependent ini. clear dependent os.
  rewrite vmw_ni_split, vm_state_ni_unfold. Intros frs gl st ini os.
  match goal with H : vm_props_ni _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Hvp end.
  sep_apply (vm_strings_focus gv U' frs js (t + 1) (upd_Znth t stk vo) gl st ini (head_ptr os) (head_ptr U')).
  Intros cnt cap es e.
  assert_PROP (NoDup (map fst os)) as Hnd by (sep_apply (open_chain_nodup gv U' os (head_ptr os)); entailer!).
  assert_PROP (Forall (fun e => In (fst e, 7) U') os) as Hos
    by (sep_apply (open_chain_in gv U' os (head_ptr os)); entailer!).
  pose proof (lent_ok_os_ni _ _ _ _ _ _ _ _ _ _ Hvp Hnd Hos) as Hlo.
  pose proof (vm_props_ni_Uok _ _ _ _ _ _ _ _ _ _ Hvp) as HU.
  assert (Hvn : value_in U' vn).
  { unfold vn, value_in. split; [exists 1; split; auto; lia|].
    simpl. repeat split; auto. intro X. inv X. }
  unfold strings_addr. forward_call (gv, field_address tVM (DOT _strings) (gv _vm), cnt, cap, es, e, r, U', L ++ map fst os, Ews, v_value, vn).
  { left; auto. }
  Intros vret. destruct vret as [[[[b cnt'] cap'] es'] e']. simpl fst in *. simpl snd in *.
  Intros.
  change (field_address tVM (DOT _strings) (gv _vm)) with (strings_addr gv).
  sep_apply (vm_strings_back gv frs js (t + 1) (upd_Znth t stk vo) gl ini (head_ptr os) (head_ptr U')
               (table_val cnt' cap' e')).
  match goal with H : table_in _ cnt' cap' es' |- _ => sep_apply (table_at_fold U' cnt' cap' es' e' H) end.
  unfold vm_data.
  sep_apply (vm_top_ramif (gv _vm) frs (vint (Zlength js)) (upd_Znth t stk vo) (stack_slot gv (t + 1))
               gl (table_val cnt' cap' e') ini (head_ptr os) (head_ptr U')).
  assert_PROP (isptr (stack_slot gv (t + 1))) as Hsp
    by (entailer!; apply stack_slot_isptr; auto).
  forward_call (gv, stack_slot gv (t + 1)).
  { cancel. }
  match goal with |- context [offset_val ?n (stack_slot gv (t + 1))] =>
    replace (offset_val n (stack_slot gv (t + 1))) with (stack_slot gv t)
      by (rewrite <- (stack_slot_pred gv t); reflexivity) end.
  sep_apply (vm_top_back (gv _vm) frs (vint (Zlength js)) (upd_Znth t stk vo)
               gl (table_val cnt' cap' e') ini (head_ptr os) (head_ptr U') (stack_slot gv t)).
  forward.
  Exists r (upd_Znth t stk vo).
  rewrite vmw_ni_split, vm_state_ni_unfold. Exists frs gl (table_val cnt' cap' e') ini os.
  sep_apply (data_at_data_at_ Ews tValue vn v_value).
  sep_apply (tsh_join tValue v_value).
  unfold vm_data.
  entailer!.
  apply vm_props_ni_dec; auto.
  unfold U'. cancel.
Qed.

Lemma U_nodup : forall U, U_ok U -> NoDup (map fst U).
Proof. intros U [H _]. exact H. Qed.

Lemma vm_state_fold0 : forall gv U js t stk frs gl st ini os,
  vm_props gv U [] js t stk frs ini os ->
  vm_data gv frs js t stk gl st ini (head_ptr os) (head_ptr U) * table_at U gl * table_at U st *
  open_chain gv U os (head_ptr os) * objlist_l gv U (map fst os) U |-- vm_state gv U [] js t stk.
Proof. intros. rewrite vm_state_unfold. Exists frs gl st ini os. simpl app. entailer!. Qed.

Lemma body_takeString : semax_body Vprog Gprog f_takeString takeString_spec.
Proof.
  start_function. subst L.
  assert (E : Zlength (bs ++ [Byte.zero]) = Zlength bs + 1) by list_solve.
  forward_call (Ews, c, bs ++ [Byte.zero], Zlength bs).
  { rewrite E. cancel. }
  Intros hv. rewrite E.
  assert_PROP (field_compatible (tarray tschar (Zlength bs + 1)) [] c) as Hfc by entailer!.
  assert (Hc : c <> nullval) by (intro; subst; destruct Hfc; contradiction).
  unfold vmw. rewrite vm_state_unfold. Intros frs gl st ini os.
  match goal with H : vm_props _ _ _ _ _ _ _ _ _ |- _ => rename H into Hvp end.
  simpl app.
  sep_apply (vm_strings_focus gv U frs js t stk gl st ini (head_ptr os) (head_ptr U)).
  Intros cnt cap es e.
  match goal with H : table_in U cnt cap es |- _ => rename H into Hti end.
  assert_PROP (NoDup (map fst os)) as Hnd by (sep_apply (open_chain_nodup gv U os (head_ptr os)); entailer!).
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos
    by (sep_apply (open_chain_in gv U os (head_ptr os)); entailer!).
  pose proof (lent_ok_os _ _ _ _ _ _ _ _ _ Hvp Hnd Hos) as Hlo. simpl app in Hlo.
  pose proof (vm_props_Uok _ _ _ _ _ _ _ _ _ Hvp) as HU.
  rewrite (chars_split bs c).
  unfold strings_addr.
  forward_call (gv, field_address tVM (DOT _strings) (gv _vm), Ews, cnt, cap, es, e, U, map fst os, c, Ews, bs, hv).
  { cancel. }
  Intros r.
  sep_apply (chars_join bs c).
  change (field_address tVM (DOT _strings) (gv _vm)) with (strings_addr gv).
  sep_apply (vm_strings_back gv frs js t stk gl ini (head_ptr os) (head_ptr U) (table_val cnt cap e)).
  sep_apply (table_at_fold U cnt cap es e Hti).
  match goal with H : null_or U 6 r |- _ => destruct H as [-> | Hin] end.
  - forward_if.
    { exfalso; discriminate. }
    sep_apply (vm_state_fold0 gv U js t stk frs gl (table_val cnt cap e) ini os Hvp).
    sep_apply (vmw_fold gv U [] js t stk).
    ni_pre.
    forward_call (gv, U, @nil val, js, t, stk, c, bs, hv, @nil (val * reptype tObj), false).
    { unfold lent_hdrs; simpl; cancel. }
    all: try (repeat split; first [solve [intros x []] | (intros Hn; discriminate Hn) | idtac]).
    Intros vret. destruct vret as [q stk']. simpl fst in *. simpl snd in *.
    ni_post.
    forward.
    Exists ((q, 6) :: U) q stk'. unfold lent_hdrs; simpl.
    entailer!. all: first [apply grows_cons | (left; reflexivity) | (split; [apply grows_cons | left; reflexivity])].
  - assert (Hnl : ~ In r (map fst os)) by (apply (string_not_lent U); auto).
    rewrite (objlist_l_lend gv U (map fst os) U r 6 Hin Hnl (U_nodup U HU)). unfold node.
    forward_if.
    + forward_call (existT (fun t => list (reptype t)) tschar (map Vbyte (bs ++ [Byte.zero])), c, Zlength bs + 1, 0, Zlength bs + 1, gv).
      { rewrite if_false by auto. cancel. }
      destruct (zeq 0 0); [|lia]. Intros vr.
      forward.
      Exists U r stk.
      sep_apply (node_fold gv U r 6 (next_of r U)).
      sep_apply (eq_der _ _ (objlist_l_lend gv U (map fst os) U r 6 Hin Hnl (U_nodup U HU))).
      sep_apply (vm_state_fold0 gv U js t stk frs gl (table_val cnt cap e) ini os Hvp).
      unfold vmw. entailer!. apply grows_refl.
    + assert_PROP False by entailer!. contradiction.
Qed.
