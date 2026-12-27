(* newFunction: the new function is returned lent out of the object list,
   its fields stated (initCompiler puts it in the compiler chain). *)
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

(* vm_alloc with the new object lent out; its header stays with the caller *)
Lemma vm_alloc_lent : forall gv U L js t stk q k frs gl st ini os,
  0 <= k <= 7 -> k <> 6 -> isptr q -> ~ In q L ->
  vm_props gv U L js t stk frs ini os ->
  vm_data gv frs js t stk gl st ini (head_ptr os) q *
  table_at U gl * table_at U st * open_chain gv U os (head_ptr os) *
  objlist_l gv U (L ++ map fst os) U * data_at Ews tObj (vint k, head_ptr U) q
  |-- !! (~ In q (map fst U)) &&
      (vm_state gv ((q, k) :: U) (q :: L) js t stk * data_at Ews tObj (vint k, head_ptr U) q).
Proof.
  intros gv U L js t stk q k frs gl st ini os Hk Hk6 Hq HqL Hp.
  apply (prop_from _ _ (~ In q (map fst os))).
  { sep_apply (open_chain_fresh gv U os (head_ptr os) q (vint k, head_ptr U)).
    Intros. apply prop_right. auto. }
  intros Hqo.
  apply (prop_from _ _ (forall x k', In (x, k') U -> ~ In x (L ++ map fst os) -> x <> q)).
  { sep_apply (objlist_fresh gv U (L ++ map fst os) U q (vint k, head_ptr U)).
    Intros. apply prop_right. auto. }
  intros Hqu.
  assert (Hfresh : ~ In q (map fst U)).
  { intros X. apply list_in_map_inv in X. destruct X as [[x k'] [E X]]. simpl in E. subst x.
    destruct (in_dec Val.eq q (L ++ map fst os)) as [I|I].
    - apply in_app_or in I. destruct I; contradiction.
    - exact (Hqu q k' X I eq_refl). }
  unfold vm_props in Hp.
  destruct Hp as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & [Hnd Hfa] & [HnL HfL] & H12).
  assert (Hg : grows U ((q, k) :: U)) by apply grows_cons.
  assert (Hi : incl U ((q, k) :: U)) by (apply grows_incl; auto).
  assert (Hnd' : NoDup (map fst ((q, k) :: U))) by (simpl; constructor; auto).
  apply andp_right; [apply prop_right; auto|].
  rewrite vm_state_unfold. Exists frs gl st ini os.
  change ((q :: L) ++ map fst os) with (q :: (L ++ map fst os)).
  rewrite (objlist_l_cons gv ((q, k) :: U) (q :: L ++ map fst os) q k U).
  rewrite if_true by (left; reflexivity).
  rewrite (objlist_l_notin gv ((q, k) :: U) (L ++ map fst os) U q Hfresh).
  sep_apply (objlist_l_mono gv U ((q, k) :: U) (L ++ map fst os) U Hi).
  sep_apply (open_chain_mono gv U ((q, k) :: U) os (head_ptr os) Hg Hnd').
  sep_apply (table_at_mono U ((q, k) :: U) gl Hi).
  sep_apply (table_at_mono U ((q, k) :: U) st Hi).
  change (head_ptr ((q, k) :: U)) with q.
  rewrite emp_sepcon.
  rewrite ?sepcon_andp_prop'. apply andp_right; [apply prop_right | cancel].
  unfold vm_props, U_ok, lent_ok.
  refine (conj H1 (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj _ (conj H8 (conj _
           (conj (conj Hnd' _) (conj (conj _ _) _))))))))))).
  - intros a Ha. eapply frame_in_mono; eauto.
  - eapply Forall_impl; [|exact H7]. intros. eapply value_in_mono; eauto.
  - apply Hi; auto.
  - constructor; try assumption. simpl. split; auto.
  - constructor; auto.
  - constructor; [exists k; split; [auto | left; reflexivity]|].
    eapply Forall_impl; [|exact HfL]. intros x [k' [Hk' Hx]]. exists k'. split; [auto | right; auto].
  - constructor; auto.
Qed.

Lemma body_newFunction : semax_body Vprog Gprog f_newFunction newFunction_spec.
Proof.
  start_function. vm_open.
  forward_call (gv, 3, head_ptr U).
  { cancel. } Intros r.
  assert_PROP (~ In r (map fst hs)) as Hrh
    by (sep_apply (lent_hdrs_fresh hs r (vint 3, head_ptr U)); entailer!).
  assert (HrL : ~ In r L) by auto.
  unfold obj_fields_. repeat flatten_sepcon_in_SEP.
  forward. forward. forward.
  assert_PROP (field_compatible tFunction (DOT _chunk) r) by entailer!. sep_apply (fa_chunk' r).
  forward_call (field_address tFunction (DOT _chunk) r).
  sep_apply (chunk_back'' (chunk_val [] [] 0 nullval nullval [] 0 nullval) r).
  forward.
  sep_apply (vm_data_back gv frs js t stk gl st ini (head_ptr os) r).
  assert_PROP (isptr r) as Hr by entailer!.
  sep_apply (vm_alloc_lent gv U L js t stk r 3 frs gl st ini os); auto; try lia.
  Intros.
  Exists r. unfold vmw, fun_node, fun_body, chunk_heap, varray_heap.
  rewrite next_of_cons, if_true by reflexivity.
  rewrite !if_true by auto.
  entailer!.
  split; [left; auto | rewrite !Zlength_nil; rep_lia].
Qed.
