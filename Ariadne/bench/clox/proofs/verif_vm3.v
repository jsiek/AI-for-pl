Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

Lemma vm_rep_fold_fields : forall gv fr fc stk st gl strs is ou ob objs,
  isptr st ->
  field_at Ews tVM (DOT _frames) fr (gv _vm) *
  field_at Ews tVM (DOT _frameCount) fc (gv _vm) *
  spacer Ews 1540 1544 (gv _vm) *
  field_at Ews tVM (DOT _stack) stk (gv _vm) *
  field_at Ews tVM (DOT _stackTop) st (gv _vm) *
  field_at Ews tVM (DOT _globals) gl (gv _vm) *
  field_at Ews tVM (DOT _strings) strs (gv _vm) *
  field_at Ews tVM (DOT _initString) is (gv _vm) *
  field_at Ews tVM (DOT _openUpvalues) ou (gv _vm) *
  field_at Ews tVM (DOT _objects) ob (gv _vm) *
  table_heap_of gl * table_heap_of strs * objlist objs ob |-- vm_rep gv.
Proof.
  intros.
  eapply derives_trans; [| apply (vm_rep_fold gv (fr, (fc, (stk, (st, (gl, (strs, (is, (ou, ob)))))))) objs H)].
  cbn [vm_globals vm_strings vm_objects fst snd].
  unfold_data_at (data_at _ tVM _ _). cancel.
Qed.

Lemma vm_rep_fold_init : forall gv fr fc stk st is ou,
  isptr st ->
  field_at Ews tVM (DOT _frames) fr (gv _vm) *
  field_at Ews tVM (DOT _frameCount) fc (gv _vm) *
  spacer Ews 1540 1544 (gv _vm) *
  field_at Ews tVM (DOT _stack) stk (gv _vm) *
  field_at Ews tVM (DOT _stackTop) st (gv _vm) *
  field_at Ews tVM (DOT _globals) (table_val 0 0 nullval) (gv _vm) *
  field_at Ews tVM (DOT _strings) (table_val 0 0 nullval) (gv _vm) *
  field_at Ews tVM (DOT _initString) is (gv _vm) *
  field_at Ews tVM (DOT _openUpvalues) ou (gv _vm) *
  field_at Ews tVM (DOT _objects) nullval (gv _vm) |-- vm_rep gv.
Proof.
  intros.
  eapply derives_trans; [| apply (vm_rep_fold_fields gv fr fc stk st (table_val 0 0 nullval) (table_val 0 0 nullval) is ou nullval nil H)].
  unfold table_heap_of, table_val, objlist. simpl.
  Exists (@nil (reptype tEntry)) (@nil (reptype tEntry)).
  unfold table_heap. rewrite Int.signed_repr by rep_lia. simpl.
  entailer!.
Qed.

Lemma fa_globals_data_at_ : forall p v,
  field_at Ews tVM (DOT _globals) v p |-- data_at_ Ews tTable (field_address tVM (DOT _globals) p).
Proof. intros. rewrite field_at_data_at. apply data_at_data_at_. Qed.
Lemma fa_strings_data_at_ : forall p v,
  field_at Ews tVM (DOT _strings) v p |-- data_at_ Ews tTable (field_address tVM (DOT _strings) p).
Proof. intros. rewrite field_at_data_at. apply data_at_data_at_. Qed.
Lemma data_at_fa_globals : forall p (v : reptype tTable),
  data_at Ews tTable v (field_address tVM (DOT _globals) p) |-- field_at Ews tVM (DOT _globals) v p.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma data_at_fa_strings : forall p (v : reptype tTable),
  data_at Ews tTable v (field_address tVM (DOT _strings) p) |-- field_at Ews tVM (DOT _strings) v p.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma fa_stack_isptr : forall sh v p,
  field_at sh tVM (DOT _stack) v p |-- !! isptr (field_address tVM (DOT _stack) p).
Proof.
  intros. rewrite field_at_compatible'. Intros. apply prop_right.
  unfold field_address. rewrite if_true by auto.
  destruct H as [Hp _]. destruct p; try contradiction; simpl; auto.
Qed.

Lemma body_initVM : semax_body Vprog Gprog f_initVM initVM_spec.
Proof.
  start_function.
  unfold_data_at (data_at_ _ tVM _).
  forward_call gv.
  forward.
  sep_apply (fa_globals_data_at_ (gv _vm)).
  forward_call (field_address tVM (DOT _globals) (gv _vm)).
  sep_apply (fa_strings_data_at_ (gv _vm)).
  forward_call (field_address tVM (DOT _strings) (gv _vm)).
  sep_apply (data_at_fa_globals (gv _vm)).
  sep_apply (data_at_fa_strings (gv _vm)).
  forward.
  assert_PROP (isptr (field_address tVM (DOT _stack) (gv _vm))) as Hst.
  { go_lowerx.
    match goal with |- context [field_at Ews tVM (DOT _stack) ?stk _] =>
      sep_apply (fa_stack_isptr Ews stk (gv _vm)) end.
    normalize. }
  change (Vlong (Int64.repr (Int.signed (Int.repr 0)))) with nullval.
  match goal with |- context [field_at Ews tVM (DOT _frames) ?fr _] =>
  match goal with |- context [field_at Ews tVM (DOT _frameCount) ?fc _] =>
  match goal with |- context [field_at Ews tVM (DOT _stack) ?stk _] =>
  match goal with |- context [field_at Ews tVM (DOT _initString) ?is _] =>
  match goal with |- context [field_at Ews tVM (DOT _openUpvalues) ?ou _] =>
    sep_apply (vm_rep_fold_init gv fr fc stk _ is ou Hst)
  end end end end end.
  sep_apply (world_of_novm gv).
  forward_call (gv, gv ___stringlit_36, vint 4).
  Intros q.
  open_world.
  rewrite vm_rep_unfold. Intros v objs.
  destruct v as [fr [fc [stk [st [gl [strs [is [ou ob]]]]]]]].
  match goal with H : isptr (vm_stackTop _) |- _ => unfold vm_stackTop in H; simpl in H; rename H into Hst2 end.
  change (vm_globals (fr, (fc, (stk, (st, (gl, (strs, (is, (ou, ob))))))))) with gl.
  change (vm_strings (fr, (fc, (stk, (st, (gl, (strs, (is, (ou, ob))))))))) with strs.
  change (vm_objects (fr, (fc, (stk, (st, (gl, (strs, (is, (ou, ob))))))))) with ob.
  unfold_data_at (data_at _ tVM _ _).
  forward.
  match goal with |- context [field_at Ews tVM (DOT _initString) ?is2 _] =>
    sep_apply (vm_rep_fold_fields gv fr fc stk st gl strs is2 ou ob objs Hst2) end.
  close_world.
  forward_call (gv, gv ___stringlit_88, gv _clockNative).
  entailer!.
Qed.
