Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.


Lemma alloc_blk : forall k r, 0 <= k <= 7 ->
  data_at Ews (tarray (obj_type k) 1) [default_val (obj_type k)] r |--
  data_at_ Ews tObj r * obj_fields_ k r.
Proof.
  intros k r Hk.
  assert (Hk' : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  destruct Hk' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; simpl obj_type.
  - assert_PROP (field_compatible tBound [] r)
      by (rewrite (@data_at_singleton_array_eq CompSpecs Ews tBound (default_val tBound)) by reflexivity; entailer!).
    change [default_val tBound] with [(default_val tObj, (default_val tValue, Vundef))].
    rewrite blk0 by auto. unfold obj_fields_. cancel.
  - assert_PROP (field_compatible tClass [] r)
      by (rewrite (@data_at_singleton_array_eq CompSpecs Ews tClass (default_val tClass)) by reflexivity; entailer!).
    change [default_val tClass] with [(default_val tObj, (Vundef, default_val tTable))].
    rewrite blk1 by auto. unfold obj_fields_. cancel.
  - assert_PROP (field_compatible tClosure [] r)
      by (rewrite (@data_at_singleton_array_eq CompSpecs Ews tClosure (default_val tClosure)) by reflexivity; entailer!).
    change [default_val tClosure] with [(default_val tObj, (Vundef, (Vundef, Vundef)))].
    rewrite blk2 by auto. unfold obj_fields_. cancel.
  - assert_PROP (field_compatible tFunction [] r)
      by (rewrite (@data_at_singleton_array_eq CompSpecs Ews tFunction (default_val tFunction)) by reflexivity; entailer!).
    change [default_val tFunction] with [(default_val tObj, (Vundef, (Vundef, (default_val tChunk, Vundef))))].
    rewrite blk3 by auto. unfold obj_fields_. cancel.
  - assert_PROP (field_compatible tInstance [] r)
      by (rewrite (@data_at_singleton_array_eq CompSpecs Ews tInstance (default_val tInstance)) by reflexivity; entailer!).
    change [default_val tInstance] with [(default_val tObj, (Vundef, default_val tTable))].
    rewrite blk4 by auto. unfold obj_fields_. cancel.
  - assert_PROP (field_compatible tNative [] r)
      by (rewrite (@data_at_singleton_array_eq CompSpecs Ews tNative (default_val tNative)) by reflexivity; entailer!).
    change [default_val tNative] with [(default_val tObj, Vundef)].
    rewrite blk5 by auto. unfold obj_fields_. cancel.
  - assert_PROP (field_compatible tString [] r)
      by (rewrite (@data_at_singleton_array_eq CompSpecs Ews tString (default_val tString)) by reflexivity; entailer!).
    change [default_val tString] with [(default_val tObj, (Vundef, (Vundef, Vundef)))].
    rewrite blk6 by auto. unfold obj_fields_. cancel.
  - assert_PROP (field_compatible tUpvalue [] r)
      by (rewrite (@data_at_singleton_array_eq CompSpecs Ews tUpvalue (default_val tUpvalue)) by reflexivity; entailer!).
    change [default_val tUpvalue] with [(default_val tObj, (Vundef, (default_val tValue, Vundef)))].
    rewrite blk7 by auto. unfold obj_fields_. cancel.
Qed.

Lemma body_allocateObject : semax_body Vprog Gprog f_allocateObject allocateObject_spec.
Proof.
  start_function.
  forward_call (existT (fun t => list (reptype t)) (obj_type k) [], nullval, 0, 1, 0, gv).
  { rewrite if_true by auto. cancel. }
  { assert (Hk' : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
    destruct Hk' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; simpl; rep_lia. }
  destruct (zeq 1 0); [lia|]. Intros r.
  simpl projT1. simpl projT2.
  change (sublist 0 (Z.min 0 1) [] ++ Zrepeat (default_val (obj_type k)) (1 - Z.min 0 1))
    with [default_val (obj_type k)].
  sep_apply (alloc_blk k r H). Intros.
  forward. forward. forward. forward. forward.
  Exists r. entailer!.
Qed.

Lemma objlist_ptr0 : forall l p, objlist l p |-- !! is_pointer_or_null p.
Proof.
  intros [|[q k] l] p; simpl.
  - entailer!.
  - Intros nxt. entailer!.
Qed.

Lemma fa_chunk : forall q,
  field_at_ Ews tFunction (DOT _chunk) q |-- data_at_ Ews tChunk (field_address tFunction (DOT _chunk) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma chunk_back0 : forall v o,
  data_at Ews tChunk v (field_address tFunction (DOT _chunk) o) |-- field_at Ews tFunction (DOT _chunk) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma fa_methods : forall q,
  field_at_ Ews tClass (DOT _methods) q |-- data_at_ Ews tTable (field_address tClass (DOT _methods) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma methods_back0 : forall v o,
  data_at Ews tTable v (field_address tClass (DOT _methods) o) |-- field_at Ews tClass (DOT _methods) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma fa_fields : forall q,
  field_at_ Ews tInstance (DOT _fields) q |-- data_at_ Ews tTable (field_address tInstance (DOT _fields) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma fields_back0 : forall v o,
  data_at Ews tTable v (field_address tInstance (DOT _fields) o) |-- field_at Ews tInstance (DOT _fields) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma fa_closed : forall q,
  field_at_ Ews tUpvalue (DOT _closed) q |-- data_at_ Ews tValue (field_address tUpvalue (DOT _closed) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma closed_back0 : forall v o,
  data_at Ews tValue v (field_address tUpvalue (DOT _closed) o) |-- field_at Ews tUpvalue (DOT _closed) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma body_newFunction: semax_body Vprog Gprog f_newFunction newFunction_spec.
Proof.
  start_function. unfold new_pre. Intros.
  assert_PROP (is_pointer_or_null ob) by (sep_apply (objlist_ptr0 objs ob); entailer!).
  forward_call (gv, 3, ob).
  Intros q. simpl obj_fields_. Intros.
  forward. forward. forward.
  assert_PROP (field_compatible tFunction (DOT _chunk) q) by entailer!.
  sep_apply (fa_chunk q).
  forward_call (field_address tFunction (DOT _chunk) q).
  sep_apply (chunk_back0 (chunk_val [] [] 0 nullval nullval [] 0 nullval) q).
  forward.
  Exists q. unfold new_post. simpl objlist. Exists ob.
  simpl obj_body.
  Exists 0 0 nullval (@nil Z) (@nil Z) 0 nullval nullval (@nil (reptype tValue)) 0 nullval.
  unfold chunk_heap, varray_heap. rewrite !zeq_true.
  entailer!.
  unfold Zlength; simpl; rep_lia.
Qed.

Lemma body_newNative : semax_body Vprog Gprog f_newNative newNative_spec.
Proof.
  start_function. unfold new_pre. Intros.
  assert_PROP (is_pointer_or_null ob) by (sep_apply (objlist_ptr0 objs ob); entailer!).
  forward_call (gv, 5, ob).
  Intros q. simpl obj_fields_. Intros.
  forward. forward.
  Exists q. unfold new_post. simpl objlist. Exists ob.
  simpl obj_body. Exists f.
  entailer!.
Qed.

Lemma body_newClass : semax_body Vprog Gprog f_newClass newClass_spec.
Proof.
  start_function. unfold new_pre. Intros.
  assert_PROP (is_pointer_or_null ob) by (sep_apply (objlist_ptr0 objs ob); entailer!).
  forward_call (gv, 1, ob).
  Intros q. simpl obj_fields_. Intros.
  forward.
  assert_PROP (field_compatible tClass (DOT _methods) q) by entailer!.
  sep_apply (fa_methods q).
  forward_call (field_address tClass (DOT _methods) q).
  sep_apply (methods_back0 (table_val 0 0 nullval) q).
  forward.
  Exists q. unfold new_post. simpl objlist. Exists ob.
  simpl obj_body. Exists n 0 0 (@nil (reptype tEntry)) nullval.
  unfold table_heap. rewrite !zeq_true.
  entailer!.
Qed.

Lemma body_newInstance : semax_body Vprog Gprog f_newInstance newInstance_spec.
Proof.
  start_function. unfold new_pre. Intros.
  assert_PROP (is_pointer_or_null ob) by (sep_apply (objlist_ptr0 objs ob); entailer!).
  forward_call (gv, 4, ob).
  Intros q. simpl obj_fields_. Intros.
  forward.
  assert_PROP (field_compatible tInstance (DOT _fields) q) by entailer!.
  sep_apply (fa_fields q).
  forward_call (field_address tInstance (DOT _fields) q).
  sep_apply (fields_back0 (table_val 0 0 nullval) q).
  forward.
  Exists q. unfold new_post. simpl objlist. Exists ob.
  simpl obj_body. Exists kl 0 0 (@nil (reptype tEntry)) nullval.
  unfold table_heap. rewrite !zeq_true.
  entailer!.
Qed.

Lemma body_newUpvalue : semax_body Vprog Gprog f_newUpvalue newUpvalue_spec.
Proof.
  start_function. unfold new_pre. Intros.
  assert_PROP (is_pointer_or_null ob) by (sep_apply (objlist_ptr0 objs ob); entailer!).
  forward_call (gv, 7, ob).
  Intros q. simpl obj_fields_. Intros.
  assert_PROP (field_compatible tUpvalue (DOT _closed) q) by entailer!.
  sep_apply (fa_closed q).
  forward_call (field_address tUpvalue (DOT _closed) q, 1, false, Float.of_int (Int.repr 0), nullval).
  sep_apply (closed_back0 (vint 1, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), nullval))) q).
  forward. forward. forward.
  Exists q. unfold new_post. simpl objlist. Exists ob.
  simpl obj_body. Exists s (vint 1, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), nullval))) nullval.
  entailer!.
Qed.

Lemma fa_receiver : forall q,
  field_at_ Ews tBound (DOT _receiver) q |-- data_at_ Ews tValue (field_address tBound (DOT _receiver) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma receiver_back0 : forall v o,
  data_at Ews tValue v (field_address tBound (DOT _receiver) o) |-- field_at Ews tBound (DOT _receiver) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma body_newBoundMethod : semax_body Vprog Gprog f_newBoundMethod newBoundMethod_spec.
Proof.
  start_function. unfold new_pre. Intros.
  assert_PROP (is_pointer_or_null ob) by (sep_apply (objlist_ptr0 objs ob); entailer!).
  forward_call (gv, 0, ob).
  Intros q. simpl obj_fields_. Intros.
  assert_PROP (field_compatible tBound (DOT _receiver) q) by entailer!.
  sep_apply (fa_receiver q).
  forward_call (sh, field_address tBound (DOT _receiver) q, r, v).
  sep_apply (receiver_back0 v q).
  forward. forward.
  Exists q. unfold new_post. simpl objlist. Exists ob.
  simpl obj_body. Exists v m.
  entailer!.
Qed.

Lemma body_newClosure : semax_body Vprog Gprog f_newClosure newClosure_spec.
Proof.
  start_function. unfold new_pre. Intros.
  assert_PROP (is_pointer_or_null ob) by (sep_apply (objlist_ptr0 objs ob); entailer!).
  forward.
  forward_call (existT (fun t => list (reptype t)) (tptr tUpvalue) [], nullval, 0, n, 0, gv).
  { rewrite if_true by auto. cancel. }
  { simpl. rep_lia. }
  Intros ups. simpl projT1. simpl projT2.
  replace (Z.min 0 n) with 0 by lia.
  change (sublist 0 0 (@nil val)) with (@nil val). rewrite app_nil_l.
  change (default_val (tptr tUpvalue)) with Vundef.
  forward. forward.
  forward_loop (EX i : Z, PROP (0 <= i <= n)
      LOCAL (temp _i (vint i); temp _upvalues ups; temp _function__1 f; gvars gv)
      SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) ob (gv _vm); objlist objs ob;
           field_at sh tFunction (DOT _upvalueCount) (vint n) f;
           if zeq n 0 then emp
           else (malloc_token Ews (tarray (tptr tUpvalue) n) ups *
                 data_at Ews (tarray (tptr tUpvalue) n) (Zrepeat nullval i ++ Zrepeat Vundef (n - i)) ups)))%assert
    continue: (EX i : Z, PROP (0 <= i < n)
      LOCAL (temp _i (vint i); temp _upvalues ups; temp _function__1 f; gvars gv)
      SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) ob (gv _vm); objlist objs ob;
           field_at sh tFunction (DOT _upvalueCount) (vint n) f;
           if zeq n 0 then emp
           else (malloc_token Ews (tarray (tptr tUpvalue) n) ups *
                 data_at Ews (tarray (tptr tUpvalue) n) (Zrepeat nullval (i + 1) ++ Zrepeat Vundef (n - (i + 1))) ups)))%assert
    break: (PROP ()
      LOCAL (temp _upvalues ups; temp _function__1 f; gvars gv)
      SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) ob (gv _vm); objlist objs ob;
           field_at sh tFunction (DOT _upvalueCount) (vint n) f;
           if zeq n 0 then emp
           else (malloc_token Ews (tarray (tptr tUpvalue) n) ups *
                 data_at Ews (tarray (tptr tUpvalue) n) (Zrepeat nullval n) ups)))%assert.
  - Exists 0. entailer!.
    change (Zrepeat nullval 0) with (@nil val). rewrite app_nil_l. apply derives_refl.
  - Intros i. forward.
    forward_if.
    + destruct (zeq n 0); [lia|]. Intros. forward.
      Exists i. destruct (zeq n 0); [lia|]. entailer!.
      apply derives_refl'. f_equal.
      change (Vlong (Int64.repr 0)) with nullval. list_solve.
    + forward. assert (i = n) by lia. subst i.
      replace (n - n) with 0 by lia.
      change (Zrepeat Vundef 0) with (@nil val). rewrite app_nil_r. entailer!.
  - Intros i. forward. Exists (i + 1). entailer!.
  - forward_call (gv, 2, ob).
    Intros q. simpl obj_fields_. Intros.
    forward. forward. forward. forward. forward.
    Exists q. unfold new_post. simpl objlist. Exists ob.
    simpl obj_body. Exists f n ups (Zrepeat nullval n).
    destruct (zeq n 0).
    + entailer!.
    + entailer!.
Qed.
