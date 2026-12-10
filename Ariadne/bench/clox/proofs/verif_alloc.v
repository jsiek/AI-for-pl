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
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_newNative : semax_body Vprog Gprog f_newNative newNative_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_newClass : semax_body Vprog Gprog f_newClass newClass_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_newInstance : semax_body Vprog Gprog f_newInstance newInstance_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_newUpvalue : semax_body Vprog Gprog f_newUpvalue newUpvalue_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma fa_receiver : forall q,
  field_at_ Ews tBound (DOT _receiver) q |-- data_at_ Ews tValue (field_address tBound (DOT _receiver) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma receiver_back0 : forall v o,
  data_at Ews tValue v (field_address tBound (DOT _receiver) o) |-- field_at Ews tBound (DOT _receiver) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma body_newBoundMethod : semax_body Vprog Gprog f_newBoundMethod newBoundMethod_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_newClosure : semax_body Vprog Gprog f_newClosure newClosure_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
