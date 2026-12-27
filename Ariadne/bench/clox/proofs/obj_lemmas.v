(* An object as a one-element array of its struct type (what reallocate
   gives and takes), and as its header plus the fields of obj_body. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds.
Local Open Scope logic.

Lemma fc_base : forall t gfs p, field_compatible t gfs p -> field_compatible t [] p.
Proof. intros. destruct H as [? [? [? [? ?]]]]. repeat split; auto. Qed.

Ltac obj_eq := match goal with |- forall _, _ => intros | _ => idtac end; match goal with |- data_at _ (tarray ?T 1) [?v] ?o = _ =>
  intros;
  rewrite (@data_at_singleton_array_eq CompSpecs Ews T v) by reflexivity;
  unfold_data_at (data_at _ T _ _);
  rewrite (field_at_data_at _ _ (DOT _obj));
  match goal with |- context [field_address T (DOT _obj) ?o] =>
  replace (field_address T (DOT _obj) o) with o
    by (rewrite field_address_offset by auto with field_compatible; simpl;
        rewrite isptr_offset_val_zero; auto with field_compatible) end;
  apply pred_ext; cancel end.

Lemma blk0 : forall (h : reptype tObj) (r : reptype tValue) (m o : val),
  field_compatible tBound [] o ->
  data_at Ews (tarray tBound 1) [(h, (r, m))] o =
  data_at Ews tObj h o * field_at Ews tBound (DOT _receiver) r o * field_at Ews tBound (DOT _method) m o.
Proof. obj_eq. Qed.

Lemma blk1 : forall (h : reptype tObj) (n : val) (t : reptype tTable) (o : val),
  field_compatible tClass [] o ->
  data_at Ews (tarray tClass 1) [(h, (n, t))] o =
  data_at Ews tObj h o * field_at Ews tClass (DOT _name) n o * field_at Ews tClass (DOT _methods) t o.
Proof. obj_eq. Qed.

Lemma blk2 : forall (h : reptype tObj) (f n u o : val),
  field_compatible tClosure [] o ->
  data_at Ews (tarray tClosure 1) [(h, (f, (u, n)))] o =
  data_at Ews tObj h o * field_at Ews tClosure (DOT _function) f o *
  field_at Ews tClosure (DOT _upvalueCount) n o * field_at Ews tClosure (DOT _upvalues) u o *
  spacer Ews 36 40 o.
Proof. obj_eq. Qed.

Lemma blk3 : forall (h : reptype tObj) (a u n : val) (c : reptype tChunk) (o : val),
  field_compatible tFunction [] o ->
  data_at Ews (tarray tFunction 1) [(h, (a, (u, (c, n))))] o =
  data_at Ews tObj h o * field_at Ews tFunction (DOT _arity) a o *
  field_at Ews tFunction (DOT _upvalueCount) u o * field_at Ews tFunction (DOT _name) n o *
  field_at Ews tFunction (DOT _chunk) c o.
Proof. obj_eq. Qed.

Lemma blk4 : forall (h : reptype tObj) (k : val) (t : reptype tTable) (o : val),
  field_compatible tInstance [] o ->
  data_at Ews (tarray tInstance 1) [(h, (k, t))] o =
  data_at Ews tObj h o * field_at Ews tInstance (DOT _klass) k o * field_at Ews tInstance (DOT _fields) t o.
Proof. obj_eq. Qed.

Lemma blk5 : forall (h : reptype tObj) (f o : val),
  field_compatible tNative [] o ->
  data_at Ews (tarray tNative 1) [(h, f)] o =
  data_at Ews tObj h o * field_at Ews tNative (DOT _function) f o.
Proof. obj_eq. Qed.

Lemma blk6 : forall (h : reptype tObj) (l c hs o : val),
  field_compatible tString [] o ->
  data_at Ews (tarray tString 1) [(h, (l, (c, hs)))] o =
  data_at Ews tObj h o * field_at Ews tString (DOT _length) l o *
  field_at Ews tString (DOT _chars) c o * field_at Ews tString (DOT _hash) hs o *
  spacer Ews 20 24 o * spacer Ews 36 40 o.
Proof. obj_eq. Qed.

Lemma blk7 : forall (h : reptype tObj) (l : val) (c : reptype tValue) (n o : val),
  field_compatible tUpvalue [] o ->
  data_at Ews (tarray tUpvalue 1) [(h, (l, (c, n)))] o =
  data_at Ews tObj h o * field_at Ews tUpvalue (DOT _location) l o *
  field_at Ews tUpvalue (DOT _closed) c o * field_at Ews tUpvalue (DOT _next) n o.
Proof. obj_eq. Qed.
