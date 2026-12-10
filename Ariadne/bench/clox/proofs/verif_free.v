Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas Clox.obj_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

Lemma eq_der : forall P Q : mpred, P = Q -> Q |-- P.
Proof. intros. subst. apply derives_refl. Qed.

Lemma methods_back : forall v o,
  data_at Ews tTable v (field_address tClass (DOT _methods) o) |-- field_at Ews tClass (DOT _methods) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma fields_back : forall v o,
  data_at Ews tTable v (field_address tInstance (DOT _fields) o) |-- field_at Ews tInstance (DOT _fields) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma chunk_back : forall v o,
  data_at Ews tChunk v (field_address tFunction (DOT _chunk) o) |-- field_at Ews tFunction (DOT _chunk) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Ltac free_obj T v o gv Hfc :=
  forward_call (existT (fun t => list (reptype t)) T [v], o, 1, 0, sizeof T, gv);
  [ assert (o <> nullval) by (intro; subst; destruct Hfc; contradiction);
    rewrite if_false by auto; simpl; cancel | ];
  destruct (zeq 0 0); [|lia]; (let v := fresh "vret" in try Intros v); forward; entailer!.

Lemma body_freeObject : semax_body Vprog Gprog f_freeObject freeObject_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
