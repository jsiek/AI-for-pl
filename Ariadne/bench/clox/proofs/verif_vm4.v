(* readString and readUpvalue (vm.c), against their local specs. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

Lemma body_readString : semax_body Vprog Gprog f_readString readString_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Local Ltac bad :=
  first [ congruence
        | exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end
        | match goal with H : _ = Int.zero |- _ =>
            apply (f_equal Int.unsigned) in H; vm_compute in H; discriminate H end ].

Local Ltac fw := forward; try solve [entailer! | entailer!; simpl; rep_lia].

Lemma body_readUpvalue : semax_body Vprog Gprog f_readUpvalue readUpvalue_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_call : semax_body Vprog Gprog f_call call_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
