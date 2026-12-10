Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.verif_table.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.


Definition str_fields (q : val) (s : list byte) (cp : val) (hh : int) : mpred :=
  field_at Ews tString (DOT _length) (vint (Zlength s)) q *
  field_at Ews tString (DOT _chars) cp q *
  field_at Ews tString (DOT _hash) (Vint hh) q *
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp.

Lemma str_close : forall q s cp hh L,
  field_at Ews tString (DOT _length) (vint (Zlength s)) q *
  field_at Ews tString (DOT _chars) cp q *
  field_at Ews tString (DOT _hash) (Vint hh) q *
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp *
  (str_fields q s cp hh -* L) |-- L.
Proof.
  intros. apply (derives_trans _ (str_fields q s cp hh * (str_fields q s cp hh -* L))).
  - apply derives_refl.
  - apply modus_ponens_wand.
Qed.



Lemma body_tableFindString : semax_body Vprog Gprog f_tableFindString tableFindString_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
