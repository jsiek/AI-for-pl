(* Trusted spec of `fgetc` (owner-approved 2026-11-30; ../TRUSTED_SPECS.md),
   with its body axiom, as VST's own body_malloc. *)
Definition fgetc_spec :=
 DECLARE _fgetc
 WITH f : val, own : bool, gv : globals
 PRE [ FILEp ]
   PROP () PARAMS (f) GLOBALS (gv)
   SEP (if own then FILE_handle f else !! std_stream gv f && emp)
 POST [ tint ] EX r : Z,
   PROP (r = -1 \/ 0 <= r <= 255)
   RETURN (Vint (Int.repr r))
   SEP (if own then FILE_handle f else emp).

Axiom body_fgetc : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "fgetc"
    (mksignature (AST.Xptr :: nil) AST.Xint cc_default)) (snd fgetc_spec).
