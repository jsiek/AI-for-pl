(* Trusted spec of `fputc` (owner-approved 2026-11-30; ../TRUSTED_SPECS.md),
   with its body axiom, as VST's own body_malloc. *)
Definition fputc_spec :=
 DECLARE _fputc
 WITH c : Z, f : val, own : bool, gv : globals
 PRE [ tint, FILEp ]
   PROP (Int.min_signed <= c <= Int.max_signed)
   PARAMS (Vint (Int.repr c); f) GLOBALS (gv)
   SEP (if own then FILE_handle f else !! std_stream gv f && emp)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (if own then FILE_handle f else emp).

Axiom body_fputc : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "fputc"
    (mksignature (AST.Xint :: AST.Xptr :: nil) AST.Xint cc_default)) (snd fputc_spec).
