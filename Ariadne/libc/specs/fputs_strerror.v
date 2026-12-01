(* Trusted spec of `fputs_strerror` (huffman's trusted.c:
   fputs(strerror(e), f); owner-approved 2026-11-30; ../TRUSTED_SPECS.md),
   with its body axiom, as VST's own body_malloc. *)
Definition fputs_strerror_spec :=
 DECLARE _fputs_strerror
 WITH e : Z, f : val, own : bool, gv : globals
 PRE [ tint, FILEp ]
   PROP (Int.min_signed <= e <= Int.max_signed)
   PARAMS (Vint (Int.repr e); f) GLOBALS (gv)
   SEP (if own then FILE_handle f else !! std_stream gv f && emp)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (if own then FILE_handle f else emp).

Axiom body_fputs_strerror : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "fputs_strerror"
    (mksignature (AST.Xint :: AST.Xptr :: nil) AST.Xvoid cc_default))
    (snd fputs_strerror_spec).
