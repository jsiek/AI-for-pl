(* Trusted spec of `fseek` (owner-approved 2026-11-30; ../TRUSTED_SPECS.md),
   with its body axiom, as VST's own body_malloc. *)
Definition fseek_spec :=
 DECLARE _fseek
 WITH off : Z, whence : Z, f : val, own : bool, gv : globals
 PRE [ FILEp, tlong, tint ]
   PROP (Int64.min_signed <= off <= Int64.max_signed;
         Int.min_signed <= whence <= Int.max_signed)
   PARAMS (f; Vlong (Int64.repr off); Vint (Int.repr whence)) GLOBALS (gv)
   SEP (if own then FILE_handle f else !! std_stream gv f && emp)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (if own then FILE_handle f else emp).

Axiom body_fseek : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "fseek"
    (mksignature (AST.Xptr :: AST.Xlong :: AST.Xint :: nil) AST.Xint cc_default))
    (snd fseek_spec).
