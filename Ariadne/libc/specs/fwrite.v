(* Trusted spec of `fwrite` (owner-approved 2026-11-30; ../TRUSTED_SPECS.md),
   with its body axiom, as VST's own body_malloc. *)
Definition fwrite_spec :=
 DECLARE _fwrite
 WITH sh : share, buf : val, size : Z, nmemb : Z, v : list val, f : val,
      own : bool, gv : globals
 PRE [ tptr tvoid, size_t, size_t, FILEp ]
   PROP (readable_share sh; 0 < size; 0 <= nmemb;
         size * nmemb <= Ptrofs.max_unsigned; Zlength v = (size * nmemb)%Z)
   PARAMS (buf; Vptrofs (Ptrofs.repr size); Vptrofs (Ptrofs.repr nmemb); f)
   GLOBALS (gv)
   SEP (data_at sh (tarray tuchar (size * nmemb)) v buf;
        if own then FILE_handle f else !! std_stream gv f && emp)
 POST [ size_t ] EX k : Z,
   PROP (0 <= k <= nmemb)
   RETURN (Vptrofs (Ptrofs.repr k))
   SEP (data_at sh (tarray tuchar (size * nmemb)) v buf;
        if own then FILE_handle f else emp).

Axiom body_fwrite : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "fwrite"
    (mksignature (AST.Xptr :: AST.Xlong :: AST.Xlong :: AST.Xptr :: nil) AST.Xlong
       cc_default)) (snd fwrite_spec).
