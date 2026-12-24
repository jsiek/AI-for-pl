(* Trusted spec of `fmt_number` (owner-approved 2026-12-06;
   ../TRUSTED_SPECS.md): fmt_double's spec, for clox's "%g"; with its body
   axiom, as VST's own body_malloc. *)
Definition fmt_number_spec :=
 DECLARE _fmt_number
 WITH buf : val, n : Z, v : float
 PRE [ tptr tschar, size_t, tdouble ]
   PROP (0 < n <= Ptrofs.max_unsigned)
   PARAMS (buf; Vptrofs (Ptrofs.repr n); Vfloat v)
   SEP (data_at_ Ews (tarray tschar n) buf)
 POST [ tvoid ] EX s : list byte,
   PROP () RETURN ()
   SEP (cstringn Ews s n buf).

Axiom body_fmt_number : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "fmt_number"
    (mksignature (AST.Xptr :: AST.Xlong :: AST.Xfloat :: nil) AST.Xvoid cc_default))
    (snd fmt_number_spec).
