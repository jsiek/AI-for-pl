(* Trusted spec of `clock_seconds` (clox's trusted.c, fix 12; owner-
   approved 2026-12-07; ../TRUSTED_SPECS.md): (double)clock() /
   CLOCKS_PER_SEC, with its body axiom, as VST's own body_malloc.  Any
   double may come back (functional correctness is out of scope). *)
Definition clock_seconds_spec :=
 DECLARE _clock_seconds
 WITH u : unit
 PRE [ ]
   PROP () PARAMS () SEP ()
 POST [ tdouble ] EX r : float,
   PROP () RETURN (Vfloat r) SEP ().

Axiom body_clock_seconds : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "clock_seconds"
    (mksignature nil AST.Xfloat cc_default)) (snd clock_seconds_spec).
