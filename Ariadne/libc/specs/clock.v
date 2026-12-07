(* Trusted spec of `clock` (owner-approved 2026-12-06; ../TRUSTED_SPECS.md),
   with its body axiom, as VST's own body_malloc.  clock_t is long in
   musl on x86_64; any value may come back (functional correctness is out
   of scope). *)
Definition clock_spec :=
 DECLARE _clock
 WITH u : unit
 PRE [ ]
   PROP () PARAMS () SEP ()
 POST [ tlong ] EX r : int64,
   PROP () RETURN (Vlong r) SEP ().

Axiom body_clock : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "clock"
    (mksignature nil AST.Xlong cc_default)) (snd clock_spec).
