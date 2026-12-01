(* Trusted spec of `errno_value` (huffman's trusted.c: return errno;
   owner-approved 2026-11-30; ../TRUSTED_SPECS.md), with its body axiom,
   as VST's own body_malloc. *)
Definition errno_value_spec :=
 DECLARE _errno_value
 WITH u : unit
 PRE [ ]
   PROP () PARAMS () SEP ()
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r) SEP ().

Axiom body_errno_value : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "errno_value"
    (mksignature nil AST.Xint cc_default)) (snd errno_value_spec).
