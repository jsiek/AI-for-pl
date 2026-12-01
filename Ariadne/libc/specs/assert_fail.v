(* Trusted spec of `__assert_fail` (musl's assert.h; owner-approved
   2026-11-30; ../TRUSTED_SPECS.md), with its body axiom, as VST's own
   body_malloc.  Reads its three strings and never returns, as exit. *)
Definition assert_fail_spec :=
 DECLARE ___assert_fail
 WITH sh1 : share, sh2 : share, sh3 : share, e : val, file : val, func : val,
      s1 : list byte, s2 : list byte, s3 : list byte, line : Z
 PRE [ tptr tschar, tptr tschar, tint, tptr tschar ]
   PROP (readable_share sh1; readable_share sh2; readable_share sh3;
         Int.min_signed <= line <= Int.max_signed)
   PARAMS (e; file; Vint (Int.repr line); func)
   SEP (cstring sh1 s1 e; cstring sh2 s2 file; cstring sh3 s3 func)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (FF).

Axiom body_assert_fail : forall {Espec : OracleKind},
  body_lemma_of_funspec (EF_external "__assert_fail"
    (mksignature (AST.Xptr :: AST.Xptr :: AST.Xint :: AST.Xptr :: nil) AST.Xvoid
       cc_default)) (snd assert_fail_spec).
