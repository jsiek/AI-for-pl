(* identifier (scanner.c), split from verif_scanner.v: identifierType's
   result is an identifier or keyword type (owner-approved, 2026-12-18). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.ariadne_tactics Clox.verif_scanner.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.

Ltac nz_tac := match goal with
  | HA : alphab ?c = true, HZ : ?c = Byte.zero |- False => exact (alpha_nz _ HA HZ)
  | HD : digitb ?c = true, HZ : ?c = Byte.zero |- False => exact (digit_nz _ HD HZ)
  | |- digitb ?c = true -> ?c <> Byte.zero => intros ?HD ?HZ; exact (digit_nz _ HD HZ)
  | |- _ -> _ <> Byte.zero => intros ?HD; apply digit_nz; exact HD
  end.

Lemma body_identifier : semax_body Vprog Gprog f_identifier identifier_spec.
Proof.
  start_function.
  assert_PROP (~ In Byte.zero s) as Hnz by (unfold cstring; entailer!).
  forward_loop (EX j1 : Z,
    PROP (scanner_ok s i j1 line; j <= j1) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t))
  break: (EX j1 : Z,
    PROP (scanner_ok s i j1 line; j <= j1) LOCAL (temp _token t; gvars gv)
    SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
         cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
         data_at_ Ews tToken t)).
  { Exists j. entailer!. }
  { Intros j1.
    forward_call (gv, sh, s, base, i, j1, line).
    forward_call (char_at s j1).
    forward_if (EX b : bool,
      PROP (b = true -> char_at s j1 <> Byte.zero)
      LOCAL (temp _t'3 (Val.of_bool b); temp _token t; gvars gv)
      SEP (scanner_at gv base i j1 line; cstring sh s base; kw_lits gv;
           cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
           data_at_ Ews tToken t)).
    - destruct (alphab (char_at s j1)) eqn:EA; [|dead_br].
      forward. Exists true. entailer!.
      all: try nz_tac.
    - forward_call (gv, sh, s, base, i, j1, line).
      forward_call (char_at s j1).
      forward.
      Exists (digitb (char_at s j1)). entailer!.
      split; [intros ?HD ?HZ; exact (digit_nz _ HD HZ) | destruct (digitb (char_at s j1)); reflexivity].
      all: try (destruct (digitb (char_at s j1)); reflexivity).
    - Intros b. destruct b.
      + forward_if; [ | dead_br].
        assert (j1 < Zlength s)
          by (unfold scanner_ok in *; apply char_lt; try lia; auto).
        forward_call (gv, sh, s, base, i, j1, line).
        { unfold scanner_ok in *. repeat split; auto; lia. }
        Exists (j1 + 1). unfold scanner_ok in *. entailer!.
      + forward_if; [dead_br | ].
        forward. Exists j1. entailer!. }
  Intros j1.
  forward_call (gv, sh, s, base, i, j1, line).
  all: try (unfold scanner_ok in *; repeat split; auto; lia).
  Intros r.
  forward_call (gv, sh, s, base, i, j1, line, t, r).
  all: try (split; auto; rep_lia).
  Exists j1 line (vint r, (offset_val i base, (vint (j1 - i), vint line))).
  unfold scanner_ok in *. entailer!.
  all: try (intros ? ?); simpl; split; [rep_lia | right; exists r; repeat split; auto; lia].
Qed.

