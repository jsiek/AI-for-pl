Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

Lemma body_binary : semax_body Vprog Gprog f_binary binary_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Ltac fix_prev :=
  match goal with Hf : field_compatible tParser [] (?gv _parser) |- _ =>
    let Hp := fresh in pose proof Hf as Hp; destruct Hp as [Hp _];
    unfold field_address; rewrite if_true by auto with field_compatible;
    destruct (gv _parser); try contradiction; reflexivity end.

Lemma tc_uchar_zext : forall x, tc_val tuchar (Vint (Int.zero_ext 8 x)).
Proof.
  intros. simpl. pose proof (Int.zero_ext_range 8 x ltac:(computable)) as H.
  change (two_p 8) with 256 in H. rep_lia.
Qed.

Lemma body_argumentList : semax_body Vprog Gprog f_argumentList argumentList_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_dot : semax_body Vprog Gprog f_dot dot_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_namedVariable : semax_body Vprog Gprog f_namedVariable namedVariable_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_compile : semax_body Vprog Gprog f_compile compile_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.



Lemma body_pop : semax_body Vprog Gprog f_pop pop_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_arityError : semax_body Vprog Gprog f_arityError arityError_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_nameError : semax_body Vprog Gprog f_nameError nameError_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_string : semax_body Vprog Gprog f_string string_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_syntheticToken : semax_body Vprog Gprog f_syntheticToken syntheticToken_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_valuesEqual : semax_body Vprog Gprog f_valuesEqual valuesEqual_spec.
Proof.
  start_function.
  forward. forward.
  forward_if.
  - forward. Exists (Vint Int.zero). entailer!.
  - forward.
    assert (ta = tb) by (first [lia | apply repr_inj_signed; auto; rep_lia]).
    subst tb.
    assert (ta = 0 \/ ta = 1 \/ ta = 2 \/ ta = 3) as Hta by lia.
    destruct Hta as [-> | [-> | [-> | ->]]]; simpl.
    all: forward_if.
    all: try (forward; forward; forward;
              match goal with |- _ |-- EX a : val, !! (?v = a) && _ => Exists v end; entailer!).
    all: try (forward; match goal with |- _ |-- EX a : val, !! (?v = a) && _ => Exists v end; entailer!).
    forward. { entailer!. destruct ba; simpl; auto. }
    forward. { entailer!. destruct bb; simpl; auto. }
    forward.
    match goal with |- _ |-- EX a : val, !! (?v = a) && _ => Exists v end; entailer!.
Qed.

Lemma body_printFunction : semax_body Vprog Gprog f_printFunction printFunction_spec.
Proof.
  start_function.
  destruct (eq_dec nm nullval) as [Hn | Hn].
  - subst nm. forward. forward_if.
    + forward.
      forward_call (Ers, gv ___stringlit_56, bytes_of [60;115;99;114;105;112;116;62],
                    gv ___stdout_FILE, false, gv).
      { simpl. entailer!. unfold std_stream; auto. }
      forward. unfold bytes_of; simpl map. cancel.
    + contradiction.
  - Intros. forward. forward_if.
    + subst nm. contradiction.
    + forward.
      forward_call (Ers, gv ___stringlit_57, bytes_of [60;102;110;32],
                    gv ___stdout_FILE, false, gv).
      { simpl. entailer!. unfold std_stream; auto. }
      forward. forward. forward.
      forward_call (shn, cs, s, gv ___stdout_FILE, false, gv).
      { simpl. entailer!. unfold std_stream; auto. }
      forward.
      forward_call (Ers, gv ___stringlit_58, bytes_of [62], gv ___stdout_FILE, false, gv).
      { simpl. entailer!. unfold std_stream; auto. }
      entailer!.
Qed.







Lemma body_freeObjects : semax_body Vprog Gprog f_freeObjects freeObjects_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma cstringn_data_at_ : forall sh s n p,
  cstringn sh s n p |-- data_at_ sh (tarray tschar n) p.
Proof. intros. unfold cstringn. normalize. apply data_at_data_at_. Qed.

Lemma cstringn_valid : forall sh s n p, readable_share sh -> 0 < n ->
  cstringn sh s n p |-- valid_pointer p.
Proof.
  intros. unfold cstringn. normalize. apply data_at_valid_ptr; auto.
  simpl. rewrite Z.max_r by lia. lia.
Qed.

Lemma body_repl : semax_body Vprog Gprog f_repl repl_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
