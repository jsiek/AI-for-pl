Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

Lemma body_currentChunk : semax_body Vprog Gprog f_currentChunk currentChunk_spec.
Proof.
  start_function. destruct c as [c h].
  unfold cstate. Intros j line ps t stk.
  unfold cur_ptr at 1. simpl map. simpl head_ptr.
  simpl compilers.
  Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
  unfold fun_node, fun_body. Intros.
  forward.
  forward.
  forward.
  entailer!.
  - rewrite field_address_offset by auto with field_compatible. reflexivity.
  - unfold cstate. Exists j line ps t stk. entailer!.
    simpl compilers. Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr.
    unfold fun_node, fun_body. entailer!.
Qed.
Lemma body_beginScope : semax_body Vprog Gprog f_beginScope beginScope_spec.
Proof.
  start_function.
  forward.
  forward.
  forward.
  forward.
  entailer!.
Qed.
Lemma body_identifiersEqual : semax_body Vprog Gprog f_identifiersEqual identifiersEqual_spec.
Proof.
  start_function.
  forward. forward.
  forward_if.
  { forward. entailer!.
    destruct (list_eq_dec Byte.eq_dec ba bb); [subst; contradiction | reflexivity]. }
  rename H1 into HL.
  forward. forward. forward.
  rewrite <- HL.
  forward_call (sca, scb, sa, sb, Zlength ba, ba, bb).
  Intros i.
  forward.
  entailer!.
  - destruct (Int.eq_dec i Int.zero).
    + subst i. destruct (list_eq_dec Byte.eq_dec ba bb); try contradiction. reflexivity.
    + change (Int.repr 0) with Int.zero. rewrite (Int.eq_false i Int.zero) by auto.
      destruct (list_eq_dec Byte.eq_dec ba bb); try contradiction. reflexivity.
  - rewrite HL. cancel.
Qed.
Lemma body_getRule : semax_body Vprog Gprog f_getRule getRule_spec.
Proof.
  start_function.
  forward.
  entailer!.
  rewrite arr_field_address by (auto; lia). reflexivity.
Qed.
Lemma body_forStatement : semax_body Vprog Gprog f_forStatement forStatement_spec. Proof. Admitted.
