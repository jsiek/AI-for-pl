Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

Lemma body_currentChunk : semax_body Vprog Gprog f_currentChunk currentChunk_spec.
Proof.
  start_function.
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
Lemma body_errorAt : semax_body Vprog Gprog f_errorAt errorAt_spec. Proof. Admitted.
Lemma body_advance : semax_body Vprog Gprog f_advance advance_spec. Proof. Admitted.
Lemma body_initCompiler : semax_body Vprog Gprog f_initCompiler initCompiler_spec. Proof. Admitted.
Lemma body_endCompiler : semax_body Vprog Gprog f_endCompiler endCompiler_spec. Proof. Admitted.
Lemma body_beginScope : semax_body Vprog Gprog f_beginScope beginScope_spec.
Proof.
  start_function.
  forward.
  forward.
  forward.
  forward.
  entailer!.
Qed.
Lemma body_endScope : semax_body Vprog Gprog f_endScope endScope_spec. Proof. Admitted.
Lemma body_identifierConstant : semax_body Vprog Gprog f_identifierConstant identifierConstant_spec. Proof. Admitted.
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
Lemma body_resolveLocal : semax_body Vprog Gprog f_resolveLocal resolveLocal_spec. Proof. Admitted.
Lemma body_addUpvalue : semax_body Vprog Gprog f_addUpvalue addUpvalue_spec. Proof. Admitted.
Lemma body_resolveUpvalue : semax_body Vprog Gprog f_resolveUpvalue resolveUpvalue_spec. Proof. Admitted.
Lemma body_addLocal : semax_body Vprog Gprog f_addLocal addLocal_spec. Proof. Admitted.
Lemma body_declareVariable : semax_body Vprog Gprog f_declareVariable declareVariable_spec. Proof. Admitted.
Lemma body_markInitialized : semax_body Vprog Gprog f_markInitialized markInitialized_spec. Proof. Admitted.
Lemma body_parsePrecedence : semax_body Vprog Gprog f_parsePrecedence parsePrecedence_spec. Proof. Admitted.
Lemma body_getRule : semax_body Vprog Gprog f_getRule getRule_spec.
Proof.
  start_function.
  forward.
  entailer!.
  rewrite arr_field_address by (auto; lia). reflexivity.
Qed.
Lemma body_function : semax_body Vprog Gprog f_function function_spec. Proof. Admitted.
Lemma body_method : semax_body Vprog Gprog f_method method_spec. Proof. Admitted.
Lemma body_classDeclaration : semax_body Vprog Gprog f_classDeclaration classDeclaration_spec. Proof. Admitted.
Lemma body_forStatement : semax_body Vprog Gprog f_forStatement forStatement_spec. Proof. Admitted.
Lemma body_statement : semax_body Vprog Gprog f_statement statement_spec. Proof. Admitted.
