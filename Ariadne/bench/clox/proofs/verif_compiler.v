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
Lemma body_error : semax_body Vprog Gprog f_error error_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_errorAtCurrent : semax_body Vprog Gprog f_errorAtCurrent errorAtCurrent_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_advance : semax_body Vprog Gprog f_advance advance_spec. Proof. Admitted.
Lemma body_consume : semax_body Vprog Gprog f_consume consume_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_check : semax_body Vprog Gprog f_check check_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_match : semax_body Vprog Gprog f_match match_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_emitByte : semax_body Vprog Gprog f_emitByte emitByte_spec. Proof. Admitted.
Lemma body_emitBytes : semax_body Vprog Gprog f_emitBytes emitBytes_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_emitLoop : semax_body Vprog Gprog f_emitLoop emitLoop_spec. Proof. Admitted.
Lemma body_emitJump : semax_body Vprog Gprog f_emitJump emitJump_spec. Proof. Admitted.
Lemma body_emitReturn : semax_body Vprog Gprog f_emitReturn emitReturn_spec. Proof. Admitted.
Lemma body_makeConstant : semax_body Vprog Gprog f_makeConstant makeConstant_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_emitConstant : semax_body Vprog Gprog f_emitConstant emitConstant_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_patchJump : semax_body Vprog Gprog f_patchJump patchJump_spec. Proof. Admitted.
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
Lemma body_parseVariable : semax_body Vprog Gprog f_parseVariable parseVariable_spec. Proof. Admitted.
Lemma body_markInitialized : semax_body Vprog Gprog f_markInitialized markInitialized_spec. Proof. Admitted.
Lemma body_defineVariable : semax_body Vprog Gprog f_defineVariable defineVariable_spec. Proof. Admitted.
Lemma body_and_ : semax_body Vprog Gprog f_and_ and__spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_call_ : semax_body Vprog Gprog f_call_ call__spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_literal : semax_body Vprog Gprog f_literal literal_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_grouping : semax_body Vprog Gprog f_grouping grouping_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_number : semax_body Vprog Gprog f_number number_spec. Proof. Admitted.
Lemma body_or_ : semax_body Vprog Gprog f_or_ or__spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_variable : semax_body Vprog Gprog f_variable variable_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_super_ : semax_body Vprog Gprog f_super_ super__spec. Proof. Admitted.
Lemma body_this_ : semax_body Vprog Gprog f_this_ this__spec. Proof. Admitted.
Lemma body_unary : semax_body Vprog Gprog f_unary unary_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_parsePrecedence : semax_body Vprog Gprog f_parsePrecedence parsePrecedence_spec. Proof. Admitted.
Lemma body_getRule : semax_body Vprog Gprog f_getRule getRule_spec.
Proof.
  start_function.
  forward.
  entailer!.
  rewrite arr_field_address by (auto; lia). reflexivity.
Qed.
Lemma body_expression : semax_body Vprog Gprog f_expression expression_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_block : semax_body Vprog Gprog f_block block_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_function : semax_body Vprog Gprog f_function function_spec. Proof. Admitted.
Lemma body_method : semax_body Vprog Gprog f_method method_spec. Proof. Admitted.
Lemma body_classDeclaration : semax_body Vprog Gprog f_classDeclaration classDeclaration_spec. Proof. Admitted.
Lemma body_funDeclaration : semax_body Vprog Gprog f_funDeclaration funDeclaration_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_varDeclaration : semax_body Vprog Gprog f_varDeclaration varDeclaration_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_expressionStatement : semax_body Vprog Gprog f_expressionStatement expressionStatement_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_forStatement : semax_body Vprog Gprog f_forStatement forStatement_spec. Proof. Admitted.
Lemma body_ifStatement : semax_body Vprog Gprog f_ifStatement ifStatement_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.

Lemma body_printStatement : semax_body Vprog Gprog f_printStatement printStatement_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_returnStatement : semax_body Vprog Gprog f_returnStatement returnStatement_spec. Proof. Admitted.
Lemma body_whileStatement : semax_body Vprog Gprog f_whileStatement whileStatement_spec. Proof. Admitted.
Lemma body_synchronize : semax_body Vprog Gprog f_synchronize synchronize_spec. Proof. Admitted.
Lemma body_declaration : semax_body Vprog Gprog f_declaration declaration_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_statement : semax_body Vprog Gprog f_statement statement_spec. Proof. Admitted.
