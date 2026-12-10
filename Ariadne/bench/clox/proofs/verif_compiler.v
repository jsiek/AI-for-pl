Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

Lemma body_currentChunk : semax_body Vprog Gprog f_currentChunk currentChunk_spec. Proof. Admitted.
Lemma body_errorAt : semax_body Vprog Gprog f_errorAt errorAt_spec. Proof. Admitted.
Lemma body_error : semax_body Vprog Gprog f_error error_spec.
Proof.
  start_function.
  forward_call (gv, field_address tParser [StructField _previous] (gv _parser), m).
  entailer!.
Qed.

Lemma body_errorAtCurrent : semax_body Vprog Gprog f_errorAtCurrent errorAtCurrent_spec.
Proof.
  start_function.
  forward_call (gv, offset_val 0 (gv _parser), m).
  entailer!.
Qed.

Lemma body_advance : semax_body Vprog Gprog f_advance advance_spec. Proof. Admitted.
Lemma body_consume : semax_body Vprog Gprog f_consume consume_spec.
Proof.
  start_function.
  open_world.
  forward.
  close_world.
  forward_if.
  - forward_call gv. forward.
  - forward_call (gv, m). entailer!.
Qed.

Lemma body_check : semax_body Vprog Gprog f_check check_spec.
Proof.
  start_function.
  open_world.
  forward.
  close_world.
  forward.
  match goal with |- _ |-- EX a : val, !! (?v = a) && _ => Exists v end.
  entailer!.
Qed.
Lemma body_match : semax_body Vprog Gprog f_match match_spec.
Proof.
  start_function.
  forward_call (gv, ty).
  Intros r.
  forward_if.
  - forward. Exists (Vint Int.zero). entailer!.
  - forward_call gv. forward. Exists (Vint Int.one). entailer!.
Qed.

Lemma body_emitByte : semax_body Vprog Gprog f_emitByte emitByte_spec. Proof. Admitted.
Lemma body_emitBytes : semax_body Vprog Gprog f_emitBytes emitBytes_spec.
Proof.
  start_function.
  forward_call (gv, b1).
  forward_call (gv, b2).
  entailer!.
Qed.

Lemma body_emitLoop : semax_body Vprog Gprog f_emitLoop emitLoop_spec. Proof. Admitted.
Lemma body_emitJump : semax_body Vprog Gprog f_emitJump emitJump_spec. Proof. Admitted.
Lemma body_emitReturn : semax_body Vprog Gprog f_emitReturn emitReturn_spec. Proof. Admitted.
Lemma body_makeConstant : semax_body Vprog Gprog f_makeConstant makeConstant_spec.
Proof.
  start_function.
  forward_call gv. Intros r1.
  forward_call (gv, r1, vp). Intros r2.
  forward.
  int_val r2 tint.
  forward_if.
  - forward_call (gv, gv ___stringlit_9). forward.
    Exists (Vint (Int.repr 0)). entailer!.
  - forward.
    match goal with |- _ |-- EX a : val, !! (?v = a) && _ => Exists v end.
    entailer!.
Qed.
Lemma body_emitConstant : semax_body Vprog Gprog f_emitConstant emitConstant_spec.
Proof.
  start_function.
  forward_call (gv, vp).
  Intros r.
  forward_call (gv, vint 0, r).
  entailer!.
Qed.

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
Proof.
  start_function.
  forward_call (gv, vint 26).
  Intros r.
  forward_call (gv, vint 4).
  forward_call (gv, vint 3).
  forward_call (gv, r).
  entailer!.
Qed.

Lemma body_call_ : semax_body Vprog Gprog f_call_ call__spec.
Proof.
  start_function.
  forward_call gv.
  Intros r.
  forward_call (gv, vint 28, r).
  entailer!.
Qed.

Lemma body_literal : semax_body Vprog Gprog f_literal literal_spec.
Proof.
  start_function.
  open_world.
  forward.
  close_world.
  forward_if.
  - forward_call (gv, vint 3). forward. entailer!.
  - forward_call (gv, vint 1). forward. entailer!.
  - forward_call (gv, vint 2). forward. entailer!.
  - forward.
Qed.

Lemma body_grouping : semax_body Vprog Gprog f_grouping grouping_spec.
Proof.
  start_function.
  forward_call gv.
  forward_call (gv, vint 1, gv ___stringlit_20).
  entailer!.
Qed.
Lemma body_number : semax_body Vprog Gprog f_number number_spec. Proof. Admitted.
Lemma body_or_ : semax_body Vprog Gprog f_or_ or__spec.
Proof.
  start_function.
  forward_call (gv, vint 26).
  Intros r1.
  forward_call (gv, vint 25).
  Intros r2.
  forward_call (gv, r1).
  forward_call (gv, vint 4).
  forward_call (gv, vint 2).
  forward_call (gv, r2).
  entailer!.
Qed.

Lemma body_variable : semax_body Vprog Gprog f_variable variable_spec.
Proof.
  start_function.
  open_world.
  assert_PROP (field_compatible tParser [] (gv _parser)) by entailer!.
  close_world.
  forward_call (gv, field_address tParser [StructField _previous] (gv _parser), ca).
  all: try entailer!.
  match goal with H : is_int IBool Unsigned _ |- _ => revert H end.
  match goal with Hf : field_compatible _ _ (gv _parser) |- _ =>
    pose proof Hf as Hp; destruct Hp as [Hp _] end.
  intro H1.
  unfold field_address; rewrite if_true by auto with field_compatible.
  destruct (gv _parser); try contradiction.
  simpl in H1; destruct H1 as [-> | ->]; reflexivity.
Qed.
Lemma body_super_ : semax_body Vprog Gprog f_super_ super__spec. Proof. Admitted.
Lemma body_this_ : semax_body Vprog Gprog f_this_ this__spec. Proof. Admitted.
Lemma body_unary : semax_body Vprog Gprog f_unary unary_spec.
Proof.
  start_function.
  open_world.
  forward.
  close_world.
  forward_call (gv, vint 8).
  forward_if.
  - forward_call (gv, vint 22). forward. entailer!.
  - forward_call (gv, vint 23). forward. entailer!.
  - forward.
Qed.
Lemma body_parsePrecedence : semax_body Vprog Gprog f_parsePrecedence parsePrecedence_spec. Proof. Admitted.
Lemma body_getRule : semax_body Vprog Gprog f_getRule getRule_spec.
Proof.
  start_function.
  forward.
  entailer!.
  rewrite arr_field_address by (auto; lia). reflexivity.
Qed.
Lemma body_expression : semax_body Vprog Gprog f_expression expression_spec.
Proof.
  start_function.
  forward_call (gv, vint 1).
  entailer!.
Qed.

Lemma body_block : semax_body Vprog Gprog f_block block_spec.
Proof.
  start_function.
  forward_loop (PROP () LOCAL (gvars gv) SEP (world gv))
    break: (PROP () LOCAL (gvars gv) SEP (world gv)).
  - entailer!.
  - forward_call (gv, vint 3). Intros r1.
    forward_if (EX b : bool, PROP () LOCAL (gvars gv; temp _t'2 (Val.of_bool b)) SEP (world gv)).
    + forward_call (gv, vint 39). Intros r2.
      forward.
      assert_PROP (tc_val tbool r2) as Hr2 by entailer!.
      destruct r2; try contradiction; simpl in Hr2; destruct Hr2 as [-> | ->];
        [Exists true | Exists false]; entailer!.
    + forward. Exists false. entailer!.
    + Intros b. forward_if.
      * forward_call gv. entailer!.
      * forward. entailer!.
  - forward_call (gv, vint 3, gv ___stringlit_29). entailer!.
Qed.
Lemma body_function : semax_body Vprog Gprog f_function function_spec. Proof. Admitted.
Lemma body_method : semax_body Vprog Gprog f_method method_spec. Proof. Admitted.
Lemma body_classDeclaration : semax_body Vprog Gprog f_classDeclaration classDeclaration_spec. Proof. Admitted.
Lemma body_funDeclaration : semax_body Vprog Gprog f_funDeclaration funDeclaration_spec.
Proof.
  start_function.
  forward_call (gv, gv ___stringlit_42).
  Intros r.
  forward_call gv.
  forward_call (gv, vint 0).
  forward_call (gv, r).
  entailer!.
Qed.

Lemma body_varDeclaration : semax_body Vprog Gprog f_varDeclaration varDeclaration_spec.
Proof.
  start_function.
  forward_call (gv, gv ___stringlit_43). Intros r1.
  forward_call (gv, vint 13). Intros r2.
  forward_if (PROP () LOCAL (temp _global r1; gvars gv) SEP (world gv)).
  - forward_call gv. entailer!.
  - forward_call (gv, vint 1). entailer!.
  - forward_call (gv, vint 8, gv ___stringlit_44).
    forward_call (gv, r1).
    entailer!.
Qed.

Lemma body_expressionStatement : semax_body Vprog Gprog f_expressionStatement expressionStatement_spec.
Proof.
  start_function.
  forward_call gv.
  forward_call (gv, vint 8, gv ___stringlit_45).
  forward_call (gv, vint 4).
  entailer!.
Qed.
Lemma body_forStatement : semax_body Vprog Gprog f_forStatement forStatement_spec. Proof. Admitted.
Lemma body_ifStatement : semax_body Vprog Gprog f_ifStatement ifStatement_spec.
Proof.
  start_function.
  forward_call (gv, vint 0, gv ___stringlit_49).
  forward_call gv.
  forward_call (gv, vint 1, gv ___stringlit_50).
  forward_call (gv, vint 26). Intros r1.
  forward_call (gv, vint 4).
  forward_call gv.
  forward_call (gv, vint 25). Intros r2.
  forward_call (gv, r1).
  forward_call (gv, vint 4).
  forward_call (gv, vint 24). Intros r3.
  forward_if (PROP () LOCAL (temp _elseJump r2; gvars gv) SEP (world gv)).
  - forward_call gv. entailer!.
  - forward. entailer!.
  - forward_call (gv, r2). entailer!.
Qed.

Lemma body_printStatement : semax_body Vprog Gprog f_printStatement printStatement_spec.
Proof.
  start_function.
  forward_call gv.
  forward_call (gv, vint 8, gv ___stringlit_51).
  forward_call (gv, vint 24).
  entailer!.
Qed.
Lemma body_returnStatement : semax_body Vprog Gprog f_returnStatement returnStatement_spec. Proof. Admitted.
Lemma body_whileStatement : semax_body Vprog Gprog f_whileStatement whileStatement_spec. Proof. Admitted.
Lemma body_synchronize : semax_body Vprog Gprog f_synchronize synchronize_spec. Proof. Admitted.
Lemma body_declaration : semax_body Vprog Gprog f_declaration declaration_spec.
Proof.
  start_function.
  forward_call (gv, vint 23). Intros r1.
  forward_if (PROP () LOCAL (gvars gv) SEP (world gv)).
  - forward_call gv. entailer!.
  - forward_call (gv, vint 27). Intros r2.
    forward_if.
    + forward_call gv. entailer!.
    + forward_call (gv, vint 36). Intros r3.
      forward_if.
      * forward_call gv. entailer!.
      * forward_call gv. entailer!.
  - open_world. forward. close_world.
    forward_if.
    + forward_call gv. entailer!.
    + forward. entailer!.
Qed.
Lemma body_statement : semax_body Vprog Gprog f_statement statement_spec. Proof. Admitted.
