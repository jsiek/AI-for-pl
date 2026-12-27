Require Import VST.floyd.proofauto. Require Import VST.floyd.library. Require Import Clox.clox_full Clox.spec_clox.
#[export] Existing Instance NullExtension.Espec.
Require Import Clox.ariadne_tactics Clox.clox_preds Clox.clox_specs Clox.verif_libc Clox.verif_value Clox.verif_scanner Clox.verif_ident Clox.verif_object Clox.verif_alloc Clox.verif_free Clox.verif_table Clox.verif_table2 Clox.verif_table3 Clox.verif_table4 Clox.verif_table5 Clox.verif_compiler Clox.verif_compiler2 Clox.verif_vm2 Clox.verif_vm3 Clox.verif_vm Clox.verif_vm4 Clox.clox_world Clox.verif_more.

Definition strip_co (c : composite) :=
  (co_su c, co_members c, co_attr c, co_sizeof c, co_alignof c, co_rank c).
Lemma strip_inj : forall c1 c2, strip_co c1 = strip_co c2 -> c1 = c2.
Proof.
  intros [] []; unfold strip_co; simpl; intros H; inv H; f_equal; apply proof_irr.
Qed.
Lemma elements_strip : forall l1 l2 : list (positive * composite),
  map (fun p => (fst p, strip_co (snd p))) l1 = map (fun p => (fst p, strip_co (snd p))) l2 ->
  l1 = l2.
Proof.
  induction l1 as [|[i c] l1 IH]; destruct l2 as [|[j d] l2]; simpl; intros H;
    try discriminate; auto.
  assert (Hi : i = j) by congruence.
  assert (Hc : strip_co c = strip_co d) by congruence.
  assert (Ht : map (fun p => (fst p, strip_co (snd p))) l1 =
               map (fun p => (fst p, strip_co (snd p))) l2) by congruence.
  subst j. rewrite (strip_inj c d Hc). rewrite (IH l2 Ht). reflexivity.
Qed.

#[local] Hint Resolve FILE_handle_ptr : saturate_local.
Ltac ext_gen := first [ext_side | solve [ext_ret_tac; simpl force_val;
  repeat match goal with |- context [eq_dec ?a ?b] => destruct (eq_dec a b) end;
  unfold PROPx, LOCALx, SEPx; simpl; try subst; normalize; try subst;
  repeat match goal with H : Genv.genv_symb _ = _ |- _ => clear H
                       | H : Genv.genv_defs _ = _ |- _ => clear H end;
  entailer!]].

Lemma lookupID_lemma : forall (P : Genv.t Clight.fundef type) T id b,
  Genv.genv_symb P = T -> Maps.PTree.get id T = Some b -> Genv.find_symbol P id = Some b.
Proof. intros. unfold Genv.find_symbol. rewrite H. exact H0. Qed.
Lemma lookupB_lemma : forall (P : Genv.t Clight.fundef type) T b fd,
  Genv.genv_defs P = T -> Maps.PTree.get b T = Some (Gfun fd) -> Genv.find_funct_ptr P b = Some fd.
Proof. intros. unfold Genv.find_funct_ptr, Genv.find_def. rewrite H, H0. reflexivity. Qed.
Ltac LookupID' :=
  lazymatch goal with GS : Genv.genv_symb _ = @abbreviate _ _ |- _ =>
    eapply lookupID_lemma; [exact GS | reflexivity] end.
Ltac LookupB' :=
  lazymatch goal with GD : Genv.genv_defs _ = @abbreviate _ _ |- _ =>
    eapply lookupB_lemma; [exact GD | reflexivity] end.

Ltac vac := repeat (eapply semax_func_cons_ext_vacuous; [reflexivity | reflexivity | LookupID' | LookupB' |]).

Ltac sfc L :=
  vac;
  eapply semax_func_cons;
    [ reflexivity
    | repeat apply Forall_cons; try apply Forall_nil; try computable; reflexivity
    | unfold var_sizes_ok; repeat constructor; try (simpl; rep_lia)
    | reflexivity | LookupID' | LookupB'
    | eapply (@semax_body_subsumption' _ _ _ _ _ _ _ _ L);
        [ first [ apply cspecs_sub_refl
                | split3; red; apply @sub_option_get;
                  repeat (apply Forall_cons; [reflexivity | ]); apply Forall_nil ]
        | repeat (apply Forall_cons; [ reflexivity | ]); apply Forall_nil
        | apply tycontext_sub_i99; assumption ]
    | ];
  vac;
  try apply semax_func_nil.

Lemma semax_func_split : forall n V G ge fs Gs,
  (n <= length fs)%nat -> (n <= length Gs)%nat ->
  semax_func V G ge (firstn n fs) (firstn n Gs) ->
  semax_func V G ge (skipn n fs) (skipn n Gs) ->
  semax_func V G ge fs Gs.
Proof.
  intros. rewrite <- (firstn_skipn n fs), <- (firstn_skipn n Gs).
  apply semax_func_app; auto. rewrite !length_firstn. lia.
Qed.

Ltac sfc_split n := apply (semax_func_split n);
  [ apply Nat.leb_le; reflexivity | apply Nat.leb_le; reflexivity
  | lazy [firstn] | lazy [skipn] ].

Require Import Clox.grp_objects Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2 Clox.grp_compiler3 Clox.grp_compiler4 Clox.grp_compiler5 Clox.grp_compiler6 Clox.grp_compiler6b Clox.grp_newfn Clox.grp_compiler7 Clox.grp_compiler8 Clox.grp_compiler9 Clox.grp_vmhelp Clox.grp_capture Clox.grp_run Clox.grp_vmcall Clox.grp_for Clox.run_main.

Lemma prog_correct : semax_prog prog tt Vprog Gprog.
Proof.
  (match goal with
    | |- semax_prog ?prog ?z ?Vprog ?Gprog =>
     let pr := eval unfold prog in prog in
     let x := old_with_library' pr Gprog
     in change ( SeparationLogicAsLogicSoundness.MainTheorem.CSHL_MinimumLogic.CSHL_Defs.semax_prog
                    prog z Vprog x)
  end).
  (split3; [ | | split3; [ | | split]]).
  - (fast_Qed_reflexivity || fail "duplicate identifier in prog_defs").
  - (fast_Qed_reflexivity || fail "unaligned initializer").
  - apply elements_strip. (vm_compute; reflexivity).
  - (match goal with |- semax_func ?V ?G ?g ?D ?G' =>
     let Gprog := fresh "Gprog" in
     pose (Gprog := @abbreviate _ G);
     change (semax_func V Gprog g D G')
    end).
    prove_semax_prog_setup_globalenv.
    vac.
    semax_func_cons body_strtod; try ext_gen.
    semax_func_cons body_realloc; try ext_gen.
    semax_func_cons body_free; try ext_gen.
    semax_func_cons body_exit; try ext_gen.
    semax_func_cons body_fopen; try ext_gen.
    semax_func_cons body_fclose; try ext_gen.
    semax_func_cons body_fread; try ext_gen.
    semax_func_cons body_fwrite; try ext_gen.
    semax_func_cons body_fgets; try ext_gen.
    semax_func_cons body_fputs; try ext_gen.
    semax_func_cons body_fmt_number; try ext_gen.
    semax_func_cons body_clock_seconds; try ext_gen.
    try_prove_tycontext_subVG body_isObjType.
    sfc_split 15%nat.
    { abstract (sfc body_isObjType; sfc body_initChunk; sfc body_freeChunk; sfc body_writeChunk; sfc body_addConstant; sfc body_currentChunk; sfc body_errorAt; sfc body_error; sfc body_errorAtCurrent; sfc body_advance; sfc body_consume; sfc body_check; sfc body_match; sfc body_emitByte; sfc body_emitBytes; try apply semax_func_nil). }
    sfc_split 15%nat.
    { abstract (sfc body_emitLoop; sfc body_emitJump; sfc body_emitReturn; sfc body_makeConstant; sfc body_emitConstant; sfc body_patchJump; sfc body_initCompiler; sfc body_endCompiler; sfc body_beginScope; sfc body_endScope; sfc body_identifierConstant; sfc body_identifiersEqual; sfc body_resolveLocal; sfc body_addUpvalue; sfc body_resolveUpvalue; try apply semax_func_nil). }
    sfc_split 15%nat.
    { abstract (sfc body_addLocal; sfc body_declareVariable; sfc body_parseVariable; sfc body_markInitialized; sfc body_defineVariable; sfc body_argumentList; sfc body_and_; sfc body_binary; sfc body_call_; sfc body_dot; sfc body_literal; sfc body_grouping; sfc body_number; sfc body_or_; sfc body_string; try apply semax_func_nil). }
    sfc_split 15%nat.
    { abstract (sfc body_namedVariable; sfc body_variable; sfc body_syntheticToken; sfc body_super_; sfc body_this_; sfc body_unary; sfc body_parsePrecedence; sfc body_getRule; sfc body_expression; sfc body_block; sfc body_function; sfc body_method; sfc body_classDeclaration; sfc body_funDeclaration; sfc body_varDeclaration; try apply semax_func_nil). }
    sfc_split 15%nat.
    { abstract (sfc body_expressionStatement; sfc body_forStatement; sfc body_ifStatement; sfc body_printStatement; sfc body_returnStatement; sfc body_whileStatement; sfc body_synchronize; sfc body_declaration; sfc body_statement; sfc body_compile; sfc body_reallocate; sfc body_growCapacity; sfc body_freeObject; sfc body_freeObjects; sfc body_allocateObject; try apply semax_func_nil). }
    sfc_split 15%nat.
    { abstract (sfc body_newBoundMethod; sfc body_newClass; sfc body_newClosure; sfc body_newFunction; sfc body_newInstance; sfc body_newNative; sfc body_allocateString; sfc body_hashString; sfc body_takeString; sfc body_copyString; sfc body_newUpvalue; sfc body_printFunction; sfc body_printObject; sfc body_copyToken; sfc body_initScanner; try apply semax_func_nil). }
    sfc_split 15%nat.
    { abstract (sfc body_isAlpha; sfc body_isDigit; sfc body_isAtEnd; sfc body_scanAdvance; sfc body_scanPeek; sfc body_peekNext; sfc body_scanMatch; sfc body_makeToken; sfc body_errorToken; sfc body_skipWhitespace; sfc body_checkKeyword; sfc body_identifierType; sfc body_identifier; sfc body_scanNumber; sfc body_scanString; try apply semax_func_nil). }
    sfc_split 15%nat.
    { abstract (sfc body_scanToken; sfc body_initTable; sfc body_freeTable; sfc body_findEntry; sfc body_tableGet; sfc body_adjustCapacity; sfc body_tableSet; sfc body_tableDelete; sfc body_tableAddAll; sfc body_tableFindString; sfc body_setValue; sfc body_copyValue; sfc body_initValueArray; sfc body_writeValueArray; sfc body_freeValueArray; try apply semax_func_nil). }
    sfc_split 15%nat.
    { abstract (sfc body_printInt; sfc body_printValue; sfc body_valuesEqual; sfc body_clockNative; sfc body_resetStack; sfc body_errorTrace; sfc body_runtimeError; sfc body_nameError; sfc body_arityError; sfc body_defineNative; sfc body_initVM; sfc body_freeVM; sfc body_push; sfc body_pop; sfc body_peek; try apply semax_func_nil). }
    sfc_split 15%nat.
    { abstract (sfc body_call; sfc body_callValue; sfc body_invokeFromClass; sfc body_invoke; sfc body_bindMethod; sfc body_captureUpvalue; sfc body_closeUpvalues; sfc body_defineMethod; sfc body_isFalsey; sfc body_concatenate; sfc body_readByte; sfc body_readShort; sfc body_readConstant; sfc body_readString; sfc body_readUpvalue; try apply semax_func_nil). }
    abstract (sfc body_jump; sfc body_run; sfc body_interpret; sfc body_repl; sfc body_fileError; sfc body_readFile; sfc body_runFile; sfc body_clox_main; sfc body_memcpy; sfc body_memcmp; sfc body_strlen; sfc body_main; try apply semax_func_nil).
  - (fast_Qed_reflexivity || fail "match_globvars failed").
  - (match goal with
     |- match initial_world.find_id (prog_main ?prog) ?Gprog with _ => _ end =>
     unfold prog at 1; (rewrite extract_prog_main || rewrite extract_prog_main');
     ((hnf; eexists;
      try match goal with |- snd ?A = _ => let j := fresh in set (j:=A); hnf in j; subst j; unfold snd at 1 end;
      try (unfold NDmk_funspec'; rewrite_old_main_pre); reflexivity) ||
        fail "Funspec of _main is not in the proper form")
    end).
Qed.
