Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.

Lemma body_isObjType : semax_body Vprog Gprog f_isObjType isObjType_spec.
Proof.
  start_function.
  forward.
  forward_if (PROP () LOCAL (temp _t'1 (Val.of_bool (zeq t 3 && zeq k ty)))
    SEP (data_at sh tValue (vint t, (b, (f, o))) vp;
         if zeq t 3 then data_at sho tObj (vint k, nx) o else emp)).
  - subst t. simpl.
    forward. forward. forward.
    entailer!.
    simpl.
    destruct (zeq k ty); simpl.
    + subst. rewrite Int.eq_true. reflexivity.
    + rewrite Int.eq_false. reflexivity.
      intro Hc. apply repr_inj_signed in Hc; auto.
  - forward.
    entailer!.
  - forward.
    entailer!.
    destruct (zeq t 3), (zeq k ty); reflexivity.
Qed.
Lemma body_addConstant : semax_body Vprog Gprog f_addConstant addConstant_spec. Proof. Admitted.
Lemma body_freeObject : semax_body Vprog Gprog f_freeObject freeObject_spec. Proof. Admitted.
Lemma body_freeObjects : semax_body Vprog Gprog f_freeObjects freeObjects_spec. Proof. Admitted.
Lemma body_allocateObject : semax_body Vprog Gprog f_allocateObject allocateObject_spec. Proof. Admitted.
Lemma body_newBoundMethod : semax_body Vprog Gprog f_newBoundMethod newBoundMethod_spec. Proof. Admitted.
Lemma body_newClass : semax_body Vprog Gprog f_newClass newClass_spec. Proof. Admitted.
Lemma body_newClosure : semax_body Vprog Gprog f_newClosure newClosure_spec. Proof. Admitted.
Lemma body_newFunction : semax_body Vprog Gprog f_newFunction newFunction_spec. Proof. Admitted.
Lemma body_newInstance : semax_body Vprog Gprog f_newInstance newInstance_spec. Proof. Admitted.
Lemma body_newNative : semax_body Vprog Gprog f_newNative newNative_spec. Proof. Admitted.
Lemma body_allocateString : semax_body Vprog Gprog f_allocateString allocateString_spec. Proof. Admitted.
Lemma body_takeString : semax_body Vprog Gprog f_takeString takeString_spec. Proof. Admitted.
Lemma body_copyString : semax_body Vprog Gprog f_copyString copyString_spec. Proof. Admitted.
Lemma body_newUpvalue : semax_body Vprog Gprog f_newUpvalue newUpvalue_spec. Proof. Admitted.
Lemma body_printFunction : semax_body Vprog Gprog f_printFunction printFunction_spec. Proof. Admitted.
Lemma body_printObject : semax_body Vprog Gprog f_printObject printObject_spec. Proof. Admitted.
Lemma body_findEntry : semax_body Vprog Gprog f_findEntry findEntry_spec. Proof. Admitted.
Lemma body_tableGet : semax_body Vprog Gprog f_tableGet tableGet_spec. Proof. Admitted.
Lemma body_adjustCapacity : semax_body Vprog Gprog f_adjustCapacity adjustCapacity_spec. Proof. Admitted.
Lemma body_tableSet : semax_body Vprog Gprog f_tableSet tableSet_spec. Proof. Admitted.
Lemma body_tableDelete : semax_body Vprog Gprog f_tableDelete tableDelete_spec. Proof. Admitted.
Lemma body_tableAddAll : semax_body Vprog Gprog f_tableAddAll tableAddAll_spec. Proof. Admitted.
Lemma body_tableFindString : semax_body Vprog Gprog f_tableFindString tableFindString_spec. Proof. Admitted.
Lemma body_printValue : semax_body Vprog Gprog f_printValue printValue_spec. Proof. Admitted.
Lemma body_valuesEqual : semax_body Vprog Gprog f_valuesEqual valuesEqual_spec. Proof. Admitted.
