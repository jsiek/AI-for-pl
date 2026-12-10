Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.

Lemma body_resetStack : semax_body Vprog Gprog f_resetStack resetStack_spec.
Proof.
  start_function.
  forward. forward. forward.
  entailer!.
  rewrite field_address_offset.
  2: { destruct H as [? [? [? [? ?]]]]. repeat split; auto. simpl. repeat (first [left; reflexivity | right]). }
  apply derives_refl.
Qed.
Lemma body_errorTrace : semax_body Vprog Gprog f_errorTrace errorTrace_spec. Proof. Admitted.
Lemma body_runtimeError : semax_body Vprog Gprog f_runtimeError runtimeError_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_defineNative : semax_body Vprog Gprog f_defineNative defineNative_spec. Proof. Admitted.
Lemma body_push : semax_body Vprog Gprog f_push push_spec. Proof. Admitted.
Lemma body_peek : semax_body Vprog Gprog f_peek peek_spec.
Proof.
  start_function.
  forward.
  forward.
  - destruct st; try contradiction. entailer!.
  - destruct st; try contradiction. apply prop_right.
    unfold sem_sub_pi; simpl. f_equal.
    rewrite !ptrofs_of_ints_unfold.
    rewrite !Int.signed_repr by rep_lia.
    rewrite <- (Ptrofs.repr_unsigned i).
    rewrite !ptrofs_mul_repr, !ptrofs_sub_repr, ptrofs_add_repr.
    f_equal. lia.
Qed.
(* body_call: verif_vm4.v *)
Lemma body_callValue : semax_body Vprog Gprog f_callValue callValue_spec. Proof. Admitted.
Lemma body_invokeFromClass : semax_body Vprog Gprog f_invokeFromClass invokeFromClass_spec. Proof. Admitted.
Lemma body_invoke : semax_body Vprog Gprog f_invoke invoke_spec. Proof. Admitted.
Lemma body_bindMethod : semax_body Vprog Gprog f_bindMethod bindMethod_spec. Proof. Admitted.
Lemma body_captureUpvalue : semax_body Vprog Gprog f_captureUpvalue captureUpvalue_spec. Proof. Admitted.
Lemma body_closeUpvalues : semax_body Vprog Gprog f_closeUpvalues closeUpvalues_spec. Proof. Admitted.
Lemma body_defineMethod : semax_body Vprog Gprog f_defineMethod defineMethod_spec. Proof. Admitted.
Lemma body_concatenate : semax_body Vprog Gprog f_concatenate concatenate_spec. Proof. Admitted.
Lemma sub_pp_offset : forall b0 i pos, 0 <= pos <= Int.max_signed ->
  force_val (sem_sub_pp tuchar (Vptr b0 (Ptrofs.add i (Ptrofs.repr pos))) (Vptr b0 i))
  = Vlong (Int64.repr pos).
Proof.
  intros. unfold sem_sub_pp. simpl.
  destruct (eq_block b0 b0); [ | contradiction]. simpl.
  unfold Vptrofs. simpl. f_equal.
  rewrite Ptrofs.sub_add_l, Ptrofs.sub_idem, Ptrofs.add_zero_l.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.divs_one by (compute; congruence).
  unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma body_readByte : semax_body Vprog Gprog f_readByte readByte_spec.
Proof.
  start_function.
  unfold frame_code in *.
  match goal with H : code_ok _ _ _ |- _ => destruct H as [Hp [Hc Hb]] end.
  Intros.
  forward. forward.
  forward.
  match goal with |- context [temp _chunk ?x] =>
    assert_PROP (x = field_address tFunction (DOT _chunk) fn) as Hch
  end.
  { entailer!.
    match goal with H : field_compatible tFunction [StructField _count; StructField _chunk] fn |- _ =>
      assert (field_compatible tFunction (DOT _chunk) fn)
        by (destruct H as [A [B [C [D E]]]]; repeat split; auto; simpl in E |- *; tauto)
    end.
    rewrite field_address_offset by auto. reflexivity. }
  rewrite Hch.
  forward.
  forward.
  forward_if.
  - forward.
    replace (pos <? Zlength bs) with false by (symmetry; apply Z.ltb_ge; lia).
    entailer!.
  - assert (Hcap : cap <> 0) by lia.
    unfold code_at. rewrite if_false by auto.
    forward.
    forward.
    assert (HZ : Znth pos (code_cells bs cap) = vint (Znth pos bs)).
    { unfold code_cells. rewrite app_Znth1 by (rewrite Zlength_map; lia).
      rewrite Znth_map by lia. reflexivity. }
    forward.
    { entailer!. unfold code_cells. rewrite app_Znth1 by (rewrite Zlength_map; lia).
      rewrite Znth_map by lia.
      pose proof (proj1 (Forall_Znth bs _) Hb pos ltac:(lia)).
      simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    match goal with |- context [@Znth ?A ?d pos (code_cells bs cap)] =>
      replace (@Znth A d pos (code_cells bs cap)) with (vint (Znth pos bs)) by (rewrite <- HZ; reflexivity)
    end.
    forward.
    forward.
    forward.
    replace (pos <? Zlength bs) with true by (symmetry; apply Z.ltb_lt; lia).
    forward.
    unfold frame_code, code_at. rewrite if_false by auto.
    pose proof (proj1 (Forall_Znth bs _) Hb pos ltac:(lia)).
    entailer!.
    all: replace (pos <? Zlength bs) with true by (symmetry; apply Z.ltb_lt; lia).
    all: auto.
Qed.
Ltac bad_branch := match goal with
  | H : typed_true _ _ |- _ => inv H
  | H : typed_false _ _ |- _ => inv H
  | H : Int.one = Int.zero |- _ => inv H
  | H : Int.zero = Int.one |- _ => inv H
  | H : Int.zero <> Int.zero |- _ => contradiction
  | H : Int.one <> Int.one |- _ => contradiction
  | H : ?x <> ?y |- _ => solve [exfalso; apply H; reflexivity]
  | H : ?x = ?y |- _ => solve [inv H] end.

Lemma body_readShort : semax_body Vprog Gprog f_readShort readShort_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_readConstant : semax_body Vprog Gprog f_readConstant readConstant_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
(* body_readString and body_readUpvalue: verif_vm4.v *)
Ltac cmp_tac := simpl; unfold Int64.lt; rewrite !Int64.signed_repr by rep_lia;
  match goal with |- context [zlt ?a ?b] => destruct (zlt a b) end;
  match goal with |- context [?x <=? ?y] =>
    destruct (x <=? y) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E] end;
  first [reflexivity | lia].

Lemma body_jump : semax_body Vprog Gprog f_jump jump_spec.
Proof.
  start_function.
  forward. forward.
  forward.
  match goal with |- context [temp _chunk ?x] =>
    assert_PROP (x = field_address tFunction (DOT _chunk) fn) as Hch
  end.
  { entailer!.
    match goal with H : field_compatible tFunction [StructField _count; StructField _chunk] fn |- _ =>
      assert (field_compatible tFunction (DOT _chunk) fn)
        by (destruct H as [A [B [C [D E]]]]; repeat split; auto; simpl in E |- *; tauto)
    end.
    rewrite field_address_offset by auto. reflexivity. }
  rewrite Hch.
  forward.
  set (ok := if fw then off <=? len - pos else off <=? pos).
  forward_if (PROP () LOCAL (temp _t'1 (Val.of_bool (negb ok)); temp _frame f;
      temp _offset (vint off); temp _forward (Val.of_bool fw); temp _at (vint pos);
      temp _chunk (field_address tFunction (DOT _chunk) fn))
    SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (vint pos) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn)).
  - forward. forward. entailer!.
    destruct fw; [|discriminate]. subst ok.
    destruct (zlt (len - pos) off), (Z.leb_spec off (len - pos)); try lia; reflexivity.
  - forward. entailer!.
    destruct fw; [discriminate|]. subst ok.
    destruct (zlt pos off), (Z.leb_spec off pos); try lia; reflexivity.
  - subst ok.
    forward_if (PROP (if fw then off <= len - pos else off <= pos) LOCAL (temp _frame f;
        temp _offset (vint off); temp _forward (Val.of_bool fw))
      SEP (field_at Ews tFrame (DOT _closure) cl f;
          field_at Ews tFrame (DOT _ip) (vint pos) f;
          field_at Ews tClosure (DOT _function) fn cl;
          field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn)).
    + forward.
      destruct fw; [destruct (Z.leb_spec off (len - pos)) | destruct (Z.leb_spec off pos)];
        simpl in *; try discriminate; entailer!.
    + forward. entailer!.
      destruct fw; [destruct (Z.leb_spec off (len - pos)) | destruct (Z.leb_spec off pos)];
        simpl in *; try discriminate; auto.
    + Intros.
      forward_if (PROP () LOCAL ()
        SEP (field_at Ews tFrame (DOT _closure) cl f;
            field_at Ews tFrame (DOT _ip) (vint (if fw then pos + off else pos - off)) f;
            field_at Ews tClosure (DOT _function) fn cl;
            field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn)).
      * forward. forward. entailer!.
        destruct fw; try discriminate; simpl; rewrite ?add_repr, ?sub_repr; cancel.
      * forward. forward. entailer!.
        destruct fw; try discriminate; simpl; rewrite ?add_repr, ?sub_repr; cancel.
      * forward.
        destruct fw; [rewrite (proj2 (Z.leb_le off (len - pos))) by lia
                     | rewrite (proj2 (Z.leb_le off pos)) by lia]; entailer!.
Qed.
Lemma body_run : semax_body Vprog Gprog f_run run_spec. Proof. Admitted.
Lemma body_interpret : semax_body Vprog Gprog f_interpret interpret_spec. Proof. Admitted.
Lemma body_fileError : semax_body Vprog Gprog f_fileError fileError_spec.
(* redesign: redo against the new invariant (DESIGN_WORLD.md) *)
Admitted.
Lemma body_readFile : semax_body Vprog Gprog f_readFile readFile_spec. Proof. Admitted.
Lemma body_runFile : semax_body Vprog Gprog f_runFile runFile_spec. Proof. Admitted.
Lemma body_clox_main : semax_body Vprog Gprog f_clox_main clox_main_spec. Proof. Admitted.
