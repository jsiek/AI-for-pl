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
Proof.
  start_function.
  forward.
  forward_call (sh, m, s, gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream. auto. }
  forward_call gv.
  entailer!.
Qed.
Lemma body_nameError : semax_body Vprog Gprog f_nameError nameError_spec. Proof. Admitted.
Lemma body_arityError : semax_body Vprog Gprog f_arityError arityError_spec. Proof. Admitted.
Lemma body_defineNative : semax_body Vprog Gprog f_defineNative defineNative_spec. Proof. Admitted.
Lemma body_initVM : semax_body Vprog Gprog f_initVM initVM_spec. Proof. Admitted.
Lemma body_freeVM : semax_body Vprog Gprog f_freeVM freeVM_spec. Proof. Admitted.
Lemma body_push : semax_body Vprog Gprog f_push push_spec. Proof. Admitted.
Lemma body_pop : semax_body Vprog Gprog f_pop pop_spec. Proof. Admitted.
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
Lemma body_call : semax_body Vprog Gprog f_call call_spec. Proof. Admitted.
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
  forward. forward. forward.
  forward.
  assert_PROP (offset_val 8 (offset_val 24 fn) = field_address tFunction (DOT _chunk DOT _code) fn).
  { entailer!. rewrite field_address_offset by auto. simpl. reflexivity. }
  forward.
  assert_PROP (offset_val 0 (offset_val 24 fn) = field_address tFunction (DOT _chunk DOT _count) fn).
  { entailer!. rewrite field_address_offset by auto. simpl. reflexivity. }
  forward.
  destruct code; try contradiction.
  forward_if.
  { apply prop_right. simpl. destruct (peq b0 b0); [reflexivity | contradiction]. }
  { rewrite (sub_pp_offset b0 i pos) in H5 by rep_lia.
    simpl in H5. rewrite Int.signed_repr in H5 by rep_lia.
    unfold Int64.lt in H5. rewrite !Int64.signed_repr in H5 by rep_lia.
    destruct (zlt pos (Zlength bs)); [inv H5 | ].
    forward.
    replace (pos <? Zlength bs) with false by (symmetry; apply Z.ltb_ge; lia).
    entailer!. }
  rewrite (sub_pp_offset b0 i pos) in H5 by rep_lia.
  simpl in H5. rewrite Int.signed_repr in H5 by rep_lia.
  unfold Int64.lt in H5. rewrite !Int64.signed_repr in H5 by rep_lia.
  destruct (zlt pos (Zlength bs)); [ | inv H5].
  forward.
  assert_PROP (offset_val pos (Vptr b0 i) = field_address (tarray tuchar cap) (SUB pos) (Vptr b0 i)).
  { entailer!. rewrite arr_field_address by (auto; lia). simpl. rewrite Z.mul_1_l. reflexivity. }
  assert (HZ : Znth pos (code_cells bs cap) = Vint (Int.repr (Znth pos bs))).
  { unfold code_cells. rewrite app_Znth1 by (rewrite Zlength_map; lia).
    rewrite Znth_map by lia. reflexivity. }
  forward.
  { entailer!. unfold code_cells. rewrite app_Znth1 by (rewrite Zlength_map; lia).
    rewrite Znth_map by lia.
    pose proof (proj1 (Forall_Znth bs _) H2 pos ltac:(lia)).
    simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
  match goal with |- context [@Znth ?A ?d pos (code_cells bs cap)] =>
    replace (@Znth A d pos (code_cells bs cap)) with (vint (Znth pos bs))
  end.
  forward.
  forward.
  forward.
  forward.
  replace (pos <? Zlength bs) with true by (symmetry; apply Z.ltb_lt; lia).
  entailer!.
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
Proof.
  start_function.
  forward_call (f, v_high, cl, fn, code, pos, cap, bs, sh, Tsh).
  destruct (pos <? Zlength bs) eqn:E1.
  - apply Z.ltb_lt in E1.
    forward_if (PROP () LOCAL (temp _t'2 (Val.of_bool (negb (pos + 1 <? Zlength bs)));
        temp _frame f; temp _value b; lvar _high tuchar v_high; lvar _low tuchar v_low)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val (Z.min (pos + 2) (Zlength bs)) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        data_at_ shb tushort b;
        data_at Tsh tuchar (vint (Znth pos bs)) v_high;
        if pos + 1 <? Zlength bs then data_at Tsh tuchar (vint (Znth (pos + 1) bs)) v_low
        else data_at_ Tsh tuchar v_low)).
    + bad_branch.
    + forward_call (f, v_low, cl, fn, code, pos + 1, cap, bs, sh, Tsh).
      forward.
      destruct (pos + 1 <? Zlength bs) eqn:E2.
      * apply Z.ltb_lt in E2.
        replace (Z.min (pos + 2) (Zlength bs)) with (pos + 1 + 1) by lia.
        entailer!.
      * apply Z.ltb_ge in E2.
        replace (Z.min (pos + 2) (Zlength bs)) with (pos + 1) by lia.
        entailer!.
    + destruct (pos + 1 <? Zlength bs) eqn:E2.
      * forward_if. { bad_branch. }
        apply Z.ltb_lt in E2.
        forward.
        { entailer!. pose proof (proj1 (Forall_Znth bs _) H2 pos ltac:(lia)).
          simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
        forward.
        { entailer!. pose proof (proj1 (Forall_Znth bs _) H2 (pos + 1) ltac:(lia)).
          simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
        forward. forward.
        replace (pos + 1 <? Zlength bs) with true by (symmetry; apply Z.ltb_lt; lia).
        entailer!.
        rewrite Int.zero_ext_idem by lia. apply derives_refl.
      * forward_if.
        { forward. entailer!. }
        { bad_branch. }
  - apply Z.ltb_ge in E1.
    assert (pos = Zlength bs) by lia. subst pos.
    replace (Zlength bs + 1 <? Zlength bs) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (Z.min (Zlength bs + 2) (Zlength bs)) with (Zlength bs) by lia.
    forward_if (PROP () LOCAL (temp _t'2 (Vint Int.one);
        temp _frame f; temp _value b; lvar _high tuchar v_high; lvar _low tuchar v_low)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val (Zlength bs) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        data_at_ shb tushort b;
        data_at_ Tsh tuchar v_high; data_at_ Tsh tuchar v_low)).
    + forward. entailer!.
    + bad_branch.
    + forward_if.
      { forward. entailer!.
        - replace (Zlength bs + 1 <? Zlength bs) with false by (symmetry; apply Z.ltb_ge; lia).
          reflexivity.
        - replace (Zlength bs + 1 <? Zlength bs) with false by (symmetry; apply Z.ltb_ge; lia).
          replace (Z.min (Zlength bs + 2) (Zlength bs)) with (Zlength bs) by lia.
          cancel. }
      { bad_branch. }
Qed.
Lemma body_readConstant : semax_body Vprog Gprog f_readConstant readConstant_spec.
Proof.
  start_function.
  forward. forward. forward.
  match goal with |- context [temp _constants ?v] => set (cp := v) end.
  forward_call (f, v_index, cl, fn, code, pos, cap, bs, sh, Tsh).
  destruct (pos <? Zlength bs) eqn:E1.
  - apply Z.ltb_lt in E1.
    pose proof (proj1 (Forall_Znth bs _) H2 pos ltac:(lia)) as Hb.
    forward_if (PROP () LOCAL (temp _t'2 (Val.of_bool (negb (Znth pos bs <? nv)));
        temp _frame f; temp _constant b; lvar _index tuchar v_index;
        temp _constants cp)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val (pos + 1) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint nv) fn;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn;
        data_at_ shb (tptr tValue) b;
        data_at Tsh tuchar (vint (Znth pos bs)) v_index)).
    + bad_branch.
    + forward.
      { entailer!. simpl in Hb. lia. }
      assert_PROP (offset_val 4 cp = field_address tFunction (DOT _chunk DOT _constants DOT _count) fn).
      { entailer!. unfold cp. rewrite field_address_offset by auto. simpl.
        rewrite !offset_offset_val. reflexivity. }
      assert_PROP (isptr fn) by entailer!.
      forward.
      { entailer!. unfold cp. destruct fn; try contradiction. simpl. auto. }
      forward.
      entailer!.
      destruct (zlt (Znth pos bs) nv);
        [rewrite (proj2 (Z.ltb_lt _ _)) by auto | rewrite (proj2 (Z.ltb_ge _ _)) by lia];
        reflexivity.
    + forward_if.
      * forward. entailer!.
        all: destruct (Znth pos bs <? nv); [inv H5 | ]; simpl;
             first [reflexivity | apply derives_refl].
      * assert_PROP (offset_val 8 cp = field_address tFunction (DOT _chunk DOT _constants DOT _values) fn).
        { entailer!. unfold cp. rewrite field_address_offset by auto. simpl.
          rewrite !offset_offset_val. reflexivity. }
        assert (Hlt : Znth pos bs < nv).
        { destruct (zlt (Znth pos bs) nv); auto.
          match goal with H : typed_false _ _ |- _ =>
            rewrite (proj2 (Z.ltb_ge _ _)) in H by lia; inv H end. }
        assert (Hv : isptr varr) by (apply H4; simpl in Hb; lia).
        assert_PROP (isptr fn) by entailer!.
        forward.
        { entailer!. unfold cp. destruct fn; try contradiction. simpl. auto. }
        forward.
        { entailer!. simpl in Hb. lia. }
        forward. forward.
        rewrite (proj2 (Z.ltb_lt _ _) Hlt).
        entailer!.
  - apply Z.ltb_ge in E1.
    forward_if (PROP () LOCAL (temp _t'2 (Vint Int.one); lvar _index tuchar v_index)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint nv) fn;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn;
        data_at_ shb (tptr tValue) b;
        data_at_ Tsh tuchar v_index)).
    + forward. entailer!.
    + bad_branch.
    + forward_if.
      * forward; try entailer!.
      * bad_branch.
Qed.
Lemma body_readString : semax_body Vprog Gprog f_readString readString_spec. Proof. Admitted.
Lemma body_readUpvalue : semax_body Vprog Gprog f_readUpvalue readUpvalue_spec. Proof. Admitted.
Ltac cmp_tac := simpl; unfold Int64.lt; rewrite !Int64.signed_repr by rep_lia;
  match goal with |- context [zlt ?a ?b] => destruct (zlt a b) end;
  match goal with |- context [?x <=? ?y] =>
    destruct (x <=? y) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E] end;
  first [reflexivity | lia].

Lemma body_jump : semax_body Vprog Gprog f_jump jump_spec.
Proof.
  start_function.
  forward. forward. forward.
  forward.
  assert_PROP (offset_val 8 (offset_val 24 fn) = field_address tFunction (DOT _chunk DOT _code) fn).
  { entailer!. rewrite field_address_offset by auto. simpl. reflexivity. }
  forward.
  destruct code; try contradiction.
  forward.
  { entailer!. simpl. destruct (peq b b); [reflexivity | contradiction]. }
  assert (HS : force_val (sem_binary_operation' Osub (tptr tuchar) (tptr tuchar)
                 (offset_val pos (Vptr b i)) (Vptr b i)) = Vlong (Int64.repr pos))
    by (apply sub_pp_offset; rep_lia).
  rewrite HS.
  assert_PROP (offset_val 0 (offset_val 24 fn) = field_address tFunction (DOT _chunk DOT _count) fn).
  { entailer!. rewrite field_address_offset by auto. simpl. reflexivity. }
  set (ok := if fw then off <=? len - pos else off <=? pos).
  forward_if (PROP () LOCAL (temp _t'1 (Val.of_bool (negb ok)); temp _frame f;
      temp _offset (vint off); temp _forward (Val.of_bool fw))
    SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos (Vptr b i)) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) (Vptr b i) fn)).
  - forward. forward. entailer!.
    destruct fw; [ | inv H5]. subst ok. cmp_tac.
  - forward. entailer!.
    destruct fw; [inv H5 | ]. subst ok. cmp_tac.
  - subst ok.
    destruct fw.
    + destruct (off <=? len - pos) eqn:Eok.
      * apply Z.leb_le in Eok. forward_if. { bad_branch. }
        forward_if (PROP () LOCAL ()
          SEP (field_at Ews tFrame (DOT _closure) cl f;
            field_at Ews tFrame (DOT _ip) (offset_val (pos + off) (Vptr b i)) f;
            field_at Ews tClosure (DOT _function) fn cl;
            field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn;
            field_at Ews tFunction (DOT _chunk DOT _code) (Vptr b i) fn)).
        { forward. forward. entailer!. }
        { bad_branch. }
        forward.
      * forward_if. { forward; try entailer!. } { bad_branch. }
    + destruct (off <=? pos) eqn:Eok.
      * apply Z.leb_le in Eok. forward_if. { bad_branch. }
        forward_if (PROP () LOCAL ()
          SEP (field_at Ews tFrame (DOT _closure) cl f;
            field_at Ews tFrame (DOT _ip) (offset_val (pos - off) (Vptr b i)) f;
            field_at Ews tClosure (DOT _function) fn cl;
            field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn;
            field_at Ews tFunction (DOT _chunk DOT _code) (Vptr b i) fn)).
        { bad_branch. }
        { forward. forward. entailer!. simpl.
          rewrite Ptrofs.sub_add_opp, Ptrofs.add_assoc, Ptrofs.neg_repr, ptrofs_add_repr.
          replace (pos + - off) with (pos - off) by lia. apply derives_refl. }
        forward.
      * forward_if. { forward; try entailer!. } { bad_branch. }
Qed.
Lemma body_run : semax_body Vprog Gprog f_run run_spec. Proof. Admitted.
Lemma body_interpret : semax_body Vprog Gprog f_interpret interpret_spec. Proof. Admitted.
Lemma body_repl : semax_body Vprog Gprog f_repl repl_spec. Proof. Admitted.
Lemma body_fileError : semax_body Vprog Gprog f_fileError fileError_spec.
Proof.
  start_function.
  forward.
  forward_call (sh1, m, s1, gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream. auto. }
  forward.
  forward_call (sh2, p, s2, gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream. auto. }
  forward.
  forward_call (Ers, gv ___stringlit_102, bytes_of [34;46;10], gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream. auto. }
  forward_call 74.
  contradiction.
Qed.
Lemma body_readFile : semax_body Vprog Gprog f_readFile readFile_spec. Proof. Admitted.
Lemma body_runFile : semax_body Vprog Gprog f_runFile runFile_spec. Proof. Admitted.
Lemma body_clox_main : semax_body Vprog Gprog f_clox_main clox_main_spec. Proof. Admitted.
Lemma body_main : semax_body Vprog Gprog f_main main_spec. Proof. Admitted.
