(* body_run, the cases proved first (OP_POP, OP_JUMP, OP_LOOP,
   OP_JUMP_IF_FALSE, OP_NOT, OP_PRINT, OP_NEGATE) *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma case_4 : run_case 4.
Proof.
  case_start.
repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
       sep_apply (vw_fr gv U1 [] js1 t1 stk1 Hne). Intros cl' pos'.
       assert_PROP (field_compatible tVM [] (gv _vm)) as Hfc.
       { unfold fr_fields. entailer!; auto with field_compatible. }
       destruct (Z.leb 1 (t1 - jtop js1)) eqn:Ec.
       - apply Z.leb_le in Ec.
         eapply semax_dw.
         { unfold fr_fields. repeat flatten_sepcon_in_SEP.
           forward. forward.
           1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
           forward_if.
           - entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
           - sub_hyp Hfc.
           - forward. apply ENTAIL_refl. }
         forward_call (gv, stack_slot gv t1).
         forward.
         Exists U1 js1 (t1 - 1) stk1.
         replace (stack_slot gv t1) with (stack_slot gv (t1 - 1 + 1)) by (f_equal; lia).
         rewrite stack_slot_prev.
         assert (HF1 : Forall (fun j => 0 <= j <= t1 - 1) js1).
         { match goal with H : Forall (fun j => 0 <= j <= jtop js1) js1 |- _ =>
             eapply Forall_impl; [|exact H]; intros a Ha; simpl in Ha; lia end. }
         assert (HP1 : 0 <= pos' <= Int.max_signed) by lia.
         assert (HT1 : 0 <= t1 - 1 <= 16384) by lia.
         sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' (t1 - 1) HP1 HT1 HF1).
         match goal with |- context [data_at Tsh tuchar ?x v_instruction] => sep_apply (data_at_data_at_ Tsh tuchar x v_instruction) end.
         entailer!.
       - apply Z.leb_gt in Ec.
         eapply semax_dw with (Q := FF); [| apply semax_ff].
         unfold fr_fields. repeat flatten_sepcon_in_SEP.
         forward. forward.
         1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
         forward_if.
         + entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
         + sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' t1); auto.
           rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
         + sub_hyp Hfc.
Qed.

Lemma case_25 : run_case 25.
Proof.
  case_start.
repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
    sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl2 pos2 f2.
    sep_apply (vw_fn gv U1 f2 (next_of f2 U1)). Intros bs2 cap2 code2 vals2 vcap2 varr2.
    sep_apply (derives_refl' _ _ (fc_join gv js1 cl2 pos2 t1 f2 bs2 cap2 code2 vals2 vcap2 varr2)). repeat flatten_sepcon_in_SEP.
    destruct (pos2 + 1 <? Zlength bs2) eqn:E2.
    2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
      destruct (pos2 <? Zlength bs2) eqn:E3.
      - assert (E3' := proj1 (Z.ltb_lt _ _) E3).
        forward_call (fptr gv js1, v_offset, cl2, f2, code2, pos2, cap2, bs2, Ews, Tsh).
        { unfold code_ok. repeat split; auto with share; try rep_lia. }
        rewrite E3, E2. unfold frame_code.
        sep_apply (fc_close gv U1 js1 t1 stk1 cl2 (pos2 + 1) f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
        forward_if.
        + rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
        + bad_br.
      - forward_call (fptr gv js1, v_offset, cl2, f2, code2, pos2, cap2, bs2, Ews, Tsh).
        { unfold code_ok. repeat split; auto with share; try rep_lia. }
        rewrite E3, E2. unfold frame_code.
        sep_apply (fc_close gv U1 js1 t1 stk1 cl2 pos2 f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
        forward_if.
        + rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
        + bad_br. }
    assert (E2' : pos2 + 1 < Zlength bs2) by (apply Z.ltb_lt; auto).
    assert (E3 : (pos2 <? Zlength bs2) = true) by (apply Z.ltb_lt; lia).
    eapply semax_dw.
    { forward_call (fptr gv js1, v_offset, cl2, f2, code2, pos2, cap2, bs2, Ews, Tsh).
      { unfold code_ok. repeat split; auto with share; try rep_lia. }
      rewrite E3, E2.
      forward_if.
      - bad_br.
      - forward. apply ENTAIL_refl. }
    match goal with |- context [data_at Tsh tushort (Vint ?ov) v_offset] => set (offv := ov) end.
    assert (Hov : 0 <= Int.unsigned offv < two_p 16).
    { unfold offv. apply Int.zero_ext_range. first [rep_lia | compute; split; congruence]. }
    change (two_p 16) with 65536 in Hov.
    unfold frame_code. repeat flatten_sepcon_in_SEP.
    repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
    destruct (Int.unsigned offv <=? Zlength bs2 - (pos2 + 2)) eqn:E4.
    - assert (E4' := proj1 (Z.leb_le _ _) E4).
      eapply semax_dw.
      { forward.
        forward_call (fptr gv js1, cl2, f2, code2, pos2 + 2, Zlength bs2, Int.unsigned offv, true).
        { entailer!. simpl. rewrite Int.repr_unsigned. unfold offv. rewrite Int.zero_ext_idem by lia. reflexivity. }
        simpl. rewrite E4.
        forward_if.
        - bad_br.
        - forward. apply ENTAIL_refl. }
      forward.
      Exists U1 js1 t1 stk1.
      sep_apply (fc_close gv U1 js1 t1 stk1 cl2 (pos2 + 2 + Int.unsigned offv) f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
      match goal with |- context [data_at Tsh tuchar ?x v_instruction] => sep_apply (data_at_data_at_ Tsh tuchar x v_instruction) end.
      sep_apply (data_at_data_at_ Tsh tushort (Vint offv) v_offset).
      entailer!.
    - eapply semax_dw with (Q := FF); [| apply semax_ff].
      forward.
      forward_call (fptr gv js1, cl2, f2, code2, pos2 + 2, Zlength bs2, Int.unsigned offv, true).
      { entailer!. simpl. rewrite Int.repr_unsigned. unfold offv. rewrite Int.zero_ext_idem by lia. reflexivity. }
      simpl. rewrite E4.
      sep_apply (fc_close gv U1 js1 t1 stk1 cl2 (pos2 + 2) f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
      forward_if.
      + rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
      + bad_br.
Qed.

Lemma case_27 : run_case 27.
Proof.
  case_start.
repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
    sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl2 pos2 f2.
    sep_apply (vw_fn gv U1 f2 (next_of f2 U1)). Intros bs2 cap2 code2 vals2 vcap2 varr2.
    sep_apply (derives_refl' _ _ (fc_join gv js1 cl2 pos2 t1 f2 bs2 cap2 code2 vals2 vcap2 varr2)). repeat flatten_sepcon_in_SEP.
    destruct (pos2 + 1 <? Zlength bs2) eqn:E2.
    2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
      destruct (pos2 <? Zlength bs2) eqn:E3.
      - assert (E3' := proj1 (Z.ltb_lt _ _) E3).
        forward_call (fptr gv js1, v_offset__2, cl2, f2, code2, pos2, cap2, bs2, Ews, Tsh).
        { unfold code_ok. repeat split; auto with share; try rep_lia. }
        rewrite E3, E2. unfold frame_code.
        sep_apply (fc_close gv U1 js1 t1 stk1 cl2 (pos2 + 1) f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
        forward_if.
        + rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
        + bad_br.
      - forward_call (fptr gv js1, v_offset__2, cl2, f2, code2, pos2, cap2, bs2, Ews, Tsh).
        { unfold code_ok. repeat split; auto with share; try rep_lia. }
        rewrite E3, E2. unfold frame_code.
        sep_apply (fc_close gv U1 js1 t1 stk1 cl2 pos2 f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
        forward_if.
        + rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
        + bad_br. }
    assert (E2' : pos2 + 1 < Zlength bs2) by (apply Z.ltb_lt; auto).
    assert (E3 : (pos2 <? Zlength bs2) = true) by (apply Z.ltb_lt; lia).
    eapply semax_dw.
    { forward_call (fptr gv js1, v_offset__2, cl2, f2, code2, pos2, cap2, bs2, Ews, Tsh).
      { unfold code_ok. repeat split; auto with share; try rep_lia. }
      rewrite E3, E2.
      forward_if.
      - bad_br.
      - forward. apply ENTAIL_refl. }
    match goal with |- context [data_at Tsh tushort (Vint ?ov) v_offset__2] => set (offv := ov) end.
    assert (Hov : 0 <= Int.unsigned offv < two_p 16).
    { unfold offv. apply Int.zero_ext_range. first [rep_lia | compute; split; congruence]. }
    change (two_p 16) with 65536 in Hov.
    unfold frame_code. repeat flatten_sepcon_in_SEP.
    repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
    destruct (Int.unsigned offv <=? pos2 + 2) eqn:E4.
    - assert (E4' := proj1 (Z.leb_le _ _) E4).
      eapply semax_dw.
      { forward.
        forward_call (fptr gv js1, cl2, f2, code2, pos2 + 2, Zlength bs2, Int.unsigned offv, false).
        { entailer!. simpl. rewrite Int.repr_unsigned. unfold offv. rewrite Int.zero_ext_idem by lia. reflexivity. }
        simpl. rewrite E4.
        forward_if.
        - bad_br.
        - forward. apply ENTAIL_refl. }
      forward.
      Exists U1 js1 t1 stk1.
      sep_apply (fc_close gv U1 js1 t1 stk1 cl2 (pos2 + 2 - Int.unsigned offv) f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
      match goal with |- context [data_at Tsh tuchar ?x v_instruction] => sep_apply (data_at_data_at_ Tsh tuchar x v_instruction) end.
      sep_apply (data_at_data_at_ Tsh tushort (Vint offv) v_offset__2).
      entailer!.
    - eapply semax_dw with (Q := FF); [| apply semax_ff].
      forward.
      forward_call (fptr gv js1, cl2, f2, code2, pos2 + 2, Zlength bs2, Int.unsigned offv, false).
      { entailer!. simpl. rewrite Int.repr_unsigned. unfold offv. rewrite Int.zero_ext_idem by lia. reflexivity. }
      simpl. rewrite E4.
      sep_apply (fc_close gv U1 js1 t1 stk1 cl2 (pos2 + 2) f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
      forward_if.
      + rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
      + bad_br.
Qed.

Lemma case_26 : run_case 26.
Proof.
  case_start.
repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
    sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl2 pos2 f2.
    sep_apply (vw_fn gv U1 f2 (next_of f2 U1)). Intros bs2 cap2 code2 vals2 vcap2 varr2.
    sep_apply (derives_refl' _ _ (fc_join gv js1 cl2 pos2 t1 f2 bs2 cap2 code2 vals2 vcap2 varr2)). repeat flatten_sepcon_in_SEP.
    destruct (pos2 + 1 <? Zlength bs2) eqn:E2.
    2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
      destruct (pos2 <? Zlength bs2) eqn:E3.
      - assert (E3' := proj1 (Z.ltb_lt _ _) E3).
        forward_call (fptr gv js1, v_offset__1, cl2, f2, code2, pos2, cap2, bs2, Ews, Tsh).
        { unfold code_ok. repeat split; auto with share; try rep_lia. }
        rewrite E3, E2. unfold frame_code.
        sep_apply (fc_close gv U1 js1 t1 stk1 cl2 (pos2 + 1) f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
        forward_if.
        + rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
        + bad_br.
      - forward_call (fptr gv js1, v_offset__1, cl2, f2, code2, pos2, cap2, bs2, Ews, Tsh).
        { unfold code_ok. repeat split; auto with share; try rep_lia. }
        rewrite E3, E2. unfold frame_code.
        sep_apply (fc_close gv U1 js1 t1 stk1 cl2 pos2 f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
        forward_if.
        + rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
        + bad_br. }
    assert (E2' : pos2 + 1 < Zlength bs2) by (apply Z.ltb_lt; auto).
    assert (E3 : (pos2 <? Zlength bs2) = true) by (apply Z.ltb_lt; lia).
    eapply semax_dw.
    { forward_call (fptr gv js1, v_offset__1, cl2, f2, code2, pos2, cap2, bs2, Ews, Tsh).
      { unfold code_ok. repeat split; auto with share; try rep_lia. }
      rewrite E3, E2.
      forward_if.
      - bad_br.
      - forward. apply ENTAIL_refl. }
    match goal with |- context [data_at Tsh tushort (Vint ?ov) v_offset__1] => set (offv := ov) end.
    assert (Hov : 0 <= Int.unsigned offv < two_p 16).
    { unfold offv. apply Int.zero_ext_range. first [rep_lia | compute; split; congruence]. }
    change (two_p 16) with 65536 in Hov.
    unfold frame_code, fc_rest. repeat flatten_sepcon_in_SEP.
    assert_PROP (field_compatible tVM [] (gv _vm)) as Hfc.
    { entailer!; auto with field_compatible. }
    assert (Hjt1 : 0 <= jtop js1 <= t1).
    { assert (Hl : 1 <= Zlength js1) by (destruct js1; [congruence|]; rewrite Zlength_cons; pose proof (Zlength_nonneg js1); lia).
      pose proof Hjt as Hjt'. rewrite Forall_forall in Hjt'. unfold jtop. apply Hjt'. apply Znth_In. lia. }
    repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
    destruct (Z.leb 1 (t1 - jtop js1)) eqn:Ec.
    2: { apply Z.leb_gt in Ec.
         eapply semax_dw with (Q := FF); [| apply semax_ff].
         forward. forward.
         1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
         forward_if.
         + entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
         + sep_apply (fc_close_u gv U1 js1 t1 stk1 cl2 (pos2 + 2) f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
           rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
         + sub_hyp Hfc. }
    apply Z.leb_le in Ec.
    eapply semax_dw.
    { forward. forward.
      1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
      forward_if.
      - entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
      - sub_hyp Hfc.
      - forward. apply ENTAIL_refl. }
    forward_call (gv, 0, stack_slot gv t1).
    rewrite peek0_slot.
    sep_apply (fc_close_u gv U1 js1 t1 stk1 cl2 (pos2 + 2) f2 bs2 cap2 code2 vals2 vcap2 varr2); auto; try rep_lia.
    sep_apply (vmw_cell gv U1 [] js1 t1 stk1 (t1 - 1)); [rep_lia|]. Intros.
    forward_call (Ews, stack_slot gv (t1 - 1), Znth (t1 - 1) stk1).
    { repeat split; auto with share; eapply vh_value_in_ok; eassumption. }
    Intros b.
    sep_apply (modus_ponens_wand (data_at Ews tValue (Znth (t1 - 1) stk1) (stack_slot gv (t1 - 1))) (vmw gv U1 [] js1 t1 stk1)).
    match goal with P := @abbreviate ret_assert ?R |- _ =>
      match R with context [loop_nocontinue_ret_assert ?I _] => forward_if I end end.
    - destruct b; [|bad_br].
      sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl3 pos3 f3.
      sep_apply (vw_fn gv U1 f3 (next_of f3 U1)). Intros bs3 cap3 code3 vals3 vcap3 varr3.
      sep_apply (derives_refl' _ _ (fc_join gv js1 cl3 pos3 t1 f3 bs3 cap3 code3 vals3 vcap3 varr3)).
      unfold frame_code. repeat flatten_sepcon_in_SEP.
      apply semax_dw_only.
      destruct (Int.unsigned offv <=? Zlength bs3 - pos3) eqn:E4.
      + assert (E4' := proj1 (Z.leb_le _ _) E4).
        forward.
        forward_call (fptr gv js1, cl3, f3, code3, pos3, Zlength bs3, Int.unsigned offv, true).
        { entailer!. simpl. rewrite Int.repr_unsigned. unfold offv. rewrite Int.zero_ext_idem by lia. reflexivity. }
        simpl. rewrite E4.
        sep_apply (fc_close gv U1 js1 t1 stk1 cl3 (pos3 + Int.unsigned offv) f3 bs3 cap3 code3 vals3 vcap3 varr3); auto; try rep_lia.
        forward_if.
        * bad_br.
        * forward. Exists U1 js1 t1 stk1. to_blank. entailer!.
      + forward.
        forward_call (fptr gv js1, cl3, f3, code3, pos3, Zlength bs3, Int.unsigned offv, true).
        { entailer!. simpl. rewrite Int.repr_unsigned. unfold offv. rewrite Int.zero_ext_idem by lia. reflexivity. }
        simpl. rewrite E4.
        sep_apply (fc_close gv U1 js1 t1 stk1 cl3 pos3 f3 bs3 cap3 code3 vals3 vcap3 varr3); auto; try rep_lia.
        forward_if.
        * rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
        * bad_br.
    - destruct b; [bad_br|].
      forward. Exists U1 js1 t1 stk1. to_blank. entailer!.
    - Intros U2 js2 t2 stk2. forward. Exists U2 js2 t2 stk2. entailer!.
Qed.

Lemma case_22 : run_case 22.
Proof.
  case_start.
repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
       sep_apply (vw_fr gv U1 [] js1 t1 stk1 Hne). Intros cl' pos'.
       assert_PROP (field_compatible tVM [] (gv _vm)) as Hfc.
       { unfold fr_fields. entailer!; auto with field_compatible. }
       destruct (Z.leb 1 (t1 - jtop js1)) eqn:Ec.
       2: { apply Z.leb_gt in Ec.
         eapply semax_dw with (Q := FF); [| apply semax_ff].
         unfold fr_fields. repeat flatten_sepcon_in_SEP.
         forward. forward.
         1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
         forward_if.
         + entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
         + sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' t1); auto.
           rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
         + sub_hyp Hfc. }
       apply Z.leb_le in Ec.
       eapply semax_dw.
       { unfold fr_fields. repeat flatten_sepcon_in_SEP.
         forward. forward.
         1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
         forward_if.
         - entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
         - sub_hyp Hfc.
         - forward. apply ENTAIL_refl. }
       forward_call (gv, stack_slot gv t1).
       replace (stack_slot gv t1) with (stack_slot gv (t1 - 1 + 1)) by (f_equal; lia).
       rewrite stack_slot_prev.
       assert (HF1 : Forall (fun j => 0 <= j <= t1 - 1) js1).
       { match goal with H : Forall (fun j => 0 <= j <= jtop js1) js1 |- _ =>
           eapply Forall_impl; [|exact H]; intros a Ha; simpl in Ha; lia end. }
       assert (HP1 : 0 <= pos' <= Int.max_signed) by lia.
       assert (HT1 : 0 <= t1 - 1 <= 16384) by lia.
       sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' (t1 - 1) HP1 HT1 HF1).
       sep_apply (vmw_cell gv U1 [] js1 (t1 - 1) stk1 (t1 - 1)); [rep_lia|]. Intros.
       forward_call (Ews, stack_slot gv (t1 - 1), Znth (t1 - 1) stk1).
       { repeat split; auto with share; eapply vh_value_in_ok; eassumption. }
       Intros b.
       sep_apply (modus_ponens_wand (data_at Ews tValue (Znth (t1 - 1) stk1) (stack_slot gv (t1 - 1))) (vmw gv U1 [] js1 (t1 - 1) stk1)).
       forward_call (v_value, 0, b, Float.of_int (Int.repr 0), nullval).
       { entailer!; destruct b; simpl; auto. }
       let vv := constr:((vint 0, (Val.of_bool b, (Vfloat (Float.of_int (Int.repr 0)), nullval))) : reptype tValue) in
       sep_apply (push_res_cell gv U1 Ews v_value vv);
       ni_pre; forward_call (gv, U1, @nil val, js1, t1 - 1, stk1, v_value, Ews, vv, @None Z, @None (val * Z), @nil val, false).
       { repeat match goal with |- _ /\ _ => split end;
         try apply push_src_cell; try apply push_frame_same; try (right; reflexivity);
         try (let Hni := fresh in intro Hni; discriminate Hni); auto with share; try (apply vin_simple; lia). }
       Intros. ni_post.
       sep_apply (push_res_cell' gv U1 Ews v_value (vint 0, (Val.of_bool b, (Vfloat (Float.of_int (Int.repr 0)), nullval)))).
       forward.
       Exists U1 js1 (t1 - 1 + 1) (upd_Znth (t1 - 1) stk1 (vint 0, (Val.of_bool b, (Vfloat (Float.of_int (Int.repr 0)), nullval)))).
       sep_apply (data_at_data_at_ Ews tValue (vint 0, (Val.of_bool b, (Vfloat (Float.of_int (Int.repr 0)), nullval))) v_value).
       to_blank.
       entailer!.
Qed.

Lemma case_24 : run_case 24.
Proof.
  case_start.
repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
       sep_apply (vw_fr gv U1 [] js1 t1 stk1 Hne). Intros cl' pos'.
       assert_PROP (field_compatible tVM [] (gv _vm)) as Hfc.
       { unfold fr_fields. entailer!; auto with field_compatible. }
       destruct (Z.leb 1 (t1 - jtop js1)) eqn:Ec.
       2: { apply Z.leb_gt in Ec.
         eapply semax_dw with (Q := FF); [| apply semax_ff].
         unfold fr_fields. repeat flatten_sepcon_in_SEP.
         forward. forward.
         1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
         forward_if.
         + entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
         + sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' t1); auto.
           rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
         + sub_hyp Hfc. }
       apply Z.leb_le in Ec.
       eapply semax_dw.
       { unfold fr_fields. repeat flatten_sepcon_in_SEP.
         forward. forward.
         1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
         forward_if.
         - entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
         - sub_hyp Hfc.
         - forward. apply ENTAIL_refl. }
       forward_call (gv, stack_slot gv t1).
       replace (stack_slot gv t1) with (stack_slot gv (t1 - 1 + 1)) by (f_equal; lia).
       rewrite stack_slot_prev.
       assert (HF1 : Forall (fun j => 0 <= j <= t1 - 1) js1).
       { match goal with H : Forall (fun j => 0 <= j <= jtop js1) js1 |- _ =>
           eapply Forall_impl; [|exact H]; intros a Ha; simpl in Ha; lia end. }
       assert (HP1 : 0 <= pos' <= Int.max_signed) by lia.
       assert (HT1 : 0 <= t1 - 1 <= 16384) by lia.
       assert (Hvi : value_in U1 (Znth (t1 - 1) stk1)).
       { match goal with H : Forall (value_in U1) stk1 |- _ =>
           rewrite Forall_forall in H; apply H; apply Znth_In; lia end. }
       sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' (t1 - 1) HP1 HT1 HF1).
       forward_call (gv, stack_slot gv (t1 - 1), Ews, Znth (t1 - 1) stk1, Some (t1 - 1), U1, js1, t1 - 1, stk1).
       { unfold val_arg. entailer!. }
       unfold val_arg. Intros.
       unfold vmw at 1, stdio. Intros. repeat flatten_sepcon_in_SEP.
       forward.
       replace_SEP 2 (cstring Ers (bytes_of [10]) (gv ___stringlit_7) *
                      (cstring Ers (bytes_of [10]) (gv ___stringlit_7) -* lits gv)).
       { go_lower. apply (lits_focus gv ___stringlit_7 (bytes_of [10]) Clox.grp_run.lit_7). }
       repeat flatten_sepcon_in_SEP.
       forward_call (Ers, gv ___stringlit_7, bytes_of [10], gv ___stdout_FILE, false, gv).
       { simpl. entailer!. unfold std_stream; auto. }
       sep_apply (modus_ponens_wand (cstring Ers (bytes_of [10]) (gv ___stringlit_7)) (lits gv)).
       sep_apply (stdio_fold gv).
       forward.
       Exists U1 js1 (t1 - 1) stk1.
       to_blank.
       unfold vmw. entailer!.
Qed.

Lemma case_23 : run_case 23.
Proof.
  case_start.
repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
       sep_apply (vw_fr gv U1 [] js1 t1 stk1 Hne). Intros cl' pos'.
       assert_PROP (field_compatible tVM [] (gv _vm)) as Hfc.
       { unfold fr_fields. entailer!; auto with field_compatible. }
       destruct (Z.leb 1 (t1 - jtop js1)) eqn:Ec.
       2: { apply Z.leb_gt in Ec.
         eapply semax_dw with (Q := FF); [| apply semax_ff].
         unfold fr_fields. repeat flatten_sepcon_in_SEP.
         forward. forward.
         1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
         forward_if.
         + entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
         + sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' t1); auto.
           rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
         + sub_hyp Hfc. }
       apply Z.leb_le in Ec.
       eapply semax_dw.
       { unfold fr_fields. repeat flatten_sepcon_in_SEP.
         forward. forward.
         1: { entailer!. all: try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto). }
         forward_if.
         - entailer!. repeat split; try apply stack_slot_isptr; auto. apply stack_slot_sameblock; auto.
         - sub_hyp Hfc.
         - forward. apply ENTAIL_refl. }
       assert (HF1 : Forall (fun j => 0 <= j <= t1 - 1) js1).
       { match goal with H : Forall (fun j => 0 <= j <= jtop js1) js1 |- _ =>
           eapply Forall_impl; [|exact H]; intros a Ha; simpl in Ha; lia end. }
       assert (HP1 : 0 <= pos' <= Int.max_signed) by lia.
       assert (HT0 : 0 <= t1 <= 16384) by lia.
       assert (Hvi : value_in U1 (Znth (t1 - 1) stk1)).
       { match goal with H : Forall (value_in U1) stk1 |- _ =>
           rewrite Forall_forall in H; apply H; apply Znth_In; lia end. }
       forward_call (gv, 0, stack_slot gv t1).
       rewrite peek0_slot.
       sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' t1 HP1 HT0 Hjt).
       sep_apply (vmw_cell gv U1 [] js1 t1 stk1 (t1 - 1)); [rep_lia|]. Intros.
       destruct (Znth (t1 - 1) stk1) as [vty [vb [vf vo]]] eqn:Ev.
       destruct Hvi as [[ty [Hty Hr]] [Hb [Hf [Ho _]]]]. subst vty.
       destruct vf; try contradiction.
       forward.
       sep_apply (modus_ponens_wand (data_at Ews tValue (vint ty, (vb, (Vfloat f, vo))) (stack_slot gv (t1 - 1))) (vmw gv U1 [] js1 t1 stk1)).
       destruct (Z.eq_dec ty 2) as [-> | Hne2].
       2: { forward_if.
            - rt_err gv U1 js1 t1 stk1 (gv ___stringlit_96) neg_msg (lit_96 gv) v_value.
            - destruct (Hty4 ty Hr) as [ Ety | [ Ety | [ Ety | Ety ]]]; subst ty; try lia; bad_br. }
       forward_if.
       { bad_br. }
       assert (HT2 : 0 <= t1 - 1 <= 16384) by lia.
       sep_apply (vmw_top gv U1 [] js1 t1 stk1 (t1 - 1) HT2 HF1). Intros.
       forward_call (gv, stack_slot gv t1).
       replace (stack_slot gv t1) with (stack_slot gv (t1 - 1 + 1)) by (f_equal; lia).
       rewrite stack_slot_prev.
       sep_apply (modus_ponens_wand (field_at Ews tVM (DOT _stackTop) (stack_slot gv (t1 - 1)) (gv _vm)) (vmw gv U1 [] js1 (t1 - 1) stk1)).
       sep_apply (vmw_cell gv U1 [] js1 (t1 - 1) stk1 (t1 - 1)); [rep_lia|]. Intros.
       rewrite Ev.
       forward.
       sep_apply (modus_ponens_wand (data_at Ews tValue (vint 2, (vb, (Vfloat f, vo))) (stack_slot gv (t1 - 1))) (vmw gv U1 [] js1 (t1 - 1) stk1)).
       forward_call (v_value, 2, false, Float.neg f, nullval).
       let vv := constr:((vint 2, (Val.of_bool false, (Vfloat (Float.neg f), nullval))) : reptype tValue) in
       sep_apply (push_res_cell gv U1 Ews v_value vv);
       ni_pre; forward_call (gv, U1, @nil val, js1, t1 - 1, stk1, v_value, Ews, vv, @None Z, @None (val * Z), @nil val, false).
       { repeat match goal with |- _ /\ _ => split end;
         try apply push_src_cell; try apply push_frame_same; try (right; reflexivity);
         try (let Hni := fresh in intro Hni; discriminate Hni); auto with share; try (apply vin_simple; lia). }
       Intros. ni_post.
       sep_apply (push_res_cell' gv U1 Ews v_value (vint 2, (Val.of_bool false, (Vfloat (Float.neg f), nullval)))).
       forward.
       Exists U1 js1 (t1 - 1 + 1) (upd_Znth (t1 - 1) stk1 (vint 2, (Val.of_bool false, (Vfloat (Float.neg f), nullval)))).
       sep_apply (data_at_data_at_ Ews tValue (vint 2, (Val.of_bool false, (Vfloat (Float.neg f), nullval))) v_value).
       to_blank.
       entailer!.
Qed.
