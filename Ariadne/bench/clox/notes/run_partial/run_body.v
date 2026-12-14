(* Work in progress on body_run (NOT listed in proof_files.txt; needs
   run_lemmas.vo).  State when the session stopped:
   - the outer loop invariant, the readByte step (both outcomes), the dispatch
     of the switch (forward_if on the invariant taken from the
     loop_nocontinue_ret_assert postcondition) and the cases OP_NIL, OP_TRUE,
     OP_FALSE and default compile;
   - session 3: OP_POP, OP_JUMP, OP_LOOP, OP_JUMP_IF_FALSE, OP_NOT, OP_PRINT,
     OP_NEGATE also compile (OP_PRINT: unfold vmw/stdio, replace_SEP for the
     literal since sep_apply lits_focus fails there; OP_NEGATE: destruct the
     cell value, case on its tag with Hty4, vmw_top for pop)
     (patterns: stack check = vw_fr + stack_slot_sub/sameblock + sub_hyp,
     closing with fr_close'; readShort/jump = vw_frc/vw_fn/fc_join, closing
     with fc_close / fc_close_u; a stack cell = vmw_cell + modus_ponens_wand;
     each case's offset local is v_offset, v_offset__1, v_offset__2 ...);
   - the other 26 cases are admitted (goal numbers once the proved ones are
     removed: 1 CONSTANT, 2 GET_LOCAL, ..., 18 DIVIDE, 19 CALL, ..., 26 METHOD).
   Findings:
   - do { s } while (0); c  is handled by semax_dw (decide the check's
     outcome BEFORE applying it, so the evar postcondition of s can mention
     the variables introduced so far; failing outcomes use Q := FF);
   - the case statements are nested sequences: apply -> seq_assoc first;
   - clear the 37 hypotheses `Int.unsigned _ <> Int.unsigned _` left by the
     switch, or forward_call runs out of memory (exit 137). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.
Require Import Clox.run_lemmas.
Lemma semax_dw {cs : compspecs} {Espec : OracleKind} : forall Delta (P Q : environ -> mpred) s c R,
  semax Delta P s (loop1_ret_assert Q (overridePost Q R)) ->
  semax Delta Q c R ->
  semax Delta P (Ssequence (Sloop s Sbreak) c) R.
Proof.
  intros. eapply semax_seq; [|eassumption].
  apply semax_loop with (Q' := Q); [exact H|].
  destruct R. eapply semax_pre; [|apply semax_break]. simpl.
  first [ apply andp_left2; apply derives_refl
        | intro rho; simpl; apply andp_left2; apply derives_refl
        | intros; apply andp_left2; apply derives_refl ].
Qed.

Lemma semax_dw_last {cs : compspecs} {Espec : OracleKind} : forall Delta (P : environ -> mpred) s R,
  semax Delta P s (loop1_ret_assert FF R) ->
  semax Delta P (Sloop s Sbreak) R.
Proof.
  intros. apply semax_loop with (Q' := FF); [exact H|].
  eapply semax_pre; [|apply semax_ff]. apply andp_left2. apply derives_refl.
Qed.

Lemma vin_simple : forall U ty b f, 0 <= ty <= 2 ->
  value_in U (vint ty, (Val.of_bool b, (Vfloat f, nullval))).
Proof.
  intros. unfold value_in.
  split; [exists ty; split; [reflexivity | lia]|].
  split; [destruct b; simpl; first [auto | left; reflexivity | right; reflexivity]|].
  split; [simpl; auto|]. split; [simpl; auto|].
  intro E. apply Vint_inj in E. apply (f_equal Int.unsigned) in E.
  rewrite !Int.unsigned_repr in E by rep_lia. lia.
Qed.

(* push(&value) of a value just set, then break *)
Ltac push_simple gv U1 js1 t1 stk1 ty b v_value v_instruction :=
  let vv := constr:((vint ty, (Val.of_bool b, (Vfloat (Float.of_int (Int.repr 0)), nullval))) : reptype tValue) in
  sep_apply (push_res_cell gv U1 Ews v_value vv);
  forward_call (gv, U1, @nil val, js1, t1, stk1, v_value, Ews, vv, @None Z, @None (val * Z), @nil val);
  [ repeat match goal with |- _ /\ _ => split end;
    try apply push_src_cell; try apply push_frame_same; try (right; reflexivity);
    auto with share; apply vin_simple; lia | ];
  Intros;
  sep_apply (push_res_cell' gv U1 Ews v_value vv);
  forward;
  Exists U1 js1 (t1 + 1) (upd_Znth t1 stk1 vv);
  sep_apply (data_at_data_at_ Ews tValue vv v_value);
  match goal with |- context [data_at Tsh tuchar ?x v_instruction] => sep_apply (data_at_data_at_ Tsh tuchar x v_instruction) end;
  entailer!;
  apply Forall_upd_Znth; auto; apply vin_simple; lia.

Ltac bad_br := first
  [ match goal with H : typed_false _ _ |- _ => solve [inv H] end
  | match goal with H : typed_true _ _ |- _ => solve [inv H] end
  | discriminate | contradiction
  | match goal with H : _ |- _ => solve [inversion H] end
  | match goal with |- ?G => idtac "BADBR" G; fail 1 end ].

Local Ltac lit_in := unfold lit_table; repeat (first [left; reflexivity | right]).

Definition bc_msg : list byte := bytes_of [73;110;118;97;108;105;100;32;98;121;116;101;99;111;100;101;46].

Lemma lit_94 : forall gv, is_lit gv (gv ___stringlit_94) bc_msg.
Proof. intros. exists ___stringlit_94. split; [lit_in | reflexivity]. Qed.

(* the error exit: runtimeError(msg); return INTERPRET_RUNTIME_ERROR *)
Ltac rt_err gv U1 js1 t1 stk1 m ms Hlit vv :=
  forward_call (gv, U1, @nil val, js1, t1, stk1, m, ms);
  [ try (split; [apply Hlit | right; reflexivity]) | ];
  try sep_apply (data_at_data_at_ Ews tValue _ vv);
  sep_apply (data_at__Tsh_join tValue vv);
  forward;
  Exists 2 U1 0 stk1; entailer!.

Lemma stack_slot_sub : forall gv a b, field_compatible tVM [] (gv _vm) -> (0 <= b /\ b <= a /\ a <= 16384)%Z ->
  force_val (sem_sub_pp tValue (stack_slot gv a) (stack_slot gv b)) = Vlong (Int64.repr (a - b)).
Proof.
  intros gv a b H Hab. unfold stack_slot.
  rewrite field_address_offset by auto with field_compatible.
  destruct H as [Hp _]. destruct (gv _vm) eqn:E; try contradiction.
  simpl offset_val. unfold sem_sub_pp. simpl.
  destruct (eq_block b0 b0); [|contradiction]. simpl.
  unfold Vptrofs. simpl. f_equal.
  rewrite !(Ptrofs.add_commut (Ptrofs.add i _)).
  rewrite Ptrofs.sub_shifted.
  unfold Ptrofs.sub. rewrite !Ptrofs.unsigned_repr by rep_lia.
  unfold Ptrofs.divs. rewrite !Ptrofs.signed_repr by rep_lia.
  replace (24 * a - 24 * b)%Z with ((a - b) * 24)%Z by lia.
  rewrite Z.quot_mul by lia.
  unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma stack_slot_sameblock : forall gv a b, field_compatible tVM [] (gv _vm) ->
  is_true (sameblock (stack_slot gv a) (stack_slot gv b)).
Proof.
  intros gv a b H. unfold stack_slot.
  rewrite field_address_offset by auto with field_compatible.
  destruct H as [Hp _]. destruct (gv _vm); try contradiction.
  simpl. unfold sameblock. simpl. destruct (peq b0 b0); simpl; auto; congruence.
Qed.

Lemma fr_close' : forall gv U L js stk cl pos t,
  0 <= pos <= Int.max_signed -> 0 <= t <= 16384 -> Forall (fun j => 0 <= j <= t) js ->
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) * field_at Ews tFrame (DOT _ip) (vint pos) (fptr gv js) *
  field_at Ews tFrame (DOT _slots) (stack_slot gv (jtop js)) (fptr gv js) *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) * fr_wand gv U L js stk cl
  |-- vmw gv U L js t stk.
Proof.
  intros. eapply derives_trans; [|apply (fr_wand_close gv U L js stk cl pos t); auto].
  unfold fr_fields. cancel.
Qed.

(* close the frame from frame_code's fields (unfolded) and the rest *)
Lemma fc_close : forall gv U js t stk cl pos f bs cap code vals vcap varr,
  In (cl, 2) U -> In (f, 3) U -> 0 <= pos <= Int.max_signed -> 0 <= t <= 16384 ->
  Forall (fun j => 0 <= j <= t) js ->
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) *
  field_at Ews tFrame (DOT _ip) (vint pos) (fptr gv js) *
  field_at Ews tClosure (DOT _function) f cl *
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) f *
  field_at Ews tFunction (DOT _chunk DOT _code) code f *
  code_at Ews cap bs code *
  fc_rest gv js t f vals vcap varr *
  (fn_code f bs cap code vals vcap varr -* node gv U f 3 (next_of f U)) *
  (field_at Ews tClosure (DOT _function) f cl -* node gv U cl 2 (next_of cl U)) *
  fr_wand gv U [f; cl] js stk cl |-- vmw gv U [] js t stk.
Proof.
  intros.
  eapply derives_trans; [|apply (vw_restore gv U js t stk cl pos f); auto].
  eapply derives_trans; [|apply sepcon_derives; [apply sepcon_derives;
     [apply derives_refl | apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr))] | apply derives_refl]].
  unfold fn_code, fr_fields, fc_rest. cancel.
Qed.

Lemma semax_dw_only {cs : compspecs} {Espec : OracleKind} : forall Delta (P : environ -> mpred) s R,
  semax Delta P s (loop1_ret_assert (RA_normal R) R) ->
  semax Delta P (Sloop s Sbreak) R.
Proof.
  intros. apply semax_loop with (Q' := RA_normal R); [exact H|].
  destruct R. eapply semax_pre; [|apply semax_break]. simpl.
  first [ apply andp_left2; apply derives_refl
        | intro rho; simpl; apply andp_left2; apply derives_refl
        | intros; apply andp_left2; apply derives_refl ].
Qed.

Lemma vmw_cell : forall gv U L js t stk k, 0 <= k < 16384 ->
  vmw gv U L js t stk |-- !! value_in U (Znth k stk) &&
   (data_at Ews tValue (Znth k stk) (stack_slot gv k) *
    (data_at Ews tValue (Znth k stk) (stack_slot gv k) -* vmw gv U L js t stk)).
Proof.
  intros. unfold vmw, vm_state. Intros frs gl st ini os.
  apply andp_right.
  { apply prop_right. match goal with H : Forall (value_in U) stk |- _ =>
      rewrite Forall_forall in H; apply H; apply Znth_In; lia end. }
  rewrite (vh_vm_unfold gv).
  sep_apply (vh_stack_focus gv stk k); auto; try lia.
  cancel.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (vh_stack_unfocus gv stk k (Znth k stk)).
  rewrite upd_Znth_triv by (auto; lia).
  Exists frs gl st ini os. rewrite (vh_vm_unfold gv). entailer!.
Qed.

Lemma fc_close_u : forall gv U js t stk cl pos f bs cap code vals vcap varr,
  In (cl, 2) U -> In (f, 3) U -> 0 <= pos <= Int.max_signed -> 0 <= t <= 16384 ->
  Forall (fun j => 0 <= j <= t) js ->
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) *
  field_at Ews tFrame (DOT _ip) (vint pos) (fptr gv js) *
  field_at Ews tClosure (DOT _function) f cl *
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) f *
  field_at Ews tFunction (DOT _chunk DOT _code) code f *
  code_at Ews cap bs code *
  field_at Ews tFrame (DOT _slots) (stack_slot gv (jtop js)) (fptr gv js) *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) f *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr f *
  vals_at vcap vals varr *
  (fn_code f bs cap code vals vcap varr -* node gv U f 3 (next_of f U)) *
  (field_at Ews tClosure (DOT _function) f cl -* node gv U cl 2 (next_of cl U)) *
  fr_wand gv U [f; cl] js stk cl |-- vmw gv U [] js t stk.
Proof.
  intros. eapply derives_trans; [|apply (fc_close gv U js t stk cl pos f bs cap code vals vcap varr); auto].
  unfold fc_rest. cancel.
Qed.

Ltac to_blank := repeat match goal with |- context [data_at Tsh ?ty ?x ?p] =>
  sep_apply (data_at_data_at_ Tsh ty x p) end.

Definition neg_msg : list byte :=
  bytes_of [79;112;101;114;97;110;100;32;109;117;115;116;32;98;101;32;97;32;110;117;109;98;101;114;46].

Lemma lit_96 : forall gv, is_lit gv (gv ___stringlit_96) neg_msg.
Proof. intros. exists ___stringlit_96. split; [lit_in | reflexivity]. Qed.

Lemma Hty4 : forall ty, 0 <= ty <= 3 -> ty = 0 \/ ty = 1 \/ ty = 2 \/ ty = 3.
Proof. intros; lia. Qed.

Lemma peek0_slot : forall gv t,
  offset_val (- (1 + 0) * sizeof tValue) (stack_slot gv t) = stack_slot gv (t - 1).
Proof. intros. unfold stack_slot. rewrite offset_offset_val. f_equal. simpl. lia. Qed.

(* a branch hypothesis on (stackTop - slots >= n) that contradicts the known depth *)
Ltac sub_hyp Hfc :=
  match goal with H : context [sem_sub_pp tValue (stack_slot ?g ?a) (stack_slot ?g ?b)] |- _ =>
    rewrite (stack_slot_sub g a b Hfc) in H by lia;
    simpl in H; try unfold Int64.lt in H;
    rewrite ?Int64.signed_repr in H by rep_lia;
    destruct (zlt _ _) as [Hz|Hz] in H;
    first [ (revert Hz; rewrite ?Int64.signed_repr, ?Int.signed_repr by rep_lia; intro Hz; lia)
          | (simpl in H; bad_br)
          | let T := type of Hz in idtac "SUBHYP" T; fail 1 ]
  end.

Lemma body_run : semax_body Vprog Gprog f_run run_spec.
Proof.
  start_function.
  rewrite (data_at__Tsh_split tValue v_value).
  assert (Hn1 : 1 <= Zlength js).
  { destruct js; [congruence|]. rewrite Zlength_cons. pose proof (Zlength_nonneg js). lia. }
  sep_apply (vw_fc gv U [] js t stk). Intros.
  forward. forward.
  rewrite fptr_eq by (auto; lia).
  sep_apply (modus_ponens_wand (field_at Ews tVM (DOT _frameCount) (vint (Zlength js)) (gv _vm))
               (vmw gv U [] js t stk)).
  match goal with |- semax _ (PROPx _ (LOCALx (_ :: _ :: ?Q) (SEPx (_ :: ?R)))) _ _ =>
    forward_loop (EX U1 : universe, EX js1 : list Z, EX t1 : Z, EX stk1 : list (reptype tValue),
      PROPx [grows U U1; js1 <> []] (LOCALx (temp _frame (fptr gv js1) :: Q)
        (SEPx (vmw gv U1 [] js1 t1 stk1 :: R)))) end.
  { Exists U js t stk. entailer!. exists nil. auto. }
  Intros U1 js1 t1 stk1.
  match goal with H : js1 <> [] |- _ => rename H into Hne end.
  match goal with H : grows U U1 |- _ => rename H into Hg end.
  sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl pos f.
  sep_apply (vw_fn gv U1 f (next_of f U1)). Intros bs cap code vals vcap varr.
  sep_apply (derives_refl' _ _ (fc_join gv js1 cl pos t1 f bs cap code vals vcap varr)). repeat flatten_sepcon_in_SEP.
  assert (Hjt : Forall (fun j => 0 <= j <= t1) js1).
  { eapply Forall_impl; [|eassumption]. intros a Ha; simpl in Ha; lia. }
  first [ apply -> seq_assoc | apply <- seq_assoc ].
  match goal with |- semax _ _ (Ssequence (Sloop _ Sbreak) _) _ => idtac "SHAPE OK" end.
  destruct (pos <? Zlength bs) eqn:Eb.
  2:{ eapply semax_dw with (Q := FF); [| apply semax_ff].
    forward_call (fptr gv js1, v_instruction, cl, f, code, pos, cap, bs, Ews, Tsh).
    { unfold code_ok. repeat split; auto with share; try rep_lia. }
    try rewrite Eb.
    sep_apply (derives_refl' _ _ (eq_sym (fc_join gv js1 cl pos t1 f bs cap code vals vcap varr))).
    sep_apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr) (node gv U1 f 3 (next_of f U1))).
    sep_apply (vw_restore gv U1 js1 t1 stk1 cl pos f); auto; try rep_lia.
    forward_if.
    - rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
    - bad_br. }
  apply Z.ltb_lt in Eb.
  eapply semax_dw.
  { forward_call (fptr gv js1, v_instruction, cl, f, code, pos, cap, bs, Ews, Tsh).
    { unfold code_ok. repeat split; auto with share; try rep_lia. }
    try rewrite (proj2 (Z.ltb_lt _ _) Eb).
    sep_apply (derives_refl' _ _ (eq_sym (fc_join gv js1 cl (pos + 1) t1 f bs cap code vals vcap varr))).
    sep_apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr) (node gv U1 f 3 (next_of f U1))).
    sep_apply (vw_restore gv U1 js1 t1 stk1 cl (pos + 1) f); auto; try rep_lia.
    forward_if.
    - bad_br.
    - forward. apply ENTAIL_refl. }
  assert (Hins : 0 <= Znth pos bs <= 255).
  { match goal with H : Forall (fun x => 0 <= x <= Byte.max_unsigned) bs |- _ =>
      rewrite Forall_forall in H; apply H; apply Znth_In; lia end. }
  forward.
  { entailer!. try (simpl; rewrite Int.unsigned_repr by rep_lia); try rep_lia. }
  match goal with P := @abbreviate ret_assert ?R |- _ =>
    match R with loop_nocontinue_ret_assert ?I _ => forward_if I end end.
  all: repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => clear H end.
  (* OP_NIL, OP_TRUE, OP_FALSE *)
  2: { forward_call (v_value, 1, false, Float.of_int (Int.repr 0), nullval).
       push_simple gv U1 js1 t1 stk1 1 false v_value v_instruction. }
  2: { forward_call (v_value, 0, true, Float.of_int (Int.repr 0), nullval).
       push_simple gv U1 js1 t1 stk1 0 true v_value v_instruction. }
  2: { forward_call (v_value, 0, false, Float.of_int (Int.repr 0), nullval).
       push_simple gv U1 js1 t1 stk1 0 false v_value v_instruction. }
  (* default *)
  35: { first [ eapply semax_dw with (Q := FF); [| apply semax_ff] | apply semax_dw_last ].
        forward_if.
        - repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => clear H end.
          idtac "RT0".
          forward_call (gv, U1, @nil val, js1, t1, stk1, gv ___stringlit_94, bc_msg).
          { split; [apply (lit_94 gv) | right; reflexivity]. }
          sep_apply (data_at__Tsh_join tValue v_value).
          idtac "RT1".
          forward.
          idtac "RT2".
          Exists 2 U1 0 stk1. entailer!.
        - bad_br. }
  (* OP_POP *)
  2: { repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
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
         + sub_hyp Hfc. }
  (* OP_JUMP *)
  22: { repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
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
      + bad_br. }
  (* OP_LOOP *)
  23: { repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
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
      + bad_br. }
  (* OP_JUMP_IF_FALSE *)
  22: { repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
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
    - Intros U2 js2 t2 stk2. forward. Exists U2 js2 t2 stk2. entailer!. }
  (* OP_NOT *)
  19: { repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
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
       forward_call (gv, U1, @nil val, js1, t1 - 1, stk1, v_value, Ews, vv, @None Z, @None (val * Z), @nil val).
       { repeat match goal with |- _ /\ _ => split end;
         try apply push_src_cell; try apply push_frame_same; try (right; reflexivity);
         auto with share; try (apply vin_simple; lia). }
       Intros.
       sep_apply (push_res_cell' gv U1 Ews v_value (vint 0, (Val.of_bool b, (Vfloat (Float.of_int (Int.repr 0)), nullval)))).
       forward.
       Exists U1 js1 (t1 - 1 + 1) (upd_Znth (t1 - 1) stk1 (vint 0, (Val.of_bool b, (Vfloat (Float.of_int (Int.repr 0)), nullval)))).
       sep_apply (data_at_data_at_ Ews tValue (vint 0, (Val.of_bool b, (Vfloat (Float.of_int (Int.repr 0)), nullval))) v_value).
       to_blank.
       entailer!. }
  (* OP_PRINT *)
  20: { repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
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
       unfold vmw. entailer!. }
  (* OP_NEGATE *)
  19: { repeat match goal with |- semax _ _ (Ssequence (Ssequence _ _) _) _ => apply -> seq_assoc end.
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
       sep_apply (modus_ponens_wand (data_at Ews tValue (vint ty, (vb, (Vfloat f0, vo))) (stack_slot gv (t1 - 1))) (vmw gv U1 [] js1 t1 stk1)).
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
       sep_apply (modus_ponens_wand (data_at Ews tValue (vint 2, (vb, (Vfloat f0, vo))) (stack_slot gv (t1 - 1))) (vmw gv U1 [] js1 (t1 - 1) stk1)).
       forward_call (v_value, 2, false, Float.neg f0, nullval).
       let vv := constr:((vint 2, (Val.of_bool false, (Vfloat (Float.neg f0), nullval))) : reptype tValue) in
       sep_apply (push_res_cell gv U1 Ews v_value vv);
       forward_call (gv, U1, @nil val, js1, t1 - 1, stk1, v_value, Ews, vv, @None Z, @None (val * Z), @nil val).
       { repeat match goal with |- _ /\ _ => split end;
         try apply push_src_cell; try apply push_frame_same; try (right; reflexivity);
         auto with share; try (apply vin_simple; lia). }
       Intros.
       sep_apply (push_res_cell' gv U1 Ews v_value (vint 2, (Val.of_bool false, (Vfloat (Float.neg f0), nullval)))).
       forward.
       Exists U1 js1 (t1 - 1 + 1) (upd_Znth (t1 - 1) stk1 (vint 2, (Val.of_bool false, (Vfloat (Float.neg f0), nullval)))).
       sep_apply (data_at_data_at_ Ews tValue (vint 2, (Val.of_bool false, (Vfloat (Float.neg f0), nullval))) v_value).
       to_blank.
       entailer!. }
  all: admit.
Admitted.
