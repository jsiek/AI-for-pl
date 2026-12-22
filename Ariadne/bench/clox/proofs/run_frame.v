(* Views of the VM for the top call frame, and helpers for body_run (run_c*.v, run_main.v). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* do { s } while (0); c  with s free of break/continue *)
Lemma semax_dw0 {cs : compspecs} {Espec : OracleKind} : forall Delta (P Q : environ -> mpred) s c R,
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

Definition fptr (gv : globals) (js : list Z) : val :=
  field_address (tarray tFrame 64) [ArraySubsc (Zlength js - 1)] (field_address tVM (DOT _frames) (gv _vm)).
Definition jtop (js : list Z) : Z := Znth (Zlength js - 1) js.

Definition fr_fields (gv : globals) (js : list Z) (cl : val) (pos t : Z) : mpred :=
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) *
  field_at Ews tFrame (DOT _ip) (vint pos) (fptr gv js) *
  field_at Ews tFrame (DOT _slots) (stack_slot gv (jtop js)) (fptr gv js) *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm).

Definition fr_wand (gv : globals) (U : universe) (L : list val) (js : list Z) (stk : list (reptype tValue)) (cl : val) : mpred :=
  ALL pos' : Z, ALL t' : Z,
    !! (0 <= pos' <= Int.max_signed /\ 0 <= t' <= 16384 /\ Forall (fun j => 0 <= j <= t') js) -->
    (fr_fields gv js cl pos' t' -* vmw gv U L js t' stk).

Lemma fr_wand_close : forall gv U L js stk cl pos t,
  0 <= pos <= Int.max_signed -> 0 <= t <= 16384 -> Forall (fun j => 0 <= j <= t) js ->
  fr_wand gv U L js stk cl * fr_fields gv js cl pos t |-- vmw gv U L js t stk.
Proof.
  intros. unfold fr_wand.
  eapply derives_trans; [apply sepcon_derives; [|apply derives_refl]|].
  { apply allp_left with pos. apply allp_left with t. rewrite prop_imp by auto. apply derives_refl. }
  rewrite sepcon_comm. apply modus_ponens_wand.
Qed.

Lemma vw_fr : forall gv U L js t stk, js <> [] ->
  vmw gv U L js t stk |-- EX cl : val, EX pos : Z,
   !! (In (cl, 2) U /\ 0 <= pos <= Int.max_signed /\ isptr (stack_slot gv t) /\
       0 <= jtop js <= t /\ 0 <= t <= 16384 /\ Forall (fun j => 0 <= j <= jtop js) js /\
       U_ok U /\ Zlength stk = 16384 /\ Forall (value_in U) stk /\ lent_ok U L) &&
   (fr_fields gv js cl pos t * fr_wand gv U L js stk cl).
Proof.
  intros gv U L js t stk Hjs.
  unfold vmw, vm_state. Intros frs gl st ini os.
  assert (Hn : 1 <= Zlength js <= 64).
  { destruct js; [congruence|]. rewrite Zlength_cons in *. pose proof (Zlength_nonneg js). lia. }
  set (i := Zlength js - 1) in *.
  assert (Hi2 : i = Zlength js - 1) by reflexivity.
  assert (Hi : 0 <= i < 64) by lia.
  match goal with H: forall a, 0 <= a < Zlength js -> frame_in _ _ _ _ |- _ =>
    pose proof (H i ltac:(lia)) as Hfi end.
  destruct (Znth i frs) as [cl [ip sl]] eqn:Efr.
  destruct Hfi as [Hcl [[pos [Eip Hpos]] Esl]]. subst ip sl. change val in cl.
  assert_PROP (field_compatible tVM [] (gv _vm)) as FC by entailer!.
  vm_unf.
  rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
  assert_PROP (field_compatible (tarray tFrame 64) [] (field_address tVM (DOT _frames) (gv _vm))) as FCa.
  { entailer!. }
  assert (Hlf : Zlength frs = 64) by auto.
  rewrite (focus_elem Ews tFrame 64 i frs) by auto.
  rewrite Efr.
  change (field_address (tarray tFrame 64) [ArraySubsc i] (field_address tVM (DOT _frames) (gv _vm)))
    with (fptr gv js).
  unfold_data_at (data_at Ews tFrame _ (fptr gv js)).
  Exists cl pos.
  assert (Hst : isptr (stack_slot gv t)) by (apply stack_slot_isptr; auto).
  assert (Hsorted : forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) by auto.
  assert (Hall : Forall (fun j => 0 <= j <= t) js) by auto.
  assert (Hj : 0 <= Znth i js <= t).
  { rewrite Forall_forall in Hall. apply Hall. apply Znth_In. lia. }
  apply andp_right.
  { apply prop_right. unfold jtop. fold i.
    assert (Hfa : Forall (fun j => 0 <= j <= Znth i js) js).
    { rewrite Forall_forall. intros x Hx. apply In_Znth in Hx. destruct Hx as [a [Ha Ex]]. subst x.
      split; [rewrite Forall_forall in Hall; apply Hall; apply Znth_In; lia|]. apply Hsorted. lia. }
    repeat (split; [solve [auto; lia] |]). auto. }
  unfold fr_fields, fr_wand, jtop. fold i.
  cancel.
  apply allp_right; intro pos'. apply allp_right; intro t'.
  apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros [Hp' [Ht' Hall']].
  rewrite <- wand_sepcon_adjoint.
  unfold vmw, vm_state.
  Exists (upd_Znth i frs (cl, (vint pos', stack_slot gv (Znth i js)))) gl st ini os.
  vm_unf.
  rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
  rewrite <- (focus_elem_upd Ews tFrame 64 i frs) by auto.
  change (field_address (tarray tFrame 64) [ArraySubsc i] (field_address tVM (DOT _frames) (gv _vm)))
    with (fptr gv js).
  unfold_data_at (data_at Ews tFrame _ (fptr gv js)).
  entailer!.
  split; [rewrite upd_Znth_Zlength; lia|].
  intros a Ha. destruct (Z.eq_dec a (Zlength js - 1)) as [->|Hne].
  - rewrite upd_Znth_same by lia. unfold frame_in. split; auto. split; auto. exists pos'; split; auto.
  - rewrite upd_Znth_diff by lia. auto.
  - unfold fr_fields, jtop. cancel.
Qed.

Definition vals_at (vcap : Z) (vals : list (reptype tValue)) (varr : val) : mpred :=
  if zeq vcap 0 then emp
  else data_at Ews (tarray tValue vcap) (vals ++ Zrepeat (default_val tValue) (vcap - Zlength vals)) varr.

Definition fn_code (fn : val) (bs : list Z) (cap : Z) (code : val) (vals : list (reptype tValue))
    (vcap : Z) (varr : val) : mpred :=
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn *
  field_at Ews tFunction (DOT _chunk DOT _code) code fn *
  code_at Ews cap bs code *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) fn *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn *
  vals_at vcap vals varr.

Lemma vw_fn : forall gv U fn nx,
  node gv U fn 3 nx |-- EX bs : list Z, EX cap : Z, EX code : val,
    EX vals : list (reptype tValue), EX vcap : Z, EX varr : val,
    !! (Zlength bs <= cap <= Int.max_signed /\ Forall (fun x => 0 <= x <= Byte.max_unsigned) bs /\
        Zlength vals <= vcap <= Int.max_signed /\ (0 < Zlength vals -> isptr varr) /\
        Forall (value_in U) vals) &&
    (fn_code fn bs cap code vals vcap varr * (fn_code fn bs cap code vals vcap varr -* node gv U fn 3 nx)).
Proof.
  intros. unfold node at 1. cbn [obj_body].
  Intros ar uc nm bs ls cap code lines vals vcap varr. unfold fun_body at 1. Intros.
  unfold chunk_heap at 1. Intros. unfold varray_heap at 1. Intros.
  assert_PROP (0 < Zlength vals -> isptr varr) as Hv.
  { destruct (zeq vcap 0); entailer!; try lia. }
  Exists bs cap code vals vcap varr.
  apply andp_right; [apply prop_right; repeat (split; [solve [auto; lia] |]); auto |].
  unfold fn_code, chunk_val, varray_val, vals_at, code_at, code_cells.
  unfold_field_at (field_at _ _ (DOT _chunk) _ fn).
  unfold_field_at (field_at _ _ (DOT _chunk DOT _constants) _ fn).
  destruct (zeq cap 0); destruct (zeq vcap 0); Intros; cancel;
  rewrite <- wand_sepcon_adjoint;
  unfold node; cbn [obj_body]; Exists ar uc nm bs ls cap code lines vals vcap varr;
  unfold fun_body, chunk_heap, varray_heap, chunk_val, varray_val;
  unfold_field_at (field_at _ _ (DOT _chunk) _ fn);
  unfold_field_at (field_at _ _ (DOT _chunk DOT _constants) _ fn);
  rewrite ?if_true by auto; rewrite ?if_false by auto; entailer!.
  all: rewrite if_true by reflexivity; auto.
Qed.

Lemma vals_cell : forall vcap vals varr i, 0 <= i < Zlength vals -> Zlength vals <= vcap ->
  vals_at vcap vals varr |--
    data_at Ews tValue (Znth i vals) (offset_val (sizeof tValue * i) varr) *
    (data_at Ews tValue (Znth i vals) (offset_val (sizeof tValue * i) varr) -* vals_at vcap vals varr).
Proof.
  intros. unfold vals_at. rewrite if_false by lia.
  assert_PROP (field_compatible (tarray tValue vcap) [] varr) as FC by entailer!.
  set (al := vals ++ _).
  assert (Hl : Zlength al = vcap) by (subst al; rewrite Zlength_app, Zlength_Zrepeat; lia).
  assert (Ei : Znth i al = Znth i vals) by (subst al; rewrite app_Znth1; auto; lia).
  rewrite (focus_elem Ews tValue vcap i al varr) by (auto; lia).
  rewrite Ei.
  assert (Ea : field_address (tarray tValue vcap) [ArraySubsc i] varr = offset_val (sizeof tValue * i) varr).
  { rewrite field_address_offset by auto with field_compatible. simpl. f_equal. }
  rewrite Ea. cancel.
  rewrite <- wand_sepcon_adjoint. cancel.
Qed.

Lemma vw_fc : forall gv U L js t stk,
  vmw gv U L js t stk |--
  !! (field_compatible tVM [] (gv _vm) /\ Zlength js <= 64) &&
  (field_at Ews tVM (DOT _frameCount) (vint (Zlength js)) (gv _vm) *
   (field_at Ews tVM (DOT _frameCount) (vint (Zlength js)) (gv _vm) -* vmw gv U L js t stk)).
Proof.
  intros. unfold vmw, vm_state. Intros frs gl st ini os.
  apply andp_right. { entailer!. }
  vm_unf. cancel.
  rewrite <- wand_sepcon_adjoint.
  Exists frs gl st ini os. vm_unf. entailer!.
Qed.

Lemma fptr_eq : forall gv js, field_compatible tVM [] (gv _vm) -> 1 <= Zlength js <= 64 ->
  force_val (sem_binary_operation' Oadd (tarray tFrame 64) tint (eval_field tVM _frames (gv _vm))
     (eval_binop Osub tint tint (vint (Zlength js)) (vint 1))) = fptr gv js.
Proof.
  intros gv js FC Hn. unfold fptr.
  assert (F1 : field_compatible tVM (DOT _frames) (gv _vm)).
  { rewrite field_compatible_cons. simpl. split; auto. left; reflexivity. }
  assert (F3 : field_compatible (tarray tFrame 64) [ArraySubsc (Zlength js - 1)]
                 (field_address tVM (DOT _frames) (gv _vm))).
  { rewrite field_compatible_cons. simpl. split; [lia|].
    pose proof F1 as F2. apply field_compatible_nested_field in F2.
    rewrite field_address_offset by exact F1. exact F2. }
  rewrite (field_address_offset (tarray tFrame 64)) by exact F3.
  rewrite field_address_offset by exact F1.
  destruct FC as [Hp _]. destruct (gv _vm); try contradiction.
  simpl. unfold sem_add_ptr_int. simpl. f_equal.
  rewrite !ptrofs_of_ints_unfold.
  rewrite sub_repr. rewrite Int.signed_repr by rep_lia.
  rewrite !Ptrofs.add_assoc. f_equal.
  rewrite ptrofs_mul_repr. f_equal.
Qed.

Lemma vw_frc : forall gv U js t stk, js <> [] ->
  vmw gv U [] js t stk |-- EX cl : val, EX pos : Z, EX f : val,
   !! (In (cl, 2) U /\ In (f, 3) U /\ cl <> f /\ 0 <= pos <= Int.max_signed /\
       isptr (stack_slot gv t) /\
       0 <= jtop js <= t /\ 0 <= t <= 16384 /\ Forall (fun j => 0 <= j <= jtop js) js /\
       U_ok U /\ Zlength stk = 16384 /\ Forall (value_in U) stk) &&
   (fr_fields gv js cl pos t * field_at Ews tClosure (DOT _function) f cl *
    (field_at Ews tClosure (DOT _function) f cl -* node gv U cl 2 (next_of cl U)) *
    node gv U f 3 (next_of f U) * fr_wand gv U [f; cl] js stk cl).
Proof.
  intros gv U js t stk Hjs.
  unfold vmw, vm_state. Intros frs gl st ini os.
  assert (Hn : 1 <= Zlength js <= 64).
  { destruct js; [congruence|]. rewrite Zlength_cons in *. pose proof (Zlength_nonneg js). lia. }
  set (i := Zlength js - 1) in *.
  assert (Hi2 : i = Zlength js - 1) by reflexivity.
  assert (Hi : 0 <= i < 64) by lia.
  match goal with H: forall a, 0 <= a < Zlength js -> frame_in _ _ _ _ |- _ =>
    pose proof (H i ltac:(lia)) as Hfi end.
  destruct (Znth i frs) as [cl [ip sl]] eqn:Efr.
  destruct Hfi as [Hcl [[pos [Eip Hpos]] Esl]]. subst ip sl. change val in cl.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert (HU : U_ok U) by auto.
  assert (HL0 : lent_ok U []) by auto.
  assert (Hcl' : ~ In cl ([] ++ map fst os)).
  { eapply vh_not_lent with (k := 2); eauto; try lia; auto. }
  rewrite (vh_lend gv U ([] ++ map fst os) cl 2) by auto.
  sep_apply (vh_node2_fun gv U cl (next_of cl U)). Intros f.
  assert (Hf : ~ In f (cl :: [] ++ map fst os)).
  { intros [E|E]; [ eapply (vh_kind_ne U f 3 cl 2); eauto; lia |].
    revert E. eapply vh_not_lent with (k := 3); eauto; try lia; auto. }
  assert (Hclf : cl <> f) by (intro E; apply Hf; left; auto).
  rewrite (vh_lend gv U (cl :: [] ++ map fst os) f 3) by auto.
  assert_PROP (field_compatible tVM [] (gv _vm)) as FC by entailer!.
  vm_unf.
  rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
  assert_PROP (field_compatible (tarray tFrame 64) [] (field_address tVM (DOT _frames) (gv _vm))) as FCa.
  { entailer!. }
  assert (Hlf : Zlength frs = 64) by auto.
  rewrite (focus_elem Ews tFrame 64 i frs) by auto.
  rewrite Efr.
  change (field_address (tarray tFrame 64) [ArraySubsc i] (field_address tVM (DOT _frames) (gv _vm)))
    with (fptr gv js).
  unfold_data_at (data_at Ews tFrame _ (fptr gv js)).
  Exists cl pos f.
  assert (Hst : isptr (stack_slot gv t)) by (apply stack_slot_isptr; auto).
  assert (Hsorted : forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) by auto.
  assert (Hall : Forall (fun j => 0 <= j <= t) js) by auto.
  assert (Hj : 0 <= Znth i js <= t).
  { rewrite Forall_forall in Hall. apply Hall. apply Znth_In. lia. }
  apply andp_right.
  { apply prop_right. unfold jtop. fold i.
    assert (Hfa : Forall (fun j => 0 <= j <= Znth i js) js).
    { rewrite Forall_forall. intros x Hx. apply In_Znth in Hx. destruct Hx as [a [Ha Ex]]. subst x.
      split; [rewrite Forall_forall in Hall; apply Hall; apply Znth_In; lia|]. apply Hsorted. lia. }
    repeat (split; [solve [auto; lia] |]). auto. }
  unfold fr_fields, fr_wand, jtop. fold i.
  cancel.
  apply allp_right; intro pos'. apply allp_right; intro t'.
  apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros [Hp' [Ht' Hall']].
  rewrite <- wand_sepcon_adjoint.
  unfold vmw, vm_state.
  Exists (upd_Znth i frs (cl, (vint pos', stack_slot gv (Znth i js)))) gl st ini os.
  vm_unf.
  rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
  rewrite <- (focus_elem_upd Ews tFrame 64 i frs) by auto.
  change (field_address (tarray tFrame 64) [ArraySubsc i] (field_address tVM (DOT _frames) (gv _vm)))
    with (fptr gv js).
  unfold_data_at (data_at Ews tFrame _ (fptr gv js)).
  change ([f; cl] ++ map fst os) with (f :: cl :: [] ++ map fst os).
  entailer!.
  - split; [rewrite upd_Znth_Zlength; lia|].
    split.
    + intros a Ha. destruct (Z.eq_dec a (Zlength js - 1)) as [->|Hne].
      * rewrite upd_Znth_same by lia. unfold frame_in. split; auto. split; auto. exists pos'; split; auto.
      * rewrite upd_Znth_diff by lia. auto.
    + split.
      * split; [constructor; [simpl; intros [E|[]]; auto | constructor; [intros []|constructor]] |].
        constructor; [exists 3; split; [lia|auto] | constructor; [exists 2; split; [lia|auto] | constructor]].
      * constructor; [intro E; apply Hf; right; auto | constructor; [intro E; apply Hcl'; auto | constructor]].
  - unfold fr_fields, jtop. cancel.
Qed.

Lemma vw_restore : forall gv U js t stk cl pos f,
  In (cl, 2) U -> In (f, 3) U -> 0 <= pos <= Int.max_signed -> 0 <= t <= 16384 ->
  Forall (fun j => 0 <= j <= t) js ->
  fr_fields gv js cl pos t * field_at Ews tClosure (DOT _function) f cl *
  (field_at Ews tClosure (DOT _function) f cl -* node gv U cl 2 (next_of cl U)) *
  node gv U f 3 (next_of f U) * fr_wand gv U [f; cl] js stk cl |-- vmw gv U [] js t stk.
Proof.
  intros.
  sep_apply (fr_wand_close gv U [f; cl] js stk cl pos t); auto.
  sep_apply (modus_ponens_wand (field_at Ews tClosure (DOT _function) f cl) (node gv U cl 2 (next_of cl U))).
  sep_apply (vmw_unlend gv U [cl] js t stk f 3); auto.
  sep_apply (vmw_unlend gv U [] js t stk cl 2); auto.
Qed.

Definition fc_rest (gv : globals) (js : list Z) (t : Z) (f : val) (vals : list (reptype tValue))
    (vcap : Z) (varr : val) : mpred :=
  field_at Ews tFrame (DOT _slots) (stack_slot gv (jtop js)) (fptr gv js) *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) f *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr f *
  vals_at vcap vals varr.

Lemma fc_join : forall gv js cl pos t f bs cap code vals vcap varr,
  fr_fields gv js cl pos t * field_at Ews tClosure (DOT _function) f cl *
  fn_code f bs cap code vals vcap varr =
  frame_code (fptr gv js) cl f pos bs cap code Ews * fc_rest gv js t f vals vcap varr.
Proof. intros. unfold fr_fields, fn_code, frame_code, fc_rest. apply pred_ext; cancel. Qed.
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
