(* Work in progress on body_run (NOT listed in proof_files.txt; compiles,
   about 13 minutes): views of the VM for the top call frame.
   - vw_frc : vmw U [] js t stk  gives the top frame's fields (fr_fields: closure, ip,
     slots, vm.stackTop), the closure's `function` field and the function's
     node lent out, and a wand (fr_wand) back to vmw for any new ip / stack top.
   - vw_fn  : a function node gives its chunk fields and code (fn_code).
   - fc_join: fr_fields * closure.function * fn_code = frame_code * fc_rest,
     the form readByte/readShort/readConstant want.
   - vw_restore: puts everything back into vmw U [] js t stk.
   - fptr_eq: the value of `&vm.frames[vm.frameCount - 1]` is fptr gv js.
   The proof attempt itself is in run_body.v. *)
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

