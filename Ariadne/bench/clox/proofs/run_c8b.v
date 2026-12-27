(* body_run, OP_RETURN *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* the top frame popped: frameCount and the top frame's slots out of vmw;
   back with frameCount one less, the frames below *)
Lemma vmw_ret : forall gv U js j t stk,
  vmw gv U [] (js ++ [j]) t stk |--
  !! (field_compatible tVM [] (gv _vm) /\ Zlength js < 64 /\
      Forall (fun x => 0 <= x <= j) js /\ 0 <= j <= t) &&
  (field_at Ews tVM (DOT _frameCount) (vint (Zlength (js ++ [j]))) (gv _vm) *
   field_at Ews tFrame (DOT _slots) (stack_slot gv j) (fptr gv (js ++ [j])) *
   (field_at Ews tVM (DOT _frameCount) (vint (Zlength js)) (gv _vm) *
    field_at Ews tFrame (DOT _slots) (stack_slot gv j) (fptr gv (js ++ [j])) -*
    vmw gv U [] js t stk)).
Proof.
  intros gv U js j t stk.
  unfold vmw, vm_state. Intros frs gl st ini os.
  assert (Ln : Zlength (js ++ [j]) = Zlength js + 1).
  { rewrite Zlength_app. reflexivity. }
  pose proof (Zlength_nonneg js) as Hn0.
  set (i := Zlength js) in *.
  assert (Hi : 0 <= i < 64) by lia.
  match goal with H: forall a, 0 <= a < Zlength (js ++ [j]) -> frame_in _ _ _ _ |- _ =>
    pose proof (H i ltac:(lia)) as Hfi end.
  assert (Ej : Znth i (js ++ [j]) = j).
  { rewrite Znth_app2 by lia. replace (i - Zlength js) with 0 by lia. reflexivity. }
  rewrite Ej in Hfi.
  destruct (Znth i frs) as [cl [ip sl]] eqn:Efr.
  destruct Hfi as [Hcl [[pos [Eip Hpos]] Esl]]. subst ip sl. change val in cl.
  assert_PROP (field_compatible tVM [] (gv _vm)) as FC by entailer!.
  assert (Hsorted : forall a b, 0 <= a <= b /\ b < Zlength (js ++ [j]) ->
                    Znth a (js ++ [j]) <= Znth b (js ++ [j])) by auto.
  assert (Hall : Forall (fun x => 0 <= x <= t) (js ++ [j])) by auto.
  assert (Hfin : forall a, 0 <= a < Zlength (js ++ [j]) -> frame_in gv U (Znth a frs) (Znth a (js ++ [j]))) by auto.
  apply Forall_app in Hall. destruct Hall as [Hall1 Hall2].
  inversion Hall2 as [|? ? Hjt]; subst.
  assert (Hfa : Forall (fun x => 0 <= x <= j) js).
  { rewrite Forall_forall. intros x Hx. apply In_Znth in Hx. destruct Hx as [a [Ha Ex]]. subst x.
    split; [rewrite Forall_forall in Hall1; apply Hall1; apply Znth_In; lia|].
    rewrite <- Ej. rewrite <- (Znth_app1 _ _ js [j] a) by lia. apply Hsorted. lia. }
  assert (Ef : fptr gv (js ++ [j]) =
    field_address (tarray tFrame 64) [ArraySubsc i] (field_address tVM (DOT _frames) (gv _vm))).
  { unfold fptr. rewrite Ln. replace (i + 1 - 1) with i by lia. reflexivity. }
  vm_unf.
  rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
  assert_PROP (field_compatible (tarray tFrame 64) [] (field_address tVM (DOT _frames) (gv _vm))) as FCa.
  { entailer!. }
  assert (Hlf : Zlength frs = 64) by auto.
  rewrite (focus_elem Ews tFrame 64 i frs) by auto.
  rewrite Efr. rewrite <- Ef.
  unfold_data_at (data_at Ews tFrame _ (fptr gv (js ++ [j]))).
  apply andp_right.
  { apply prop_right. split; [exact FC|]. split; [lia|]. split; [exact Hfa|]. lia. }
  cancel.
  rewrite <- wand_sepcon_adjoint.
  Exists frs gl st ini os.
  vm_unf.
  rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
  rewrite (focus_elem Ews tFrame 64 i frs) by auto.
  rewrite Efr. rewrite <- Ef.
  unfold_data_at (data_at Ews tFrame _ (fptr gv (js ++ [j]))).
  entailer!.
  repeat split; try lia.
  - intros a Ha. rewrite <- (Znth_app1 _ _ js [j] a) by lia. apply Hfin. lia.
  - intros a b Hab. rewrite <- (Znth_app1 _ _ js [j] a) by lia.
    rewrite <- (Znth_app1 _ _ js [j] b) by lia. apply Hsorted. lia.
Qed.

(* OP_RETURN: the result copied to value, the frame's upvalues closed, the
   frame popped; the last frame: INTERPRET_OK, else the result pushed at
   the popped frame's slots *)
Lemma case_33 : run_case 33.
Proof.
  case_start.
  apply -> seq_assoc.
  destruct (Z.leb 2 (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  need_ok gv U1 js1 t1 stk1 Hne.
  assert_PROP (Forall (fun j => 0 <= j <= jtop js1) js1) as Hjj.
  { sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl' pos' f'. entailer!. }
  assert (Hv : value_in U1 (Znth (t1 - 1) stk1))
    by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  assert (Hok : value_ok (Znth (t1 - 1) stk1)) by (apply vh_value_in_ok with U1; auto).
  (* copyValue(&value, pop()) *)
  pop_tac gv U1 js1 t1 stk1.
  cell_out gv U1 js1 (t1 - 1) stk1 (t1 - 1).
  forward_call (Ews, v_value, stack_slot gv (t1 - 1), Znth (t1 - 1) stk1, false).
  all: try solve [cancel].
  all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; intro Hx; discriminate Hx].
  cbv iota.
  cell_in.
  (* closeUpvalues(frame->slots) *)
  clear_isptr0. sep_apply (vw_fr0 gv U1 [] js1 (t1 - 1) stk1 Hne). Intros cl' pos'.
  unfold fr_fields. repeat flatten_sepcon_in_SEP.
  forward.
  sep_apply (fr_close' gv U1 [] js1 stk1 cl' pos' (t1 - 1)); auto; try lia; try fa_le.
  forward_call (gv, U1, @nil val, js1, t1 - 1, stk1, jtop js1).
  (* vm.frameCount-- *)
  destruct (exists_last Hne) as (js' & j & Ejs).
  subst js1.
  assert (Ejt : jtop (js' ++ [j]) = j).
  { unfold jtop. rewrite Zlength_app, Zlength_cons, Zlength_nil.
    pose proof (Zlength_nonneg js').
    rewrite Znth_app2 by lia. replace (Zlength js' + Z.succ 0 - 1 - Zlength js') with 0 by lia.
    reflexivity. }
  rewrite Ejt in *.
  sep_apply (vmw_ret gv U1 js' j (t1 - 1) stk1). Intros.
  replace (Zlength (js' ++ [j])) with (Zlength js' + 1) by (rewrite Zlength_app; reflexivity).
  forward. forward.
  try rewrite sub_repr. try replace (Zlength js' + 1 - 1) with (Zlength js') by lia.
  forward.
  pose proof (Zlength_nonneg js') as Hjs0.
  destruct js' as [| x r].
  - (* the last frame: pop(); return INTERPRET_OK *)
    rewrite ?Zlength_nil in *.
    forward_if; [ | first [ bad_br | match goal with H : ?x <> ?x |- _ => exfalso; apply H; reflexivity end ] ].
    match goal with |- context [?A -* vmw ?a ?b ?c ?d ?e ?f] =>
      sep_apply (modus_ponens_wand A (vmw a b c d e f)) end.
    sep_apply (vmw_top gv U1 [] [] (t1 - 1) stk1 (t1 - 2) ltac:(lia) (Forall_nil _)). Intros.
    forward_call (gv, stack_slot gv (t1 - 1)).
    rewrite pop_slot. replace (t1 - 1 - 1) with (t1 - 2) by lia.
    top_in.
    sep_apply (data_at_data_at_ Ews tValue (Znth (t1 - 1) stk1) v_value).
    sep_apply (data_at__Tsh_join tValue v_value).
    forward.
    Exists 0 U1 (t1 - 2) stk1. entailer!.
  - forward_if.
    { exfalso. rewrite Zlength_cons in *. pose proof (Zlength_nonneg r).
      first [ lia
            | match goal with H : Int.repr _ = Int.repr _ |- _ =>
                apply repr_inj_signed in H; [lia | rep_lia | rep_lia] end
            | match goal with H : Vint (Int.repr _) = Vint (Int.repr _) |- _ =>
                apply Vint_inj, repr_inj_signed in H; [lia | rep_lia | rep_lia] end
            | match goal with H : Int.eq _ _ = true |- _ =>
                apply int_eq_e in H; apply repr_inj_signed in H; [lia | rep_lia | rep_lia] end ]. }
    forward.
    match goal with |- context [?A -* vmw ?a ?b ?c ?d ?e ?f] =>
      sep_apply (modus_ponens_wand A (vmw a b c d e f)) end.
    top_out' gv U1 (x :: r) (t1 - 1) stk1 j.
    forward. top_in.
    push_value gv U1 (x :: r) j stk1 v_value (Znth (t1 - 1) stk1).
    sep_apply (vw_fc gv U1 [] (x :: r) (j + 1) (upd_Znth j stk1 (Znth (t1 - 1) stk1))). Intros.
    forward. forward.
    rewrite fptr_eq by (auto; rewrite Zlength_cons in *; lia).
    match goal with |- context [?A -* vmw ?a ?b ?c ?d ?e ?f] =>
      sep_apply (modus_ponens_wand A (vmw a b c d e f)) end.
    forward.
    Exists U1 (x :: r) (j + 1) (upd_Znth j stk1 (Znth (t1 - 1) stk1)).
    to_blank_all. entailer!.
Qed.
