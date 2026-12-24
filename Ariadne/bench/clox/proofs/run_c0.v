(* body_run, OP_CONSTANT: push of a constant of the frame's function, the
   function lent out of the VM (push_res lq = Some (f, 3): the cell and the
   wand back to the function's node) *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma push_src_lent : forall gv stk sh vp v U q k,
  push_src gv stk sh vp v None (push_res gv U sh vp v None (Some (q, k))).
Proof.
  intros. unfold push_src, push_res. cancel.
  rewrite <- wand_sepcon_adjoint. cancel.
Qed.

Lemma push_frame_lent : forall gv U q k js t stk sh vp v, In (q, k) U ->
  push_frame gv U [q] [] js t stk (push_res gv U sh vp v None (Some (q, k))).
Proof.
  intros. unfold push_frame, push_res.
  sep_apply (modus_ponens_wand (data_at sh tValue v vp) (node gv U q k (next_of q U))).
  sep_apply (vmw_unlend gv U [] js t stk q k H). cancel.
Qed.

Lemma NoDup_swap2 {A} (a b : A) : NoDup [a; b] -> NoDup [b; a].
Proof.
  intros H. apply NoDup_cons_iff in H as [H1 _].
  constructor; [simpl; intros [E|[]]; apply H1; left; congruence | constructor; [intros [] | constructor]].
Qed.

Lemma Forall_swap2 {A} (P : A -> Prop) a b : Forall P [a; b] -> Forall P [b; a].
Proof. intros H. rewrite Forall_forall in *. intros x Hx. apply H. simpl in *. tauto. Qed.

Lemma vmw_swap : forall gv U a b js t stk, vmw gv U [a; b] js t stk |-- vmw gv U [b; a] js t stk.
Proof.
  intros. unfold vmw, vm_state. Intros frs gl st ini os.
  assert (HL : lent_ok U [b; a]).
  { match goal with H : lent_ok U [a; b] |- _ => destruct H as [Hnd Hk] end.
    split; [apply NoDup_swap2; auto | apply Forall_swap2; auto]. }
  assert (HF : Forall (fun q => ~ In q (map fst os)) [b; a]).
  { apply Forall_swap2. auto. }
  Exists frs gl st ini os.
  rewrite (vh_objlist_perm gv U ([a; b] ++ map fst os) ([b; a] ++ map fst os) U)
    by (intro; simpl; tauto).
  entailer!.
Qed.

Lemma vw_restore_f : forall gv U js t stk cl pos f,
  In (cl, 2) U -> 0 <= pos <= Int.max_signed -> 0 <= t <= 16384 ->
  Forall (fun j => 0 <= j <= t) js ->
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) * field_at Ews tFrame (DOT _ip) (vint pos) (fptr gv js) *
  field_at Ews tFrame (DOT _slots) (stack_slot gv (jtop js)) (fptr gv js) *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
  field_at Ews tClosure (DOT _function) f cl *
  (field_at Ews tClosure (DOT _function) f cl -* node gv U cl 2 (next_of cl U)) *
  fr_wand gv U [f; cl] js stk cl |-- vmw gv U [f] js t stk.
Proof.
  intros.
  sep_apply (fr_close' gv U [f; cl] js stk cl pos t); auto.
  sep_apply (modus_ponens_wand (field_at Ews tClosure (DOT _function) f cl) (node gv U cl 2 (next_of cl U))).
  sep_apply (vmw_swap gv U f cl js t stk).
  sep_apply (vmw_unlend gv U [f] js t stk cl 2); auto.
Qed.

Lemma fn_cell : forall f bs cap code vals vcap varr N i, 0 <= i < Zlength vals -> Zlength vals <= vcap ->
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) f *
  field_at Ews tFunction (DOT _chunk DOT _code) code f *
  code_at Ews cap bs code *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) f *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr f *
  vals_at vcap vals varr * (fn_code f bs cap code vals vcap varr -* N) |--
  data_at Ews tValue (Znth i vals) (offset_val (sizeof tValue * i) varr) *
  (data_at Ews tValue (Znth i vals) (offset_val (sizeof tValue * i) varr) -* N).
Proof.
  intros.
  sep_apply (vals_cell vcap vals varr i); auto.
  set (c := data_at Ews tValue (Znth i vals) (offset_val (sizeof tValue * i) varr)).
  eapply derives_trans with (c * ((c -* vals_at vcap vals varr) *
     (@field_at CompSpecs Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) f *
      @field_at CompSpecs Ews tFunction (DOT _chunk DOT _code) code f *
      code_at Ews cap bs code *
      @field_at CompSpecs Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) f *
      @field_at CompSpecs Ews tFunction (DOT _chunk DOT _constants DOT _values) varr f) *
     (fn_code f bs cap code vals vcap varr -* N))).
  { cancel. }
  apply sepcon_derives; [apply derives_refl|].
  rewrite <- wand_sepcon_adjoint.
  sep_apply (modus_ponens_wand c (vals_at vcap vals varr)).
  eapply derives_trans; [| apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr) N)].
  unfold fn_code. cancel.
Qed.

(* the read of the constant failed: the frame closed, runtime error *)
Ltac c0_fail gv U1 js1 t1 stk1 cl p f bs cap code vals vcap varr v_value :=
  unfold frame_code; repeat flatten_sepcon_in_SEP;
  sep_apply (fc_close_u gv U1 js1 t1 stk1 cl p f bs cap code vals vcap varr); auto; try rep_lia;
  forward_if; [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ].

Lemma case_0 : run_case 0.
Proof.
  case_start.
  apply -> seq_assoc.
  rb_open gv U1 js1 t1 stk1 Hne cl pos f bs cap code vals vcap varr.
  unfold fc_rest. repeat flatten_sepcon_in_SEP.
  destruct (pos <? Zlength bs) eqn:Eb.
  2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
       forward_call (fptr gv js1, v_constant, cl, f, code, pos, cap, bs, Ews, Tsh, Zlength vals, varr).
       { unfold code_ok. repeat split; auto with share; try rep_lia. }
       rewrite Eb. cbn [andb].
       c0_fail gv U1 js1 t1 stk1 cl pos f bs cap code vals vcap varr v_value. }
  destruct (Znth pos bs <? Zlength vals) eqn:Ev.
  2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
       forward_call (fptr gv js1, v_constant, cl, f, code, pos, cap, bs, Ews, Tsh, Zlength vals, varr).
       { unfold code_ok. repeat split; auto with share; try rep_lia. }
       rewrite Eb, Ev. cbn [andb].
       apply Z.ltb_lt in Eb.
       c0_fail gv U1 js1 t1 stk1 cl (pos + 1) f bs cap code vals vcap varr v_value. }
  eapply semax_dw.
  { forward_call (fptr gv js1, v_constant, cl, f, code, pos, cap, bs, Ews, Tsh, Zlength vals, varr).
    { unfold code_ok. repeat split; auto with share; try rep_lia. }
    rewrite Eb, Ev. cbn [andb].
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]. }
  apply Z.ltb_lt in Eb. apply Z.ltb_lt in Ev.
  assert (Hsl := byte_range bs pos ltac:(assumption) ltac:(lia)).
  set (i := Znth pos bs) in *.
  assert (Hvi : value_in U1 (Znth i vals)).
  { match goal with H : Forall (value_in U1) vals |- _ =>
      rewrite Forall_forall in H; apply H, Znth_In; lia end. }
  unfold frame_code. repeat flatten_sepcon_in_SEP.
  sep_apply (fn_cell f bs cap code vals vcap varr (node gv U1 f 3 (next_of f U1)) i); auto; try lia.
  sep_apply (vw_restore_f gv U1 js1 t1 stk1 cl (pos + 1) f); auto; try rep_lia.
  forward.
  ni_pre.
  forward_call (gv, U1, [f], js1, t1, stk1, offset_val (sizeof tValue * i) varr, Ews,
                Znth i vals, @None Z, Some (f, 3), @nil val, false).
  { unfold push_res. cancel. }
  { repeat match goal with |- _ /\ _ => split end;
    try apply push_src_lent; try apply push_frame_lent; try (right; reflexivity);
    try (let Hni := fresh in intro Hni; discriminate Hni);
    auto with share. }
  Intros. ni_post.
  unfold push_post.
  sep_apply (vmw_unlend gv U1 [] js1 (t1 + 1) (upd_Znth t1 stk1 (Znth i vals)) f 3); auto.
  forward.
  fin_inv U1 js1 (t1 + 1) (upd_Znth t1 stk1 (Znth i vals)).
  all: try (apply Forall_upd_Znth; auto).
Qed.
