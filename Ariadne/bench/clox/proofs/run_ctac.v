(* helpers shared by the case lemmas of body_run (run_c3.v ...) *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

(* do { s } while (0); break; ... : s ends where the break of the switch
   starts *)
Lemma dw_break {cs : compspecs} {Espec : OracleKind} : forall Delta (P : environ -> mpred) s c R,
  semax Delta P s (loop1_ret_assert (RA_break R) (overridePost (RA_break R) R)) ->
  semax Delta P (Ssequence (Sloop s Sbreak) (Ssequence Sbreak c)) R.
Proof.
  intros. eapply semax_dw; [exact H|].
  apply semax_seq with (Q := FF).
  - replace (RA_break R) with (RA_break (overridePost FF R)) by (destruct R; reflexivity).
    apply semax_break.
  - apply semax_ff.
Qed.

Definition lit_s (id : ident) : list byte :=
  match find (fun p => Pos.eqb (fst p) id) lit_table with Some p => snd p | None => nil end.

Lemma lit_s_ok : forall gv id, In id (map fst lit_table) -> is_lit gv (gv id) (lit_s id).
Proof.
  intros gv id Hin. exists id. split; [|reflexivity].
  unfold lit_s. destruct (find (fun p => Pos.eqb (fst p) id) lit_table) as [p|] eqn:E.
  - pose proof (find_some _ _ E) as [Hp Hq]. apply Pos.eqb_eq in Hq.
    destruct p as [i s]. simpl in *. subst i. exact Hp.
  - exfalso. apply in_map_iff in Hin. destruct Hin as [[i s] [Ei Hi]]. simpl in Ei. subst i.
    pose proof (find_none _ _ E _ Hi) as Hn. simpl in Hn. rewrite Pos.eqb_refl in Hn. discriminate.
Qed.

Ltac lit_ok := apply lit_s_ok; vm_compute; repeat (first [left; reflexivity | right]).

(* runtimeError(literal id); return INTERPRET_RUNTIME_ERROR *)
Ltac rt_lit gv U1 js1 t1 stk1 id vv :=
  forward_call (gv, U1, @nil val, js1, t1, stk1, gv id, lit_s id);
  [ try (split; [lit_ok | right; reflexivity]) | ];
  try sep_apply (data_at_data_at_ Ews tValue _ vv);
  sep_apply (data_at__Tsh_join tValue vv);
  forward;
  Exists 2 U1 0 stk1; entailer!.

Lemma peek_slot : forall gv t d,
  offset_val (- (1 + d) * sizeof tValue) (stack_slot gv t) = stack_slot gv (t - 1 - d).
Proof. intros. unfold stack_slot. rewrite offset_offset_val. f_equal. simpl. lia. Qed.

Lemma pop_slot : forall gv t,
  offset_val (- sizeof tValue) (stack_slot gv t) = stack_slot gv (t - 1).
Proof. intros. unfold stack_slot. rewrite offset_offset_val. f_equal. simpl. lia. Qed.

Lemma jtop_in : forall js t, js <> [] -> Forall (fun j => 0 <= j <= t) js -> 0 <= jtop js <= t.
Proof.
  intros js t Hne H. rewrite Forall_forall in H. apply H. unfold jtop. apply Znth_In.
  destruct js; [congruence|]. rewrite Zlength_cons. pose proof (Zlength_nonneg js). lia.
Qed.

Lemma Forall_le_mono : forall js a b, b <= a -> Forall (fun j => 0 <= j <= b) js ->
  Forall (fun j => 0 <= j <= a) js.
Proof. intros. eapply Forall_impl; [|eassumption]. intros x Hx; simpl in *; lia. Qed.

(* vw_fr with only the facts not already known from case_start *)
Lemma vw_fr0 : forall gv U L js t stk, js <> [] ->
  vmw gv U L js t stk |-- EX cl : val, EX pos : Z,
   !! (In (cl, 2) U /\ 0 <= pos <= Int.max_signed /\ isptr (stack_slot gv t) /\
       0 <= jtop js <= t /\ Forall (fun j => 0 <= j <= jtop js) js) &&
   (fr_fields gv js cl pos t * fr_wand gv U L js stk cl).
Proof.
  intros. sep_apply (vw_fr gv U L js t stk H). Intros cl pos. Exists cl pos. entailer!.
Qed.

Ltac clear_isptr0 := repeat match goal with
  | H : isptr (stack_slot _ _) |- _ => clear H
  | H : 0 <= jtop _ <= _ |- _ => clear H
  | H : Forall (fun j => 0 <= j <= jtop _) _ |- _ => clear H end.

(* a pointer cast to its own type *)
Ltac ecast := match goal with |- eval_cast _ _ ?p = ?p =>
  let Hpp := fresh in assert (Hpp : isptr p) by (apply stack_slot_isptr; auto);
  destruct p; try contradiction; reflexivity end.

Ltac sub_hyp2 Hfc :=
  match goal with H : context [sem_sub_pp tValue (stack_slot ?g ?a) (stack_slot ?g ?b)] |- _ =>
    rewrite ?add_repr in H; sub_hyp Hfc end.

Ltac fwd_side :=entailer!; try (apply isptr_is_pointer_or_null; apply stack_slot_isptr; auto);
  try (simpl; rep_lia); try rep_lia.

(* NEED(n), the check passes (Ec : n <= t1 - jtop js1): the frame view is
   closed again afterwards; facts Hjf : Forall (fun j => 0 <= j <= jtop js1) js1 *)
Ltac need_ok gv U1 js1 t1 stk1 Hne :=
  repeat match goal with |- semax _ _ (Ssequence (Ssequence (Sloop _ _) _) _) _ => apply -> seq_assoc end;
  clear_isptr0; sep_apply (vw_fr0 gv U1 [] js1 t1 stk1 Hne);
  let cl := fresh "cl" in let pos := fresh "pos" in Intros cl pos;
  let Hfc := fresh "Hfc" in
  assert_PROP (field_compatible tVM [] (gv _vm)) as Hfc;
  [ unfold fr_fields; entailer!; auto with field_compatible | ];
  eapply semax_dw;
  [ unfold fr_fields; repeat flatten_sepcon_in_SEP;
    repeat (forward; try solve [fwd_side]);
    forward_if;
    [ entailer!; repeat split; try apply stack_slot_isptr; auto; apply stack_slot_sameblock; auto
    | sub_hyp2 Hfc
    | forward; apply ENTAIL_refl ]
  | sep_apply (fr_close' gv U1 [] js1 stk1 cl pos t1); auto; try lia ].

(* NEED(n) fails: runtime error *)
Ltac need_fail gv U1 js1 t1 stk1 Hne v_value :=
  repeat match goal with |- semax _ _ (Ssequence (Ssequence (Sloop _ _) _) _) _ => apply -> seq_assoc end;
  clear_isptr0; sep_apply (vw_fr0 gv U1 [] js1 t1 stk1 Hne);
  let cl := fresh "cl" in let pos := fresh "pos" in Intros cl pos;
  let Hfc := fresh "Hfc" in
  assert_PROP (field_compatible tVM [] (gv _vm)) as Hfc;
  [ unfold fr_fields; entailer!; auto with field_compatible | ];
  eapply semax_dw with (Q := FF); [| apply semax_ff];
  unfold fr_fields; repeat flatten_sepcon_in_SEP;
  repeat (forward; try solve [fwd_side]);
  forward_if;
  [ entailer!; repeat split; try apply stack_slot_isptr; auto; apply stack_slot_sameblock; auto
  | sep_apply (fr_close' gv U1 [] js1 stk1 cl pos t1); auto;
    rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value
  | sub_hyp2 Hfc ].

(* the if whose both branches fall through: the rest pushed into both *)
Ltac fif := first [ forward_if | (apply semax_if_seq; forward_if) ].

(* Forall (fun j => 0 <= j <= b) js from a hypothesis with a smaller bound *)
Ltac fa_le := match goal with |- Forall (fun j => 0 <= j <= ?a) ?js =>
  match goal with H : Forall (fun j => 0 <= j <= ?b) js |- _ =>
    apply (Forall_le_mono js a b); [lia | exact H] end end.

(* stackTop, out of vmw (the wand back for the stack top t') *)
Ltac top_out' gv U1 js1 t1 stk1 t' :=
  sep_apply (vmw_top gv U1 [] js1 t1 stk1 t' ltac:(lia) ltac:(fa_le)); Intros.
Ltac top_out gv U1 js1 t1 stk1 := top_out' gv U1 js1 t1 stk1 t1.
Ltac top_in := match goal with |- context [field_at Ews tVM (DOT _stackTop) ?s ?g -* ?V] =>
  sep_apply (modus_ponens_wand (field_at Ews tVM (DOT _stackTop) s g) V) end.

(* a stack cell, out of vmw *)
Ltac cell_out gv U1 js1 t1 stk1 k :=
  sep_apply (vmw_cell gv U1 [] js1 t1 stk1 k ltac:(rep_lia)); Intros.
Ltac cell_in := match goal with |- context [data_at Ews tValue ?v ?p -* ?V] =>
  sep_apply (modus_ponens_wand (data_at Ews tValue v p) V) end.

(* pop(): stackTop from t to t - 1 *)
Ltac pop_tac gv U1 js1 t stk1 :=
  top_out' gv U1 js1 t stk1 (t - 1);
  forward_call (gv, stack_slot gv t);
  rewrite pop_slot;
  top_in.

(* peek(d) *)
Ltac peek_tac gv U1 js1 t stk1 d :=
  top_out gv U1 js1 t stk1;
  forward_call (gv, d, stack_slot gv t);
  rewrite peek_slot;
  top_in.

Ltac to_blank_all := repeat match goal with
  | |- context [data_at Tsh ?ty ?x ?p] => sep_apply (data_at_data_at_ Tsh ty x p)
  | |- context [data_at Ews tValue ?x ?p] => sep_apply (data_at_data_at_ Ews tValue x p) end.

(* back to the loop invariant *)
Ltac fin_inv U1 js1 t stk := Exists U1 js1 t stk; to_blank_all; entailer!.

Ltac push_value gv U1 js1 t stk1 v_value vv :=
  sep_apply (push_res_cell gv U1 Ews v_value vv);
  ni_pre;
  forward_call (gv, U1, @nil val, js1, t, stk1, v_value, Ews, vv, @None Z, @None (val * Z), @nil val, false);
  [ repeat match goal with |- _ /\ _ => split end;
    try apply push_src_cell; try apply push_frame_same; try (right; reflexivity);
    try (let Hni := fresh in intro Hni; discriminate Hni);
    auto with share; try (apply vin_simple; lia) | ];
  Intros; ni_post;
  sep_apply (push_res_cell' gv U1 Ews v_value vv).

Lemma slot_sub_n : forall gv t n, isptr (stack_slot gv t) -> Int.min_signed <= n <= Int.max_signed ->
  force_val (sem_sub_pi tValue Signed (stack_slot gv t) (vint n)) = stack_slot gv (t - n).
Proof.
  intros. rewrite vh_sub_pi by auto. unfold stack_slot. rewrite offset_offset_val.
  f_equal. simpl. lia.
Qed.

Lemma slot_add_u : forall gv t n, isptr (stack_slot gv t) -> 0 <= n <= 255 ->
  force_val (sem_add_ptr_int tValue Unsigned (stack_slot gv t) (vint n)) = stack_slot gv (t + n).
Proof.
  intros gv t n Hp Hn. rewrite <- vh_slot_shift.
  destruct (stack_slot gv t) eqn:E; try contradiction.
  unfold sem_add_ptr_int. simpl.
  change (Ptrofs.of_intu (Int.repr n)) with (Ptrofs.repr (Int.unsigned (Int.repr n))).
  rewrite Int.unsigned_repr by rep_lia.
  rewrite ptrofs_mul_repr. reflexivity.
Qed.

Lemma arg_sub : forall gv t n, isptr (stack_slot gv t) -> Int.min_signed <= n <= Int.max_signed ->
  eval_cast (tptr tValue) (tptr tValue) (eval_binop Osub (tptr tValue) tint (stack_slot gv t) (vint n))
  = stack_slot gv (t - n).
Proof.
  intros. rewrite <- slot_sub_n by auto. destruct (stack_slot gv t) eqn:E; try contradiction.
  reflexivity.
Qed.

Lemma arg_add_u : forall gv t n, isptr (stack_slot gv t) -> 0 <= n <= 255 ->
  eval_cast (tptr tValue) (tptr tValue) (eval_binop Oadd (tptr tValue) tuchar (stack_slot gv t) (vint n))
  = stack_slot gv (t + n).
Proof.
  intros. rewrite <- vh_slot_shift. rewrite <- vh_add_pi by (auto; rep_lia).
  destruct (stack_slot gv t) eqn:E; try contradiction.
  reflexivity.
Qed.

(* the argument of a call: a stack slot computed from another *)
Ltac arg_slot := entailer!; cbn [firstn Datatypes.length typeof]; f_equal;
  first [ apply arg_sub | apply arg_add_u | match goal with |- ?g => idtac "ARG" g; fail end ];
  auto; rep_lia.

Ltac clear_isptr := repeat match goal with
  | H : isptr (stack_slot _ _) |- _ => clear H
  | H : 0 <= jtop _ <= _ |- _ => clear H
  | H : Forall (fun j => 0 <= j <= jtop _) _ |- _ => clear H end.

(* two distinct stack cells, the first to be overwritten *)
Lemma vmw_cell2 : forall gv U L js t stk i j v, 0 <= i < 16384 -> 0 <= j < 16384 -> i <> j ->
  value_in U v ->
  vmw gv U L js t stk |--
   data_at Ews tValue (Znth i stk) (stack_slot gv i) * data_at Ews tValue (Znth j stk) (stack_slot gv j) *
   (data_at Ews tValue v (stack_slot gv i) * data_at Ews tValue (Znth j stk) (stack_slot gv j) -*
    vmw gv U L js t (upd_Znth i stk v)).
Proof.
  intros gv U L js t stk i j v Hi Hj Hij Hv.
  unfold vmw, vm_state. Intros frs gl st ini os.
  vm_unf.
  assert (Hl : Zlength stk = 16384) by auto.
  sep_apply (vh_stack_focus2 gv stk i j Hi Hj Hij Hl).
  cancel.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (vh_stack_unfocus2 gv stk i j v).
  Exists frs gl st ini os. vm_unf. entailer!.
  all: repeat match goal with |- _ /\ _ => split end;
    try (rewrite upd_Znth_Zlength; auto; lia); try (apply Forall_upd_Znth; auto).
Qed.

(* READ_BYTE: the frame's code out of vmw *)
Ltac rb_open gv U1 js1 t1 stk1 Hne cl pos f bs cap code vals vcap varr :=
  sep_apply (vw_frc gv U1 js1 t1 stk1 Hne); Intros cl pos f;
  sep_apply (vw_fn gv U1 f (next_of f U1)); Intros bs cap code vals vcap varr;
  sep_apply (derives_refl' _ _ (fc_join gv js1 cl pos t1 f bs cap code vals vcap varr));
  repeat flatten_sepcon_in_SEP.

(* READ_BYTE(b) fails: runtime error *)
Ltac rb_fail gv U1 js1 t1 stk1 vb v_value cl pos f bs cap code vals vcap varr :=
  eapply semax_dw with (Q := FF); [| apply semax_ff];
  forward_call (fptr gv js1, vb, cl, f, code, pos, cap, bs, Ews, Tsh);
  [ unfold code_ok; repeat split; auto with share; try rep_lia | ];
  match goal with E : (pos <? Zlength bs) = false |- _ => try rewrite E end;
  sep_apply (derives_refl' _ _ (eq_sym (fc_join gv js1 cl pos t1 f bs cap code vals vcap varr)));
  sep_apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr) (node gv U1 f 3 (next_of f U1)));
  sep_apply (vw_restore gv U1 js1 t1 stk1 cl pos f); auto; try rep_lia;
  forward_if;
  [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ].

(* READ_BYTE(b) succeeds: the frame back in vmw, b holds Znth pos bs *)
Ltac rb_ok gv U1 js1 t1 stk1 vb cl pos f bs cap code vals vcap varr :=
  match goal with E : pos < Zlength bs |- _ =>
  eapply semax_dw;
  [ forward_call (fptr gv js1, vb, cl, f, code, pos, cap, bs, Ews, Tsh);
    [ unfold code_ok; repeat split; auto with share; try rep_lia | ];
    try rewrite (proj2 (Z.ltb_lt _ _) E);
    sep_apply (derives_refl' _ _ (eq_sym (fc_join gv js1 cl (pos + 1) t1 f bs cap code vals vcap varr)));
    sep_apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr) (node gv U1 f 3 (next_of f U1)));
    sep_apply (vw_restore gv U1 js1 t1 stk1 cl (pos + 1) f); auto; try rep_lia;
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]
  | ] end.

(* the byte read: in 0..255 *)
Lemma byte_range : forall (bs : list Z) pos, Forall (fun x => 0 <= x <= Byte.max_unsigned) bs ->
  0 <= pos < Zlength bs -> 0 <= Znth pos bs <= 255.
Proof. intros. rewrite Forall_forall in H. apply H. apply Znth_In. lia. Qed.

Lemma Hty4' : forall ty, 0 <= ty <= 3 -> ty = 0 \/ ty = 1 \/ ty = 2 \/ ty = 3.
Proof. intros; lia. Qed.

(* BINARY_OP(valueType, op): the result value (ty, b, f) from the operands a, b *)
Ltac binop_proof ty bf ff :=
  match goal with
  | Hne : ?js1 <> [], Hvals : Forall (value_in ?U1) ?stk1 |- semax _ (PROPx _ (LOCALx (_ :: _ :: temp _frame (fptr ?gv _) :: _) (SEPx (vmw _ _ _ _ ?t1 _ :: _)))) _ _ =>
  match goal with |- context [lvar _value tValue ?v_value] =>
  apply -> seq_assoc;
  let Ec := fresh "Ec" in
  destruct (Z.leb 2 (t1 - jtop js1)) eqn:Ec;
  [ | apply Z.leb_gt in Ec;
      eapply semax_dw with (Q := FF); [| apply semax_ff];
      need_fail gv U1 js1 t1 stk1 Hne v_value ];
  apply Z.leb_le in Ec;
  let Hj := fresh "Hj" in
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto);
  let Hv0 := fresh "Hv0" in let Hv1 := fresh "Hv1" in
  assert (Hv0 : value_in U1 (Znth (t1 - 1) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia);
  assert (Hv1 : value_in U1 (Znth (t1 - 2) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia);
  let E0 := fresh "E0" in let E1 := fresh "E1" in
  destruct (Znth (t1 - 1) stk1) as [ty0 [b0 [n0 o0]]] eqn:E0;
  destruct (Znth (t1 - 2) stk1) as [ty1 [b1 [n1 o1]]] eqn:E1;
  destruct Hv0 as [[z0 [-> Hz0]] [Hb0 [Hn0 [Ho0 _]]]];
  destruct Hv1 as [[z1 [-> Hz1]] [Hb1 [Hn1 [Ho1 _]]]];
  destruct n0 as [| | | f0 | |]; try contradiction;
  destruct n1 as [| | | f1 | |]; try contradiction;
  apply dw_break;
  need_ok gv U1 js1 t1 stk1 Hne;
  peek_tac gv U1 js1 t1 stk1 0; replace (t1 - 1 - 0) with (t1 - 1) by lia;
  cell_out gv U1 js1 t1 stk1 (t1 - 1); rewrite E0; forward; cell_in;
  destruct (Z.eq_dec z0 2) as [ -> | Hz0' ];
  [ | fif;
      [ forward; forward_if;
        [ rt_lit gv U1 js1 t1 stk1 ___stringlit_97 v_value | bad_br ]
      | destruct (Hty4' z0 Hz0) as [ -> | [ -> | [ -> | -> ]]]; try lia; bad_br ] ];
  fif; [ bad_br | ];
  peek_tac gv U1 js1 t1 stk1 1; replace (t1 - 1 - 1) with (t1 - 2) by lia;
  cell_out gv U1 js1 t1 stk1 (t1 - 2); rewrite E1; forward; cell_in;
  forward;
  destruct (Z.eq_dec z1 2) as [ -> | Hz1' ];
  [ | forward_if;
      [ rt_lit gv U1 js1 t1 stk1 ___stringlit_97 v_value
      | destruct (Hty4' z1 Hz1) as [ -> | [ -> | [ -> | -> ]]]; try lia; bad_br ] ];
  forward_if; [ bad_br | ];
  pop_tac gv U1 js1 t1 stk1;
  cell_out gv U1 js1 (t1 - 1) stk1 (t1 - 1); rewrite E0; forward; cell_in;
  pop_tac gv U1 js1 (t1 - 1) stk1; replace (t1 - 1 - 1) with (t1 - 2) by lia;
  cell_out gv U1 js1 (t1 - 2) stk1 (t1 - 2); rewrite E1; forward; cell_in;
  let bb := eval cbv beta in (bf f1 f0) in
  let fv := eval cbv beta in (ff f1 f0) in
  forward_call (v_value, ty, bb, fv, nullval);
  [ try solve [entailer!; destruct bb; simpl; auto] .. | ];
  push_value gv U1 js1 (t1 - 2) stk1 v_value
    ((vint ty, (Val.of_bool bb, (Vfloat fv, nullval))) : reptype tValue);
  fin_inv U1 js1 (t1 - 2 + 1) (upd_Znth (t1 - 2) stk1
    ((vint ty, (Val.of_bool bb, (Vfloat fv, nullval))) : reptype tValue))
  end end.
