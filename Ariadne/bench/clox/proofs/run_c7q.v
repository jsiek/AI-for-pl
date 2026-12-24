(* body_run, OP_SET_PROPERTY: the instance at peek(1) (isObjType), the name
   (readString), the instance lent out of the VM and opened to its fields
   table, tableSet with the cell on top, then value = pop(); pop(); push *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
Require Import Clox.run_c3b Clox.run_c3e Clox.run_up Clox.run_name Clox.run_c7i Clox.run_c7p.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* the object list, the allocator and one stack cell out of the VM *)
Lemma vmw_objl_cell : forall gv U L js t stk i, 0 <= i < 16384 ->
  vmw gv U L js t stk |-- EX LL : list val, !! (lent_ok U LL /\ U_ok U) &&
   (objlist_l gv U LL U * mem_mgr gv * data_at Ews tValue (Znth i stk) (stack_slot gv i) *
    (objlist_l gv U LL U * mem_mgr gv * data_at Ews tValue (Znth i stk) (stack_slot gv i) -*
     vmw gv U L js t stk)).
Proof.
  intros gv U L js t stk i Hi. unfold vmw, vm_state. Intros frs gl st ini os.
  assert (Hl : Zlength stk = 16384) by auto.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert_PROP (NoDup (map fst os)) as Hnd.
  { sep_apply (vh_open_nodup gv U os (head_ptr os)). entailer!. }
  assert (HL : lent_ok U (L ++ map fst os)).
  { match goal with H : lent_ok U L |- _ => pose proof H as [HnL HfL] end.
    split.
    - apply nodup_app_L'; auto.
    - apply Forall_app. split; auto.
      rewrite Forall_map. eapply Forall_impl; [|exact Hos].
      intros [u i'] Hu. exists 7. split; [lia | exact Hu]. }
  Exists (L ++ map fst os).
  vm_unf.
  sep_apply (vh_stack_focus gv stk i Hi Hl).
  apply andp_right; [apply prop_right; auto |].
  cancel.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (vh_stack_unfocus gv stk i (Znth i stk)).
  rewrite upd_Znth_triv by (auto; lia).
  Exists frs gl st ini os. vm_unf.
  entailer!.
Qed.

(* OP_SET_PROPERTY *)
Lemma case_13 : run_case 13.
Proof.
  case_start.
  apply -> seq_assoc.
  destruct (Z.leb 2 (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  need_ok gv U1 js1 t1 stk1 Hne.
  assert (Hv0 : value_in U1 (Znth (t1 - 1) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  assert (Hok : value_ok (Znth (t1 - 1) stk1)) by (apply vh_value_in_ok with U1; auto).
  assert (Hv1 : value_in U1 (Znth (t1 - 2) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  destruct (Znth (t1 - 2) stk1) as [ty1 [b1 [n1 o1]]] eqn:E1.
  destruct Hv1 as [[z1 [-> Hz1]] [Hb1 [Hn1 [Ho1 Hk1]]]].
  destruct (kind_of U1 z1 o1 HU1 Hz1 Hk1) as [k1 [Hk1r Hk1']].
  clear Hk1.
  destruct n1 as [| | | f1 | |]; try contradiction.
  (* isObjType(peek(1), OBJ_INSTANCE) *)
  iot gv U1 js1 t1 stk1 1 (t1 - 2) E1 o1 k1 Hk1' z1 b1 f1 4.
  destruct (proj_sumbool (zeq z1 3) && proj_sumbool (zeq k1 4))%bool eqn:S1.
  2: { forward_if; [ rt_lit gv U1 js1 t1 stk1 ___stringlit_99 v_value | bad_br ]. }
  forward_if; [ bad_br | ].
  destruct (zeq z1 3) as [Ez1 | ]; [ | simpl in S1; discriminate].
  destruct (zeq k1 4) as [Ek1 | ]; [ | simpl in S1; discriminate].
  subst z1 k1.
  assert (Hi1 : In (o1, 4) U1) by (apply Hk1'; reflexivity).
  assert (Hp1 : isptr o1) by (eapply vh_U_ptr; eauto).
  (* instance = peek(1)->obj *)
  peek_tac gv U1 js1 t1 stk1 1. replace (t1 - 1 - 1) with (t1 - 2) by lia.
  cell_out gv U1 js1 t1 stk1 (t1 - 2). rewrite E1. forward.
  all: try solve [ptr_side].
  cell_in.
  forward.
  all: try solve [ptr_side].
  (* readString *)
  dw_assoc.
  rs_prefix gv U1 js1 t1 stk1 Hne v_name__4 v_value ov Hov.
  (* tableSet(&instance->fields, name, peek(0)) *)
  peek_tac gv U1 js1 t1 stk1 0. replace (t1 - 1 - 0) with (t1 - 1) by lia.
  forward.
  sep_apply (vmw_lend gv U1 [] js1 t1 stk1 o1 4 Hi1 ltac:(lia) ltac:(lia) ltac:(simpl; tauto)).
  sep_apply (node4_open gv U1 o1 (next_of o1 U1)). Intros kl tcnt tcap tes te.
  sep_apply (vmw_objl_cell gv U1 [o1] js1 t1 stk1 (t1 - 1) ltac:(lia)). Intros LL.
  assert_PROP (field_compatible tInstance (DOT _fields) o1) as Hff by fc_from_fa.
  forward_call (gv, field_address tInstance (DOT _fields) o1, tcnt, tcap, tes, te, ov, U1, LL, Ews,
                stack_slot gv (t1 - 1), Znth (t1 - 1) stk1).
  Intros vret. destruct vret as [[[[b cnt'] cap'] es'] e']. simpl fst in *; simpl snd in *.
  sep_apply (modus_ponens_wand
    (objlist_l gv U1 LL U1 * mem_mgr gv * data_at Ews tValue (Znth (t1 - 1) stk1) (stack_slot gv (t1 - 1)))
    (vmw gv U1 [o1] js1 t1 stk1)).
  match goal with H : table_in U1 cnt' cap' es' |- _ =>
    sep_apply (node4_close gv U1 o1 (next_of o1 U1) kl cnt' cap' es' e' H) end.
  sep_apply (vmw_unlend gv U1 [] js1 t1 stk1 o1 4 Hi1).
  (* copyValue(&value, pop()) *)
  pop_tac gv U1 js1 t1 stk1.
  cell_out gv U1 js1 (t1 - 1) stk1 (t1 - 1).
  forward_call (Ews, v_value, stack_slot gv (t1 - 1), Znth (t1 - 1) stk1, false).
  all: try solve [cancel].
  all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; intro Hx; discriminate Hx].
  cbv iota.
  cell_in.
  (* pop(); push(&value) *)
  pop_tac gv U1 js1 (t1 - 1) stk1. replace (t1 - 1 - 1) with (t1 - 2) by lia.
  push_value gv U1 js1 (t1 - 2) stk1 v_value (Znth (t1 - 1) stk1).
  forward.
  replace (t1 - 2 + 1) with (t1 - 1) by lia.
  fin_inv U1 js1 (t1 - 1) (upd_Znth (t1 - 2) stk1 (Znth (t1 - 1) stk1)).
  all: try (apply Forall_upd_Znth; auto).
Qed.
