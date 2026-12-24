(* body_run, OP_INHERIT: both classes checked (isObjType), compared (their
   headers, half shares, out of the VM), then both lent out of the VM and
   opened to their method tables for tableAddAll *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
Require Import Clox.run_c3b Clox.run_c3e.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* a class's method table, and the wand back to the class for any new
   method table *)
Definition cls_wand (gv : globals) (U : universe) (o nx : val) : mpred :=
  ALL cnt' : Z, ALL cap' : Z, ALL es' : list (reptype tEntry), ALL e' : val,
    !! (table_in U cnt' cap' es' /\ Forall (meth_ok U) es') -->
    (data_at Ews tTable (table_val cnt' cap' e') (field_address tClass (DOT _methods) o) *
     table_heap cap' es' e' -* node gv U o 1 nx).

Lemma node1_open : forall gv U o nx,
  node gv U o 1 nx |-- EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    !! (table_in U cnt cap es /\ Forall (meth_ok U) es) &&
    (data_at Ews tTable (table_val cnt cap e) (field_address tClass (DOT _methods) o) *
     table_heap cap es e * cls_wand gv U o nx).
Proof.
  intros. unfold node at 1. cbn [obj_body]. Intros n tv. unfold meth_at at 1. Intros cnt cap es e.
  subst tv.
  Exists cnt cap es e.
  apply andp_right; [apply prop_right; auto |].
  rewrite (field_at_data_at Ews tClass (DOT _methods)). simpl nested_field_type.
  cancel. unfold cls_wand.
  apply allp_right; intro cnt'. apply allp_right; intro cap'.
  apply allp_right; intro es'. apply allp_right; intro e'.
  apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros [Ht Hm].
  rewrite <- wand_sepcon_adjoint.
  unfold node. cbn [obj_body]. Exists n (table_val cnt' cap' e').
  unfold meth_at. Exists cnt' cap' es' e'.
  rewrite (field_at_data_at Ews tClass (DOT _methods)). simpl nested_field_type.
  entailer!.
Qed.

Lemma node1_close : forall gv U o nx cnt cap es e, table_in U cnt cap es -> Forall (meth_ok U) es ->
  data_at Ews tTable (table_val cnt cap e) (field_address tClass (DOT _methods) o) * table_heap cap es e *
  cls_wand gv U o nx |-- node gv U o 1 nx.
Proof.
  intros. unfold cls_wand. eapply derives_trans.
  { apply sepcon_derives; [apply derives_refl|].
    apply allp_left with cnt. apply allp_left with cap. apply allp_left with es. apply allp_left with e.
    rewrite prop_imp by auto. apply derives_refl. }
  apply modus_ponens_wand.
Qed.

Lemma meth_ok_add : forall U esa esb es', Forall (meth_ok U) esa -> Forall (meth_ok U) esb ->
  (forall x, In x es' -> fst x <> nullval -> In x esb \/ In x esa) -> Forall (meth_ok U) es'.
Proof.
  intros U esa esb es' Ha Hb H. rewrite Forall_forall in *. intros x Hx. unfold meth_ok. intros Hk.
  destruct (H x Hx Hk) as [I|I]; [exact (Hb x I Hk) | exact (Ha x I Hk)].
Qed.

Lemma nodup_app_L' : forall (L M : list val),
  NoDup L -> NoDup M -> Forall (fun q => ~ In q M) L -> NoDup (L ++ M).
Proof.
  induction L as [|a L IH]; intros M HL HM HF; simpl; auto.
  inv HL. inv HF. constructor; auto.
  intro X. apply in_app_or in X. destruct X; contradiction.
Qed.

Definition objl_wand (gv : globals) (U : universe) (LL L : list val) (js : list Z) (t : Z)
    (stk : list (reptype tValue)) : mpred :=
  objlist_l gv U LL U * mem_mgr gv -* vmw gv U L js t stk.

(* the object list (L and the open upvalues lent) and the allocator out of
   the VM *)
Lemma vmw_objl : forall gv U L js t stk,
  vmw gv U L js t stk |-- EX LL : list val, !! (lent_ok U LL /\ U_ok U) &&
   (objlist_l gv U LL U * mem_mgr gv * objl_wand gv U LL L js t stk).
Proof.
  intros. unfold vmw, vm_state. Intros frs gl st ini os.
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
      intros [u i] Hu. exists 7. split; [lia | exact Hu]. }
  Exists (L ++ map fst os).
  apply andp_right; [apply prop_right; auto |].
  unfold objl_wand. cancel.
  rewrite <- wand_sepcon_adjoint.
  unfold vmw, vm_state. Exists frs gl st ini os. entailer!.
Qed.

Lemma objl_close : forall gv U LL L js t stk,
  objlist_l gv U LL U * mem_mgr gv * objl_wand gv U LL L js t stk |-- vmw gv U L js t stk.
Proof. intros. unfold objl_wand. apply modus_ponens_wand. Qed.

Lemma hdr_vp : forall sh (h : reptype tObj) o P, readable_share sh ->
  data_at sh tObj h o * P |-- valid_pointer o.
Proof.
  intros. apply sepcon_valid_pointer1. apply data_at_valid_ptr.
  - apply readable_nonidentity; auto.
  - simpl; computable.
Qed.

(* isObjType(peek(d), ty) *)
Ltac iot gv U1 js1 t1 stk1 d j E o k Hk z b f ty :=
  peek_tac gv U1 js1 t1 stk1 d; replace (t1 - 1 - d) with j by lia;
  sep_apply (vmw_slot_hdr gv U1 js1 t1 stk1 j o k ltac:(lia) ltac:(rewrite E; exact Hk));
  let nx := fresh "nx" in
  Intros nx; rewrite E; cbn [fst]; rewrite (if_veq_zeq z) by lia;
  forward_call (Ews, Ews, stack_slot gv j, z, b, Vfloat f, o, k, nx, ty);
  [ try solve [cancel] .. | ];
  [ try solve [repeat match goal with |- _ /\ _ => split end; auto with share; rep_lia] .. | ];
  restore_w.

Ltac vp1 := first
  [ eapply derives_trans; [| apply (hdr_vp lsh' _ _ TT lsh'_readable)]; cancel
  | eapply derives_trans; [| apply (hdr_vp rsh' _ _ TT rsh'_readable)]; cancel
  | match goal with |- ?L |-- valid_pointer ?o =>
      match L with context [data_at ?sh tObj ?h o] =>
      eapply derives_trans; [| apply (hdr_vp sh h o TT)];
      [cancel | first [apply lsh'_readable | apply rsh'_readable | auto with share]] end end
  | auto with valid_pointer ].
Ltac cmp_tc := first
  [ entailer!; apply denote_tc_test_eq_split; vp1
  | go_lowerx; apply denote_tc_test_eq_split; vp1
  | entailer!; vp1 ].

(* field_compatible of a field from a data_at at its field_address *)
Ltac fc_from_fa := entailer!;
  match goal with H : field_compatible _ [] (field_address ?t ?p ?o) |- field_compatible ?t ?p ?o =>
    unfold field_address in H; destruct (field_compatible_dec t p o);
    [ assumption | let Hpx := fresh "Hpx" in destruct H as [Hpx _]; simpl in Hpx; contradiction ] end.

Ltac ptr_side :=entailer!; first [apply isptr_is_pointer_or_null; eapply vh_U_ptr; eauto | auto].

Ltac dw_assoc := repeat match goal with
  |- semax _ _ (Ssequence (Ssequence (Sloop _ _) _) _) _ => apply -> seq_assoc end.

(* OP_INHERIT *)
Lemma case_35 : run_case 35.
Proof.
  case_start.
  apply -> seq_assoc.
  destruct (Z.leb 2 (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  need_ok gv U1 js1 t1 stk1 Hne.
  assert (Hv0 : value_in U1 (Znth (t1 - 1) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  assert (Hv1 : value_in U1 (Znth (t1 - 2) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  destruct (Znth (t1 - 1) stk1) as [ty0 [b0 [n0 o0]]] eqn:E0.
  destruct (Znth (t1 - 2) stk1) as [ty1 [b1 [n1 o1]]] eqn:E1.
  destruct Hv0 as [[z0 [-> Hz0]] [Hb0 [Hn0 [Ho0 Hk0]]]].
  destruct Hv1 as [[z1 [-> Hz1]] [Hb1 [Hn1 [Ho1 Hk1]]]].
  destruct (kind_of U1 z0 o0 HU1 Hz0 Hk0) as [k0 [Hk0r Hk0']].
  destruct (kind_of U1 z1 o1 HU1 Hz1 Hk1) as [k1 [Hk1r Hk1']].
  clear Hk0 Hk1.
  destruct n0 as [| | | f0 | |]; try contradiction.
  destruct n1 as [| | | f1 | |]; try contradiction.
  (* superclass = peek(1); isObjType(superclass, OBJ_CLASS) *)
  iot gv U1 js1 t1 stk1 1 (t1 - 2) E1 o1 k1 Hk1' z1 b1 f1 1.
  destruct (proj_sumbool (zeq z1 3) && proj_sumbool (zeq k1 1))%bool eqn:S1.
  2: { forward_if; [ rt_lit gv U1 js1 t1 stk1 ___stringlit_95 v_value | bad_br ]. }
  forward_if; [ bad_br | ].
  (* CHECK(isObjType(peek(0), OBJ_CLASS)) *)
  dw_assoc.
  destruct (proj_sumbool (zeq z0 3) && proj_sumbool (zeq k0 1))%bool eqn:S0.
  2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
       iot gv U1 js1 t1 stk1 0 (t1 - 1) E0 o0 k0 Hk0' z0 b0 f0 1.
       rewrite S0.
       forward_if; [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ]. }
  eapply semax_dw.
  { iot gv U1 js1 t1 stk1 0 (t1 - 1) E0 o0 k0 Hk0' z0 b0 f0 1.
    rewrite S0.
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]. }
  destruct (zeq z0 3) as [Ez0 | ]; [ | simpl in S0; discriminate].
  destruct (zeq k0 1) as [Ek0 | ]; [ | simpl in S0; discriminate].
  destruct (zeq z1 3) as [Ez1 | ]; [ | simpl in S1; discriminate].
  destruct (zeq k1 1) as [Ek1 | ]; [ | simpl in S1; discriminate].
  subst z0 k0 z1 k1.
  assert (Hi0 : In (o0, 1) U1) by (apply Hk0'; reflexivity).
  assert (Hi1 : In (o1, 1) U1) by (apply Hk1'; reflexivity).
  assert (Hp0 : isptr o0) by (eapply vh_U_ptr; eauto).
  assert (Hp1 : isptr o1) by (eapply vh_U_ptr; eauto).
  (* subclass = peek(0)->obj *)
  peek_tac gv U1 js1 t1 stk1 0. replace (t1 - 1 - 0) with (t1 - 1) by lia.
  cell_out gv U1 js1 t1 stk1 (t1 - 1). rewrite E0. forward.
  all: try solve [ptr_side].
  cell_in.
  forward.
  all: try solve [ptr_side].
  (* CHECK(superclass->obj != subclass) *)
  dw_assoc.
  sep_apply (vmw_eq2 gv U1 js1 t1 stk1 (t1 - 2) (t1 - 1) 3 3 o1 o0 ltac:(lia) ltac:(lia) ltac:(lia)
               (fun _ => ex_intro _ 1 Hi1) (fun _ => ex_intro _ 1 Hi0)).
  Intros ha hb. rewrite E1, E0. rewrite !(if_true (3 = 3)) by reflexivity.
  destruct (Val.eq o1 o0) as [Eq | Hneq].
  - subst o1.
    eapply semax_dw with (Q := FF); [| apply semax_ff].
    forward.
    all: try solve [ptr_side].
    forward_if.
    all: try solve [cmp_tc].
    + restore_w.
      rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
    + match goal with H : typed_false _ _ |- _ =>
        destruct o0 as [| | | | | bo io]; try contradiction;
        unfold typed_false, sem_cmp_pp in H; simpl in H;
        try (destruct (eq_block bo bo); [|congruence]);
        try rewrite Ptrofs.eq_true in H; simpl in H;
        first [inv H | discriminate | contradiction
              | match type of H with ?T => idtac "PTRCMP" T; fail 2 end] end.
  - eapply semax_dw.
    { forward.
      all: try solve [ptr_side].
      forward_if.
      all: try solve [cmp_tc].
      + match goal with H : typed_true _ _ |- _ =>
          destruct o1 as [| | | | | b1' i1']; try contradiction;
          destruct o0 as [| | | | | b0' i0']; try contradiction;
          unfold typed_true, sem_cmp_pp in H; simpl in H;
          destruct (eq_block b1' b0');
          [ subst b1'; destruct (Ptrofs.eq i1' i0') eqn:Ei;
            [ apply Ptrofs.same_if_eq in Ei; subst i1'; congruence | ]
          | ];
          simpl in H;
          first [inv H | discriminate | contradiction
                | match type of H with ?T => idtac "PTRCMP2" T; fail 2 end] end.
      + forward. apply ENTAIL_refl. }
    restore_w.
    (* tableAddAll(&superclass->obj->methods, &subclass->methods) *)
    cell_out gv U1 js1 t1 stk1 (t1 - 2). rewrite E1. forward.
    all: try solve [ptr_side].
    cell_in.
    sep_apply (vmw_lend gv U1 [] js1 t1 stk1 o0 1 Hi0 ltac:(lia) ltac:(lia) ltac:(simpl; tauto)).
    sep_apply (vmw_lend gv U1 [o0] js1 t1 stk1 o1 1 Hi1 ltac:(lia) ltac:(lia)
                 ltac:(simpl; intros [E|[]]; congruence)).
    sep_apply (node1_open gv U1 o0 (next_of o0 U1)). Intros cnt0 cap0 es0 e0.
    sep_apply (node1_open gv U1 o1 (next_of o1 U1)). Intros cnt1 cap1 es1 e1.
    sep_apply (vmw_objl gv U1 [o1; o0] js1 t1 stk1). Intros LL.
    assert_PROP (field_compatible tClass (DOT _methods) o1) as Hfm1 by fc_from_fa.
    assert_PROP (field_compatible tClass (DOT _methods) o0) as Hfm0 by fc_from_fa.
    forward_call (gv, field_address tClass (DOT _methods) o1, cnt1, cap1, es1, e1,
                  field_address tClass (DOT _methods) o0, cnt0, cap0, es0, e0, U1, LL).
    Intros vret. destruct vret as [[[cnt' cap'] es'] e']. simpl fst in *; simpl snd in *.
    sep_apply (objl_close gv U1 LL [o1; o0] js1 t1 stk1).
    sep_apply (node1_close gv U1 o1 (next_of o1 U1) cnt1 cap1 es1 e1); auto.
    match goal with H : forall x, In x es' -> _ |- _ =>
      assert (Hm' : Forall (meth_ok U1) es') by (eapply meth_ok_add; [ | | exact H]; eauto) end.
    sep_apply (node1_close gv U1 o0 (next_of o0 U1) cnt' cap' es' e'); auto.
    sep_apply (vmw_unlend gv U1 [o0] js1 t1 stk1 o1 1 Hi1).
    sep_apply (vmw_unlend gv U1 [] js1 t1 stk1 o0 1 Hi0).
    pop_tac gv U1 js1 t1 stk1.
    forward.
    fin_inv U1 js1 (t1 - 1) stk1.
Qed.
