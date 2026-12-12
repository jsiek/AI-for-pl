(* vm.c's method lookups and calls (invokeFromClass, bindMethod, invoke), against
   the specs changed on 2026-12-11 (method tables hold closures). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_vmhelp Clox.grp_run.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma vmw_vals : forall gv U L js t stk, vmw gv U L js t stk |--
  !! (Forall (value_in U) stk /\ U_ok U /\ Zlength stk = 16384 /\ 0 <= t <= 16384 /\
      Forall (fun j => 0 <= j <= t) js) && vmw gv U L js t stk.
Proof.
  intros. apply andp_right; [|apply derives_refl].
  unfold vmw, vm_state. Intros frs gl st ini os. apply prop_right. tauto.
Qed.

(* a class's method table, lent out of the VM with the object list *)
Lemma vm_class_open : forall gv U js t stk k, In (k, 1) U ->
  vmw gv U [] js t stk |--
  EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val, EX LL : list val,
    !! (table_in U cnt cap es /\ Forall (meth_ok U) es /\ lent_ok U LL /\ U_ok U /\
        field_compatible tClass (DOT _methods) k) &&
    (data_at Ews tTable (table_val cnt cap e) (field_address tClass (DOT _methods) k) *
     table_heap cap es e * objlist_l gv U LL U *
     (data_at Ews tTable (table_val cnt cap e) (field_address tClass (DOT _methods) k) *
      table_heap cap es e * objlist_l gv U LL U -* vmw gv U [] js t stk)).
Proof.
  intros gv U js t stk k Hk.
  unfold vmw, vm_state. Intros frs gl st ini os.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert_PROP (NoDup (map fst os)) as Hnd.
  { sep_apply (vh_open_nodup gv U os (head_ptr os)). entailer!. }
  assert (HU : U_ok U) by auto.
  assert (HkL : ~ In k ([] ++ map fst os)).
  { eapply vh_not_lent with (k := 1); eauto; try lia; auto. }
  assert (HLL : lent_ok U (k :: [] ++ map fst os)).
  { unfold lent_ok. simpl app.
    split; [constructor; [exact HkL | exact Hnd] |].
    constructor; [exists 1; split; [lia | auto] |].
    rewrite Forall_forall. intros q Hq. apply in_map_iff in Hq.
    destruct Hq as [[u i] [<- Hi]]. rewrite Forall_forall in Hos.
    exists 7; split; [lia | apply (Hos _ Hi)]. }
  rewrite (objlist_l_lend gv U ([] ++ map fst os) U k 1) by (auto; apply HU).
  unfold node at 1. cbn [obj_body obj_type]. Intros cn tv.
  sep_apply (vh_meth_open U tv). Intros cnt cap es e. subst tv.
  assert_PROP (field_compatible tClass (DOT _methods) k) as FCm by entailer!.
  rewrite (field_at_data_at Ews tClass (DOT _methods)). simpl nested_field_type.
  Exists cnt cap es e (k :: [] ++ map fst os).
  apply andp_right; [apply prop_right; auto |].
  cancel.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (vh_node1_fold gv U k (next_of k U) cn cnt cap es e); auto.
  sep_apply (derives_refl' _ _ (eq_sym (objlist_l_lend gv U ([] ++ map fst os) U k 1
               ltac:(auto) HkL ltac:(apply HU)))).
  repeat rewrite exp_sepcon1. Exists frs.
  repeat rewrite exp_sepcon1. Exists gl.
  repeat rewrite exp_sepcon1. Exists st.
  repeat rewrite exp_sepcon1. Exists ini.
  repeat rewrite exp_sepcon1. Exists os.
  entailer!.
Qed.

(* a looked-up method is a closure *)
Lemma meth_found : forall U es (nm : val) v,
  Forall (meth_ok U) es -> In (nm, v) es -> isptr nm ->
  exists b n o, v = (vint 3, (b, (n, o))) /\ In (o, 2) U.
Proof.
  intros U es nm v Hf Hi Hp. rewrite Forall_forall in Hf.
  apply (Hf _ Hi). simpl. intro E. subst nm. contradiction.
Qed.

Lemma lit_91 : forall gv, is_lit gv (gv ___stringlit_91)
  (bytes_of [85;110;100;101;102;105;110;101;100;32;112;114;111;112;101;114;116;121;32;39]).
Proof.
  intros. exists ___stringlit_91. split; [|reflexivity].
  unfold lit_table. repeat (first [left; reflexivity | right]).
Qed.

Lemma body_invokeFromClass : semax_body Vprog Gprog f_invokeFromClass invokeFromClass_spec.
Proof.
  start_function.
  rename H into Hk. rename H0 into Hnm.
  sep_apply (vm_class_open gv U js t stk k Hk). Intros cnt cap es e LL.
  rewrite data_at__Tsh_split. flatten_sepcon_in_SEP.
  forward_call (Ews, field_address tClass (DOT _methods) k, cnt, cap, es, e, nm, gv, U, LL,
                v_method__1).
  Intros vret. destruct vret as [b v]. simpl fst in *; simpl snd in *. Intros.
  sep_apply (modus_ponens_wand
    (data_at Ews tTable (table_val cnt cap e) (field_address tClass (DOT _methods) k) *
     table_heap cap es e * objlist_l gv U LL U) (vmw gv U [] js t stk)).
  assert (Hnp : isptr nm) by (eapply vh_U_ptr; eauto).
  destruct b; cbv iota.
  - forward_if; [bad |].
    destruct (meth_found U es nm v ltac:(assumption) ltac:(auto) Hnp) as [b1 [n1 [o [Ev Ho]]]].
    subst v.
    assert (Hop : isptr o) by (eapply vh_U_ptr; eauto).
    forward.
    all: try solve [entailer!; destruct o; try contradiction; simpl; auto].
    forward_call (gv, U, js, t, stk, o, a).
    Intros b2.
    forward.
    Exists b2. unfold call_post.
    sep_apply (data_at_data_at_ Ews tValue (vint 3, (b1, (n1, o))) v_method__1).
    sep_apply (data_at__Tsh_join tValue v_method__1).
    destruct b2; cbv iota.
    + Exists U (js ++ [t - a - 1]) t stk. entailer!.
      split; [apply grows_refl | exists [t - a - 1]; reflexivity].
    + Exists U (@nil Z) 0 stk. entailer!. apply grows_refl.
  - forward_if; [| bad].
    forward_call (gv, U, @nil val, js, t, stk, gv ___stringlit_91,
      bytes_of [85;110;100;101;102;105;110;101;100;32;112;114;111;112;101;114;116;121;32;39], nm).
    all: try solve [repeat match goal with |- _ /\ _ => split end;
                  first [apply lit_91 | right; reflexivity | assumption]].
    forward.
    Exists false. unfold call_post.
    sep_apply (data_at__Tsh_join tValue v_method__1).
    Exists U (@nil Z) 0 stk. entailer!. apply grows_refl.
Qed.

Lemma body_bindMethod : semax_body Vprog Gprog f_bindMethod bindMethod_spec.
Proof.
  start_function.
  rename H into Hk. rename H0 into Hnm.
  sep_apply (vmw_vals gv U [] js t stk). Intros.
  sep_apply (vm_class_open gv U js t stk k Hk). Intros cnt cap es e LL.
  rewrite data_at__Tsh_split. flatten_sepcon_in_SEP.
  forward_call (Ews, field_address tClass (DOT _methods) k, cnt, cap, es, e, nm, gv, U, LL,
                v_method__1).
  Intros vret. destruct vret as [b v]. simpl fst in *; simpl snd in *. Intros.
  sep_apply (modus_ponens_wand
    (data_at Ews tTable (table_val cnt cap e) (field_address tClass (DOT _methods) k) *
     table_heap cap es e * objlist_l gv U LL U) (vmw gv U [] js t stk)).
  assert (Hnp : isptr nm) by (eapply vh_U_ptr; eauto).
  destruct b; cbv iota.
  2: { forward_if; [| bad].
       forward_call (gv, U, @nil val, js, t, stk, gv ___stringlit_91,
         bytes_of [85;110;100;101;102;105;110;101;100;32;112;114;111;112;101;114;116;121;32;39], nm).
       all: try solve [repeat match goal with |- _ /\ _ => split end;
                  first [apply lit_91 | right; reflexivity | assumption]].
       forward.
       sep_apply (data_at__Tsh_join tValue v_method__1).
       Exists false U stk. entailer!. apply grows_refl. }
  forward_if; [bad |].
  destruct (meth_found U es nm v ltac:(assumption) ltac:(auto) Hnp) as [b1 [n1 [o [Ev Ho]]]].
  subst v.
  assert (Hop : isptr o) by (eapply vh_U_ptr; eauto).
  assert (Hjs : Forall (fun j => 0 <= j <= t) js) by assumption.
  sep_apply (vmw_top gv U [] js t stk t ltac:(lia) Hjs). Intros.
  forward_call (gv, 0, stack_slot gv t).
  replace (offset_val (- (1 + 0) * sizeof tValue) (stack_slot gv t)) with (stack_slot gv (t - 1))
    by (unfold stack_slot; rewrite offset_offset_val; f_equal; simpl; lia).
  sep_apply (modus_ponens_wand (field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm))
               (vmw gv U [] js t stk)).
  forward.
  assert (Hv : value_in U (Znth (t - 1) stk)) by (apply Forall_Znth; auto; lia).
  forward_call (gv, U, @nil val, js, t, stk, stack_slot gv (t - 1), Ews, Znth (t - 1) stk,
                Some (t - 1), o).
  all: try solve [unfold val_arg; entailer!].
  all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share].
  Intros q. unfold new_post. Intros.
  unfold val_arg. Intros.
  assert (Hjs' : Forall (fun j => 0 <= j <= t - 1) js).
  { apply Forall_forall; intros j Hj.
    match goal with H1 : Forall (fun j => 0 <= j <= t) js, H2 : Forall (fun j => j <= t - 1) js |- _ =>
      rewrite Forall_forall in H1, H2; specialize (H1 j Hj); specialize (H2 j Hj); lia end. }
  forward.
  sep_apply (vmw_top gv ((q, 0) :: U) [] js t stk (t - 1) ltac:(lia) Hjs'). Intros.
  forward_call (gv, stack_slot gv t).
  rewrite vh_slot_pred.
  sep_apply (modus_ponens_wand (field_at Ews tVM (DOT _stackTop) (stack_slot gv (t - 1)) (gv _vm))
               (vmw gv ((q, 0) :: U) [] js (t - 1) stk)).
  sep_apply (data_at_data_at_ Ews tValue (vint 3, (b1, (n1, o))) v_method__1).
  forward_call (v_method__1, 3, false, Float.of_int (Int.repr 0), q).
  set (vb := (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q)))).
  sep_apply (push_res_cell gv ((q, 0) :: U) Ews v_method__1 vb).
  forward_call (gv, (q, 0) :: U, @nil val, js, t - 1, stk, v_method__1, Ews, vb, @None Z,
                @None (val * Z), @nil val).
  { repeat match goal with |- _ /\ _ => split end; try apply push_src_cell; try apply push_frame_same;
      try (right; reflexivity); auto with share.
    apply (value_in_obj ((q, 0) :: U) q 0); [left; reflexivity | auto]. }
  sep_apply (push_res_cell' gv ((q, 0) :: U) Ews v_method__1 vb).
  forward.
  replace (t - 1 + 1) with t by lia.
  sep_apply (data_at_data_at_ Ews tValue vb v_method__1).
  sep_apply (data_at__Tsh_join tValue v_method__1).
  Exists true ((q, 0) :: U) (upd_Znth (t - 1) stk vb). entailer!.
  apply grows_cons.
Qed.

(* ---------- invoke ---------- *)

Lemma oc_focus : forall gv U os p u, In u (map fst os) ->
  open_chain gv U os p |-- data_at Ews tObj (vint 7, next_of u U) u *
    (data_at Ews tObj (vint 7, next_of u U) u -* open_chain gv U os p).
Proof.
  intros gv U os. induction os as [|[u' i] os IH]; intros p u Hin; simpl in Hin |- *.
  - contradiction.
  - Intros c. destruct Hin as [<-|Hin].
    + cancel. rewrite <- wand_sepcon_adjoint. Exists c. entailer!.
    + sep_apply (IH (head_ptr os) u Hin). cancel.
      rewrite <- wand_sepcon_adjoint.
      sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of u U) u)
                   (open_chain gv U os (head_ptr os))).
      Exists c. entailer!.
Qed.

(* the header of an object of U, out of the VM's object list or open chain *)
Lemma vm_hdr : forall gv U js t stk o k, In (o, k) U ->
  vm_state gv U [] js t stk |-- EX nx : val, data_at Ews tObj (vint k, nx) o *
    (data_at Ews tObj (vint k, nx) o -* vm_state gv U [] js t stk).
Proof.
  intros gv U js t stk o k Hin.
  unfold vm_state. Intros frs gl st ini os.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert (HU : U_ok U) by auto.
  destruct (in_dec Val.eq o (map fst os)) as [Hi|Hi].
  - assert (k = 7).
    { apply in_map_iff in Hi. destruct Hi as [[u i] [Eu Hi]]. simpl in Eu. subst u.
      rewrite Forall_forall in Hos. specialize (Hos _ Hi). simpl in Hos.
      eapply vh_U_kind; eauto. }
    subst k.
    sep_apply (oc_focus gv U os (head_ptr os) o Hi).
    Exists (next_of o U). cancel.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of o U) o)
                 (open_chain gv U os (head_ptr os))).
    Exists frs gl st ini os. entailer!.
  - assert (HoL : ~ In o ([] ++ map fst os)) by (simpl; exact Hi).
    rewrite (objlist_l_lend gv U ([] ++ map fst os) U o k) by (auto; apply HU).
    unfold node at 1.
    Exists (next_of o U). cancel.
    rewrite <- wand_sepcon_adjoint.
    Exists frs gl st ini os.
    rewrite (objlist_l_lend gv U ([] ++ map fst os) U o k) by (auto; apply HU).
    unfold node. entailer!.
Qed.

(* a stack slot and an object's header *)
Lemma vm_slot_hdr : forall gv U js t stk j o k, 0 <= j < 16384 -> In (o, k) U ->
  vm_state gv U [] js t stk |-- EX nx : val,
    (data_at Ews tValue (Znth j stk) (stack_slot gv j) * data_at Ews tObj (vint k, nx) o) *
    ((data_at Ews tValue (Znth j stk) (stack_slot gv j) * data_at Ews tObj (vint k, nx) o)
     -* vm_state gv U [] js t stk).
Proof.
  intros gv U js t stk j o k Hj Hin.
  unfold vm_state. Intros frs gl st ini os.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert (HU : U_ok U) by auto.
  assert (Hl : Zlength stk = 16384) by auto.
  vm_unf.
  sep_apply (vh_stack_focus gv stk j Hj Hl).
  destruct (in_dec Val.eq o (map fst os)) as [Hi|Hi].
  - assert (k = 7).
    { apply in_map_iff in Hi. destruct Hi as [[u i] [Eu Hi]]. simpl in Eu. subst u.
      rewrite Forall_forall in Hos. specialize (Hos _ Hi). simpl in Hos.
      eapply vh_U_kind; eauto. }
    subst k.
    sep_apply (oc_focus gv U os (head_ptr os) o Hi).
    Exists (next_of o U). cancel.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of o U) o)
                 (open_chain gv U os (head_ptr os))).
    sep_apply (vh_stack_unfocus gv stk j (Znth j stk)).
    rewrite upd_Znth_triv by (auto; lia).
    Exists frs gl st ini os. vm_unf. entailer!.
  - assert (HoL : ~ In o ([] ++ map fst os)) by (simpl; exact Hi).
    rewrite (objlist_l_lend gv U ([] ++ map fst os) U o k) by (auto; apply HU).
    unfold node at 1.
    Exists (next_of o U). cancel.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (vh_stack_unfocus gv stk j (Znth j stk)).
    rewrite upd_Znth_triv by (auto; lia).
    Exists frs gl st ini os. vm_unf.
    rewrite (objlist_l_lend gv U ([] ++ map fst os) U o k) by (auto; apply HU).
    unfold node. entailer!.
Qed.

Lemma vm_slot : forall gv U L js t stk j, 0 <= j < 16384 ->
  vm_state gv U L js t stk |--
    data_at Ews tValue (Znth j stk) (stack_slot gv j) *
    (data_at Ews tValue (Znth j stk) (stack_slot gv j) -* vm_state gv U L js t stk).
Proof.
  intros gv U L js t stk j Hj.
  unfold vm_state. Intros frs gl st ini os.
  assert (Hl : Zlength stk = 16384) by auto.
  vm_unf.
  sep_apply (vh_stack_focus gv stk j Hj Hl).
  cancel.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (vh_stack_unfocus gv stk j (Znth j stk)).
  rewrite upd_Znth_triv by (auto; lia).
  Exists frs gl st ini os. vm_unf. entailer!.
Qed.

(* a stack slot and, if it holds an object, that object's header *)
Lemma vmw_slot_hdr : forall gv U js t (stk : list (reptype tValue)) j o k, 0 <= j < 16384 ->
  (fst (Znth j stk) = vint 3 -> In (o, k) U) ->
  vmw gv U [] js t stk |-- EX nx : val,
    (data_at Ews tValue (Znth j stk) (stack_slot gv j) *
     (if Val.eq (fst (Znth j stk)) (vint 3) then data_at Ews tObj (vint k, nx) o else emp)) *
    ((data_at Ews tValue (Znth j stk) (stack_slot gv j) *
      (if Val.eq (fst (Znth j stk)) (vint 3) then data_at Ews tObj (vint k, nx) o else emp))
     -* vmw gv U [] js t stk).
Proof.
  intros gv U js t stk j o k Hj Hk.
  unfold vmw.
  destruct (Val.eq (fst (Znth j stk)) (vint 3)) as [E3|E3].
  - sep_apply (vm_slot_hdr gv U js t stk j o k Hj (Hk E3)). Intros nx. Exists nx.
    cancel. rewrite <- wand_sepcon_adjoint.
    match goal with |- context [?A -* vm_state ?a ?b ?c ?d ?e ?f] =>
      sep_apply (modus_ponens_wand A (vm_state a b c d e f)) end.
    cancel.
  - Exists nullval.
    sep_apply (vm_slot gv U [] js t stk j Hj).
    cancel. rewrite <- wand_sepcon_adjoint.
    try rewrite sepcon_emp.
    match goal with |- context [?A -* vm_state ?a ?b ?c ?d ?e ?f] =>
      sep_apply (modus_ponens_wand A (vm_state a b c d e f)) end.
    cancel.
Qed.

(* a stack slot, to be overwritten with a value of U *)
Lemma vmw_slot_set : forall gv U L js t stk j v, 0 <= j < 16384 -> value_in U v ->
  vmw gv U L js t stk |--
    data_at Ews tValue (Znth j stk) (stack_slot gv j) *
    (data_at Ews tValue v (stack_slot gv j) -* vmw gv U L js t (upd_Znth j stk v)).
Proof.
  intros gv U L js t stk j v Hj Hv.
  unfold vmw, vm_state. Intros frs gl st ini os.
  vm_unf.
  assert (Hl : Zlength stk = 16384) by auto.
  sep_apply (vh_stack_focus gv stk j Hj Hl).
  cancel.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (vh_stack_unfocus gv stk j v).
  Exists frs gl st ini os. vm_unf. entailer!.
  all: repeat match goal with |- _ /\ _ => split end;
    try (rewrite upd_Znth_Zlength; auto; lia); try (apply Forall_upd_Znth; auto).
Qed.

(* an instance's fields table and class, lent out of the VM *)
Lemma vm_inst_open : forall gv U js t stk q, In (q, 4) U ->
  vmw gv U [] js t stk |--
  EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val, EX LL : list val,
  EX kl : val,
    !! (table_in U cnt cap es /\ lent_ok U LL /\ U_ok U /\ In (kl, 1) U /\
        field_compatible tInstance (DOT _fields) q) &&
    (data_at Ews tTable (table_val cnt cap e) (field_address tInstance (DOT _fields) q) *
     table_heap cap es e * objlist_l gv U LL U * field_at Ews tInstance (DOT _klass) kl q *
     (data_at Ews tTable (table_val cnt cap e) (field_address tInstance (DOT _fields) q) *
      table_heap cap es e * objlist_l gv U LL U * field_at Ews tInstance (DOT _klass) kl q
      -* vmw gv U [] js t stk)).
Proof.
  intros gv U js t stk q Hq.
  unfold vmw, vm_state. Intros frs gl st ini os.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert_PROP (NoDup (map fst os)) as Hnd.
  { sep_apply (vh_open_nodup gv U os (head_ptr os)). entailer!. }
  assert (HU : U_ok U) by auto.
  assert (HqL : ~ In q ([] ++ map fst os)).
  { eapply vh_not_lent with (k := 4); eauto; try lia; auto. }
  assert (HLL : lent_ok U (q :: [] ++ map fst os)).
  { unfold lent_ok. simpl app.
    split; [constructor; [exact HqL | exact Hnd] |].
    constructor; [exists 4; split; [lia | auto] |].
    rewrite Forall_forall. intros x Hx. apply in_map_iff in Hx.
    destruct Hx as [[u i] [<- Hi]]. rewrite Forall_forall in Hos.
    exists 7; split; [lia | apply (Hos _ Hi)]. }
  rewrite (objlist_l_lend gv U ([] ++ map fst os) U q 4) by (auto; apply HU).
  unfold node at 1. cbn [obj_body obj_type]. Intros kl tv.
  sep_apply (vh_table_open U tv). Intros cnt cap es e. subst tv.
  assert_PROP (field_compatible tInstance (DOT _fields) q) as FCf by entailer!.
  rewrite (field_at_data_at Ews tInstance (DOT _fields)). simpl nested_field_type.
  Exists cnt cap es e (q :: [] ++ map fst os) kl.
  apply andp_right; [apply prop_right; auto |].
  cancel.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (vh_table_close U cnt cap es e ltac:(assumption)).
  assert (Hn : node gv U q 4 (next_of q U) =
    malloc_token Ews (tarray (obj_type 4) 1) q * data_at Ews tObj (vint 4, next_of q U) q *
    obj_body gv U 4 q) by reflexivity.
  assert (Hb : field_at Ews tInstance (DOT _klass) kl q *
     data_at Ews tTable (table_val cnt cap e) (field_address tInstance (DOT _fields) q) *
     table_at U (table_val cnt cap e)
     |-- obj_body gv U 4 q).
  { unfold obj_body. Exists kl (table_val cnt cap e).
    rewrite (field_at_data_at Ews tInstance (DOT _fields)). simpl nested_field_type.
    entailer!. }
  sep_apply Hb.
  sep_apply (derives_refl' _ _ (eq_sym Hn)).
  sep_apply (derives_refl' _ _ (eq_sym (objlist_l_lend gv U ([] ++ map fst os) U q 4
               ltac:(auto) HqL ltac:(apply HU)))).
  repeat rewrite exp_sepcon1. Exists frs.
  repeat rewrite exp_sepcon1. Exists gl.
  repeat rewrite exp_sepcon1. Exists st.
  repeat rewrite exp_sepcon1. Exists ini.
  repeat rewrite exp_sepcon1. Exists os.
  entailer!.
Qed.

Lemma slot_neg : forall gv t a, isptr (stack_slot gv t) -> 0 <= a <= 255 ->
  force_val (sem_add_ptr_int tValue Signed (stack_slot gv t)
    (Vint (Int.sub (Int.neg (Int.repr a)) (Int.repr 1)))) = stack_slot gv (t - a - 1).
Proof.
  intros. rewrite Int.neg_repr, sub_repr.
  rewrite vh_add_pi by (auto; rep_lia). rewrite vh_slot_shift. f_equal. lia.
Qed.

Lemma val_arg_cell : forall gv (stk : list (reptype tValue)) sh vp j v, Znth j stk = v ->
  data_at sh tValue v vp |-- val_arg gv stk sh vp (Znth j stk) None.
Proof. intros. subst. apply derives_refl. Qed.

Lemma if_veq_zeq : forall z (A : mpred), 0 <= z <= 3 ->
  (if Val.eq (vint z) (vint 3) then A else emp) = (if zeq z 3 then A else emp).
Proof.
  intros. destruct (zeq z 3) as [E|E].
  - subst. rewrite if_true by reflexivity. auto.
  - rewrite if_false; auto. intro X. apply Vint_inj in X. apply (f_equal Int.unsigned) in X.
    rewrite !Int.unsigned_repr in X by rep_lia. lia.
Qed.

Lemma lit_92 : forall gv, is_lit gv (gv ___stringlit_92)
  (bytes_of [79;110;108;121;32;105;110;115;116;97;110;99;101;115;32;104;97;118;101;32;109;101;116;104;111;100;115;46]).
Proof.
  intros. exists ___stringlit_92. split; [|reflexivity].
  unfold lit_table. repeat (first [left; reflexivity | right]).
Qed.

Lemma body_invoke : semax_body Vprog Gprog f_invoke invoke_spec.
Proof.
  start_function.
  rename H into Hnm.
  sep_apply (vmw_vals gv U [] js t stk). Intros.
  assert (Hjs : Forall (fun j => 0 <= j <= t) js) by assumption.
  sep_apply (vmw_top gv U [] js t stk t ltac:(lia) Hjs). Intros.
  forward_call (gv, a, stack_slot gv t).
  replace (offset_val (- (1 + a) * sizeof tValue) (stack_slot gv t)) with (stack_slot gv (t - a - 1))
    by (unfold stack_slot; rewrite offset_offset_val; f_equal; simpl; lia).
  sep_apply (modus_ponens_wand (field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm))
               (vmw gv U [] js t stk)).
  assert (Hvin : value_in U (Znth (t - a - 1) stk)) by (apply Forall_Znth; auto; lia).
  destruct (Znth (t - a - 1) stk) as [tg [bb [ff o]]] eqn:Ev.
  destruct Hvin as [[z [Etg Hz]] [Hbb [Hff [Ho Hobj]]]]. subst tg.
  assert (Hk : exists k, 0 <= k <= 7 /\ (vint z = vint 3 -> In (o, k) U)).
  { destruct (zeq z 3).
    - subst z. destruct (Hobj eq_refl) as [k Hk]. exists k. split; auto.
      assert (HU2 : Forall (fun e => isptr (fst e) /\ 0 <= snd e <= 7) U)
        by (match goal with H : U_ok U |- _ => apply H end).
      rewrite Forall_forall in HU2. exact (proj2 (HU2 _ Hk)).
    - exists 0. split; [lia|]. intro E. apply Vint_inj in E.
      apply (f_equal Int.unsigned) in E. rewrite !Int.unsigned_repr in E by rep_lia. lia. }
  destruct Hk as [k [Hk7 Hk]].
  sep_apply (vmw_slot_hdr gv U js t stk (t - a - 1) o k ltac:(lia) ltac:(rewrite Ev; exact Hk)).
  Intros nx. rewrite Ev. simpl fst.
  rewrite (if_veq_zeq z) by lia.
  forward_call (Ews, Ews, stack_slot gv (t - a - 1), z, bb, ff, o, k, nx, 4).
  all: try solve [repeat match goal with |- _ /\ _ => split end; auto with share; rep_lia].
  destruct (zeq z 3) as [Ez|Ez]; [destruct (zeq k 4) as [Ek|Ek] |]; simpl andb; cbv iota.
  2,3: forward_if; [| bad]; try rewrite sepcon_emp;
       match goal with |- context [?A -* vmw ?g1 ?u1 [] ?j1 ?t1 ?s1] =>
         sep_apply (modus_ponens_wand A (vmw g1 u1 [] j1 t1 s1)) end;
       forward_call (gv, U, @nil val, js, t, stk, gv ___stringlit_92,
         bytes_of [79;110;108;121;32;105;110;115;116;97;110;99;101;115;32;104;97;118;101;32;109;101;116;104;111;100;115;46]);
       [ try solve [repeat match goal with |- _ /\ _ => split end;
                    first [apply lit_92 | right; reflexivity | assumption]] .. | ];
       forward; Exists false; unfold call_post; Exists U (@nil Z) 0 stk; entailer!;
       apply grows_refl.
  subst z k.
  forward_if; [bad |].
  forward. forward.
  match goal with |- context [?A -* vmw ?g1 ?u1 [] ?j1 ?t1 ?s1] =>
    sep_apply (modus_ponens_wand A (vmw g1 u1 [] j1 t1 s1)) end.
  assert (Hk4 : In (o, 4) U) by (apply Hk; reflexivity).
  sep_apply (vm_inst_open gv U js t stk o Hk4). Intros cnt cap es e LL kl.
  rewrite data_at__Tsh_split. flatten_sepcon_in_SEP.
  forward_call (Ews, field_address tInstance (DOT _fields) o, cnt, cap, es, e, nm, gv, U, LL,
                v_value).
  Intros vret. destruct vret as [b v]. simpl fst in *; simpl snd in *. Intros.
  destruct b; cbv iota.
  - forward_if; [| bad].
    match goal with |- context [?A -* vmw ?g1 ?u1 [] ?j1 ?t1 ?s1] =>
      sep_apply (modus_ponens_wand A (vmw g1 u1 [] j1 t1 s1)) end.
    assert (Hv : value_in U v) by auto.
    sep_apply (vmw_top gv U [] js t stk t ltac:(lia) Hjs). Intros.
    forward.
    sep_apply (modus_ponens_wand (field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm))
                 (vmw gv U [] js t stk)).
    sep_apply (vmw_slot_set gv U [] js t stk (t - a - 1) v ltac:(lia) Hv).
    sep_apply (data_at_data_at_ Ews tValue (Znth (t - a - 1) stk) (stack_slot gv (t - a - 1))).
    assert (Hok : value_ok v) by (eapply vh_value_in_ok; eauto).
    forward_call (Ews, stack_slot gv (t - a - 1), v_value, v, false).
    { rewrite Int.signed_zero. rep_lia. }
    { entailer!. rewrite vh_slot_shift. replace (t + (- a - 1)) with (t - a - 1) by lia.
      assert (Hsp : isptr (stack_slot gv (t - a - 1))).
      { replace (t - a - 1) with (t + (- a - 1)) by lia.
        rewrite <- vh_slot_shift. apply isptr_offset_val'. auto. }
      destruct (stack_slot gv (t - a - 1)); try contradiction.
      destruct v_value; try contradiction. reflexivity. }
    { cbv iota. cancel. }
    repeat flatten_sepcon_in_SEP.
    sep_apply (modus_ponens_wand (data_at Ews tValue v (stack_slot gv (t - a - 1)))
                 (vmw gv U [] js t (upd_Znth (t - a - 1) stk v))).
    assert (Ez : Znth (t - a - 1) (upd_Znth (t - a - 1) stk v) = v) by (apply upd_Znth_same; lia).
    sep_apply (val_arg_cell gv (upd_Znth (t - a - 1) stk v) Ews v_value (t - a - 1) v Ez).
    forward_call (gv, U, js, t, upd_Znth (t - a - 1) stk v, a, v_value, Ews, @None Z).
    Intros b2. forward.
    Exists b2. unfold val_arg.
    sep_apply (data_at_data_at_ Ews tValue (Znth (t - a - 1) (upd_Znth (t - a - 1) stk v)) v_value).
    sep_apply (data_at__Tsh_join tValue v_value).
    entailer!.
    all: destruct b2; reflexivity.
  - forward_if; [bad |].
    assert (Hklp : isptr kl) by (eapply vh_U_ptr; eauto).
    forward.
    all: try solve [entailer!; destruct kl; try contradiction; simpl; auto].
    match goal with |- context [?A -* vmw ?g1 ?u1 [] ?j1 ?t1 ?s1] =>
      sep_apply (modus_ponens_wand A (vmw g1 u1 [] j1 t1 s1)) end.
    forward_call (gv, U, js, t, stk, kl, nm, a).
    Intros b2. forward.
    Exists b2.
    sep_apply (data_at__Tsh_join tValue v_value).
    entailer!.
    all: destruct b2; reflexivity.
Qed.
