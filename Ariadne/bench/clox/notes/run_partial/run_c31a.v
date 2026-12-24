(* body_run, OP_CLOSURE: the new closure c lent out of the VM, its fields
   explicit (cnode), while the loop fills its upvalues; the top frame
   opened with c lent (the frame's closure may be c itself). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
Require Import Clox.run_up Clox.run_name.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Definition cfields (cl f : val) (n : Z) (ups : val) (us : list val) : mpred :=
  field_at Ews tClosure (DOT _function) f cl *
  field_at Ews tClosure (DOT _upvalueCount) (vint n) cl *
  field_at Ews tClosure (DOT _upvalues) ups cl *
  (if zeq n 0 then emp else data_at Ews (tarray (tptr tUpvalue) n) us ups).

Definition crest (c nx : val) (n : Z) (ups : val) : mpred :=
  malloc_token Ews (tarray (obj_type 2) 1) c * data_at Ews tObj (vint 2, nx) c *
  spacer Ews 36 40 c *
  (if zeq n 0 then emp else malloc_token Ews (tarray (tptr tUpvalue) n) ups).

Definition cprops (U : universe) (f : val) (n : Z) (ups : val) (us : list val) : Prop :=
  In (f, 3) U /\ 0 <= n <= 256 /\ Zlength us = n /\ Forall (null_or U 7) us /\
  (n = 0 -> ups = nullval).

Definition cnode (U : universe) (c f : val) (n : Z) (ups : val) (us : list val) : mpred :=
  !! cprops U f n ups us && (crest c (next_of c U) n ups * cfields c f n ups us).

Lemma node2_split : forall gv U c nx, node gv U c 2 nx |--
  EX f : val, EX n : Z, EX ups : val, EX us : list val,
    !! cprops U f n ups us && (crest c nx n ups * cfields c f n ups us).
Proof.
  intros. unfold node. cbn [obj_body]. Intros f n ups us. Exists f n ups us.
  unfold crest, cfields, cprops.
  destruct (zeq n 0).
  - Intros. entailer!.
  - entailer!. all: try (intro; lia).
Qed.

Lemma node2_join : forall gv U c nx f n ups us, cprops U f n ups us ->
  crest c nx n ups * cfields c f n ups us |-- node gv U c 2 nx.
Proof.
  intros gv U c nx f n ups us (H1 & H2 & H3 & H4 & H5).
  unfold node. cbn [obj_body]. Exists f n ups us.
  unfold crest, cfields.
  destruct (zeq n 0).
  - rewrite (H5 e). entailer!.
  - entailer!.
Qed.

Lemma node2_cnode : forall gv U c, node gv U c 2 (next_of c U) |--
  EX f : val, EX n : Z, EX ups : val, EX us : list val, cnode U c f n ups us.
Proof.
  intros. sep_apply (node2_split gv U c (next_of c U)). Intros f n ups us.
  Exists f n ups us. unfold cnode. entailer!.
Qed.

Lemma cnode_node : forall gv U c f n ups us, cnode U c f n ups us |-- node gv U c 2 (next_of c U).
Proof.
  intros. unfold cnode. Intros. apply node2_join; auto.
Qed.

Lemma cnode_mono : forall U U' c f n ups us, grows U U' -> U_ok U' -> In c (map fst U) ->
  cnode U c f n ups us |-- cnode U' c f n ups us.
Proof.
  intros U U' c f n ups us Hg [Hnd _] Hc. unfold cnode, cprops. Intros.
  rewrite (next_of_grows c U U') by auto.
  assert (Hi : incl U U') by (apply grows_incl; auto).
  entailer!.
  eapply Forall_impl; [|eassumption]. intros p [Hp|Hp]; [left; auto | right; auto].
Qed.

Lemma vmw_c_unlend : forall gv U js t stk c f n ups us, In (c, 2) U ->
  vmw gv U [c] js t stk * cnode U c f n ups us |-- vmw gv U [] js t stk.
Proof.
  intros. sep_apply (cnode_node gv U c f n ups us).
  sep_apply (vmw_unlend gv U [] js t stk c 2 H). apply derives_refl.
Qed.

(* what stays outside the frame view: c's rest (the frame's closure is
   c) or c's node *)
Definition cother (U : universe) (c f0 : val) (n : Z) (ups : val) (us : list val) (cl : val) : mpred :=
  if Val.eq cl c then crest c (next_of c U) n ups else cnode U c f0 n ups us.

Definition cwand (gv : globals) (U : universe) (js : list Z) (t : Z) (stk : list (reptype tValue))
    (c f0 : val) (n : Z) (ups : val) (us : list val)
    (cl fcl : val) (ncl : Z) (upscl : val) (uscl : list val)
    (bs : list Z) (cap : Z) (code : val) (vals : list (reptype tValue)) (vcap : Z) (varr : val) : mpred :=
  ALL pos' : Z, !! (0 <= pos' <= Int.max_signed) -->
    (fr_fields gv js cl pos' t * cfields cl fcl ncl upscl uscl *
     fn_code fcl bs cap code vals vcap varr * cother U c f0 n ups us cl -*
     vmw gv U [c] js t stk * cnode U c f0 n ups us).

Lemma close_c : forall gv U js t stk c f0 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr pos',
  0 <= pos' <= Int.max_signed ->
  fr_fields gv js cl pos' t * cfields cl fcl ncl upscl uscl *
  fn_code fcl bs cap code vals vcap varr * cother U c f0 n ups us cl *
  cwand gv U js t stk c f0 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr
  |-- vmw gv U [c] js t stk * cnode U c f0 n ups us.
Proof.
  intros. unfold cwand. eapply derives_trans.
  { apply sepcon_derives; [apply derives_refl|]. apply allp_left with pos'. rewrite prop_imp by auto.
    apply derives_refl. }
  apply modus_ponens_wand.
Qed.

Definition open_facts (gv : globals) (U : universe) (js : list Z) (t : Z) (c f0 : val) (n : Z)
    (ups : val) (us : list val) (cl : val) (pos : Z) (fcl : val) (ncl : Z) (upscl : val)
    (uscl : list val) (bs : list Z) (cap : Z) : Prop :=
  In (cl, 2) U /\ 0 <= pos <= Int.max_signed /\ isptr (stack_slot gv t) /\
  0 <= jtop js <= t /\ Forall (fun j => 0 <= j <= jtop js) js /\
  cprops U fcl ncl upscl uscl /\
  (cl = c -> fcl = f0 /\ ncl = n /\ upscl = ups /\ uscl = us) /\
  Zlength bs <= cap <= Int.max_signed /\ Forall (fun x => 0 <= x <= Byte.max_unsigned) bs.

Lemma open_c : forall gv U js t stk c f0 n ups us, js <> [] -> In (c, 2) U ->
  vmw gv U [c] js t stk * cnode U c f0 n ups us |--
  EX cl : val, EX pos : Z, EX fcl : val, EX ncl : Z, EX upscl : val, EX uscl : list val,
  EX bs : list Z, EX cap : Z, EX code : val, EX vals : list (reptype tValue), EX vcap : Z, EX varr : val,
   !! open_facts gv U js t c f0 n ups us cl pos fcl ncl upscl uscl bs cap &&
   (fr_fields gv js cl pos t * cfields cl fcl ncl upscl uscl * fn_code fcl bs cap code vals vcap varr *
    cother U c f0 n ups us cl *
    cwand gv U js t stk c f0 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr).
Proof.
  intros gv U js t stk c f0 n ups us Hjs Hc.
  assert_PROP (cprops U f0 n ups us) as Hcp by (unfold cnode; entailer!).
  unfold vmw at 1, vm_state at 1. Intros frs gl st ini os.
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
  assert (HL0 : lent_ok U [c]) by auto.
  assert (Hsorted : forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) by auto.
  assert (Hall : Forall (fun j => 0 <= j <= t) js) by auto.
  assert (Hj : 0 <= Znth i js <= t).
  { rewrite Forall_forall in Hall. apply Hall. apply Znth_In. lia. }
  assert (Hfa : Forall (fun j => 0 <= j <= Znth i js) js).
  { rewrite Forall_forall. intros x Hx. apply In_Znth in Hx. destruct Hx as [a [Ha Ex]]. subst x.
    split; [rewrite Forall_forall in Hall; apply Hall; apply Znth_In; lia|]. apply Hsorted. lia. }
  assert_PROP (field_compatible tVM [] (gv _vm)) as FC by entailer!.
  assert (Hst : isptr (stack_slot gv t)) by (apply stack_slot_isptr; auto).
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
  destruct (Val.eq cl c) as [Ec|Nc].
  - (* the frame's closure is c *)
    subst cl.
    destruct Hcp as (Hf0 & Hn0 & Hl0 & Hu0 & Hz0).
    assert (Hf0c : f0 <> c) by (eapply vh_kind_ne; eauto; lia).
    assert (Hf0o : ~ In f0 ([c] ++ map fst os)).
    { eapply vh_not_lent with (k := 3); eauto; try lia. right. simpl. intros [E|[]]. congruence. }
    rewrite (vh_lend gv U ([c] ++ map fst os) f0 3) by auto.
    sep_apply (vw_fn gv U f0 (next_of f0 U)). Intros bs cap code vals vcap varr.
    unfold cnode at 1. Intros.
    Exists c pos f0 n ups us bs cap code vals vcap varr.
    unfold cother. rewrite if_true by auto.
    apply andp_right.
    { apply prop_right. unfold open_facts.
      split; [auto|]. split; [lia|]. split; [auto|]. split; [unfold jtop; fold i; lia|].
      split; [unfold jtop; fold i; auto|]. split; [unfold cprops; repeat split; auto; try lia|].
      split; [intros _; repeat split|]. split; [lia | auto]. }
    unfold fr_fields, jtop. fold i.
    cancel.
    unfold cwand. apply allp_right; intro pos'.
    apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Hp'.
    rewrite <- wand_sepcon_adjoint.
    unfold cother. rewrite if_true by auto.
    sep_apply (modus_ponens_wand (fn_code f0 bs cap code vals vcap varr) (node gv U f0 3 (next_of f0 U))).
    unfold vmw, vm_state.
    Exists (upd_Znth i frs (c, (vint pos', stack_slot gv (Znth i js)))) gl st ini os.
    vm_unf.
    rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
    rewrite <- (focus_elem_upd Ews tFrame 64 i frs) by auto.
    change (field_address (tarray tFrame 64) [ArraySubsc i] (field_address tVM (DOT _frames) (gv _vm)))
      with (fptr gv js).
    unfold_data_at (data_at Ews tFrame _ (fptr gv js)).
    rewrite (vh_lend gv U ([c] ++ map fst os) f0 3) by auto.
    unfold cnode, cprops.
    entailer!.
    + split; [rewrite upd_Znth_Zlength; lia|].
      intros a Ha. destruct (Z.eq_dec a (Zlength js - 1)) as [->|Hne].
      * rewrite upd_Znth_same by lia. unfold frame_in. split; auto. split; auto. exists pos'; split; auto.
      * rewrite upd_Znth_diff by lia. auto.
    + unfold fr_fields, jtop. cancel.
  - (* another closure: lent too *)
    assert (Hcl' : ~ In cl ([c] ++ map fst os)).
    { eapply vh_not_lent with (k := 2); eauto; try lia. right. simpl. intros [E|[]]. congruence. }
    rewrite (vh_lend gv U ([c] ++ map fst os) cl 2) by auto.
    sep_apply (node2_split gv U cl (next_of cl U)). Intros fcl ncl upscl uscl.
    match goal with H : cprops U fcl ncl upscl uscl |- _ => rename H into Hcpl end.
    assert (Hfcl : In (fcl, 3) U) by (destruct Hcpl; auto).
    assert (Hf : ~ In fcl (cl :: [c] ++ map fst os)).
    { intros [E|E]; [ eapply (vh_kind_ne U fcl 3 cl 2); eauto; lia |].
      revert E. eapply vh_not_lent with (k := 3); eauto; try lia.
      right. simpl. intros [E|[]]. eapply (vh_kind_ne U fcl 3 c 2); eauto; lia. }
    rewrite (vh_lend gv U (cl :: [c] ++ map fst os) fcl 3) by auto.
    sep_apply (vw_fn gv U fcl (next_of fcl U)). Intros bs cap code vals vcap varr.
    Exists cl pos fcl ncl upscl uscl bs cap code vals vcap varr.
    unfold cother. rewrite if_false by auto.
    apply andp_right.
    { apply prop_right. unfold open_facts.
      split; [auto|]. split; [lia|]. split; [auto|]. split; [unfold jtop; fold i; lia|].
      split; [unfold jtop; fold i; auto|]. split; [auto|].
      split; [intros E; contradiction|]. split; [lia | auto]. }
    unfold fr_fields, jtop. fold i.
    cancel.
    unfold cwand. apply allp_right; intro pos'.
    apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Hp'.
    rewrite <- wand_sepcon_adjoint.
    unfold cother. rewrite if_false by auto.
    sep_apply (modus_ponens_wand (fn_code fcl bs cap code vals vcap varr) (node gv U fcl 3 (next_of fcl U))).
    sep_apply (node2_join gv U cl (next_of cl U) fcl ncl upscl uscl Hcpl).
    unfold vmw, vm_state.
    Exists (upd_Znth i frs (cl, (vint pos', stack_slot gv (Znth i js)))) gl st ini os.
    vm_unf.
    rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
    rewrite <- (focus_elem_upd Ews tFrame 64 i frs) by auto.
    change (field_address (tarray tFrame 64) [ArraySubsc i] (field_address tVM (DOT _frames) (gv _vm)))
      with (fptr gv js).
    unfold_data_at (data_at Ews tFrame _ (fptr gv js)).
    rewrite (vh_lend gv U ([c] ++ map fst os) cl 2) by auto.
    rewrite (vh_lend gv U (cl :: [c] ++ map fst os) fcl 3) by auto.
    entailer!.
    + split; [rewrite upd_Znth_Zlength; lia|].
      intros a Ha. destruct (Z.eq_dec a (Zlength js - 1)) as [->|Hne].
      * rewrite upd_Znth_same by lia. unfold frame_in. split; auto. split; auto. exists pos'; split; auto.
      * rewrite upd_Znth_diff by lia. auto.
    + unfold fr_fields, jtop. cancel.
Qed.

(* ---------- the views the loop body uses ---------- *)

Definition oc_rest (gv : globals) (js : list Z) (t : Z) (cl : val) (ncl : Z) (upscl : val)
    (uscl : list val) (fcl : val) (vals : list (reptype tValue)) (vcap : Z) (varr : val) : mpred :=
  field_at Ews tFrame (DOT _slots) (stack_slot gv (jtop js)) (fptr gv js) *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
  field_at Ews tClosure (DOT _upvalueCount) (vint ncl) cl *
  field_at Ews tClosure (DOT _upvalues) upscl cl *
  (if zeq ncl 0 then emp else data_at Ews (tarray (tptr tUpvalue) ncl) uscl upscl) *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) fcl *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fcl *
  vals_at vcap vals varr.

Lemma open_fc : forall gv js cl pos t fcl ncl upscl uscl bs cap code vals vcap varr,
  fr_fields gv js cl pos t * cfields cl fcl ncl upscl uscl * fn_code fcl bs cap code vals vcap varr =
  frame_code (fptr gv js) cl fcl pos bs cap code Ews *
  oc_rest gv js t cl ncl upscl uscl fcl vals vcap varr.
Proof.
  intros. unfold fr_fields, cfields, fn_code, frame_code, oc_rest. apply pred_ext; cancel.
Qed.

(* the closure c's upvalues field, out of its node *)
Lemma cnode_ups : forall U c f n ups us,
  cnode U c f n ups us |-- field_at Ews tClosure (DOT _upvalues) ups c *
    (field_at Ews tClosure (DOT _upvalues) ups c -* cnode U c f n ups us).
Proof.
  intros. assert_PROP (cprops U f n ups us) as Hp by (unfold cnode; entailer!).
  unfold cnode at 1, cfields at 1. Intros.
  eapply derives_trans with (@field_at CompSpecs Ews tClosure (DOT _upvalues) ups c *
    (crest c (next_of c U) n ups * @field_at CompSpecs Ews tClosure (DOT _function) f c *
     @field_at CompSpecs Ews tClosure (DOT _upvalueCount) (vint n) c *
     (if zeq n 0 then emp else @data_at CompSpecs Ews (tarray (tptr tUpvalue) n) us ups))).
  { cancel. }
  apply sepcon_derives; [apply derives_refl|].
  rewrite <- wand_sepcon_adjoint. unfold cnode, cfields. entailer!.
Qed.

(* the closure c's count field and upvalue array, out of its node *)
Lemma cnode_arr : forall U c f n ups us, n <> 0 ->
  cnode U c f n ups us |-- !! cprops U f n ups us &&
    (field_at Ews tClosure (DOT _upvalues) ups c *
     data_at Ews (tarray (tptr tUpvalue) n) us ups *
     (ALL us' : list val, !! (Zlength us' = n /\ Forall (null_or U 7) us') -->
        (field_at Ews tClosure (DOT _upvalues) ups c *
         data_at Ews (tarray (tptr tUpvalue) n) us' ups -* cnode U c f n ups us'))).
Proof.
  intros U c f n ups us Hn. assert_PROP (cprops U f n ups us) as Hp by (unfold cnode; entailer!).
  unfold cnode at 1, cfields at 1. Intros. rewrite if_false by auto.
  apply andp_right; [apply prop_right; auto|].
  cancel.
  apply allp_right; intro us'.
  apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros [Hl Hf].
  rewrite <- wand_sepcon_adjoint.
  unfold cnode, cfields, cprops in *. rewrite if_false by auto.
  destruct Hp as (? & ? & ? & ? & ?).
  entailer!.
Qed.

Lemma lent1 : forall q h, data_at Ews tObj h q |-- lent_hdrs [(q, h)].
Proof. intros. unfold lent_hdrs. simpl. rewrite sepcon_emp. apply derives_refl. Qed.

Lemma lent1' : forall q h, lent_hdrs [(q, h)] |-- data_at Ews tObj h q.
Proof. intros. unfold lent_hdrs. simpl. rewrite sepcon_emp. apply derives_refl. Qed.

(* c's header, out of its node and back *)
Lemma cnode_hdr : forall U c f n ups us,
  cnode U c f n ups us |-- data_at Ews tObj (vint 2, next_of c U) c *
    (data_at Ews tObj (vint 2, next_of c U) c -* cnode U c f n ups us).
Proof.
  intros. assert_PROP (cprops U f n ups us) as Hp by (unfold cnode; entailer!).
  unfold cnode at 1, crest at 1. Intros.
  eapply derives_trans with (@data_at CompSpecs Ews tObj (vint 2, next_of c U) c *
    (malloc_token Ews (tarray (obj_type 2) 1) c * spacer Ews 36 40 c *
     (if zeq n 0 then emp else malloc_token Ews (tarray (tptr tUpvalue) n) ups) *
     cfields c f n ups us)).
  { cancel. }
  apply sepcon_derives; [apply derives_refl|].
  rewrite <- wand_sepcon_adjoint. unfold cnode, crest. entailer!.
Qed.

(* a function's upvalueCount and header, out of its node (newClosure) *)
Lemma fn_uc : forall gv U f nx, node gv U f 3 nx |-- EX uc : Z, !! (0 <= uc <= 256) &&
  (field_at Ews tFunction (DOT _upvalueCount) (vint uc) f * data_at Ews tObj (vint 3, nx) f *
   (field_at Ews tFunction (DOT _upvalueCount) (vint uc) f * data_at Ews tObj (vint 3, nx) f -*
    node gv U f 3 nx)).
Proof.
  intros. unfold node at 1. cbn [obj_body].
  Intros ar uc nm bs ls cap code lines vals vcap varr. unfold fun_body at 1. Intros.
  Exists uc. apply andp_right; [apply prop_right; lia|].
  cancel.
  rewrite <- wand_sepcon_adjoint.
  unfold node. cbn [obj_body]. Exists ar uc nm bs ls cap code lines vals vcap varr.
  unfold fun_body. entailer!.
Qed.

Lemma close_cu : forall gv U js t stk c f0 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr pos',
  0 <= pos' <= Int.max_signed ->
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) *
  field_at Ews tFrame (DOT _ip) (vint pos') (fptr gv js) *
  field_at Ews tFrame (DOT _slots) (stack_slot gv (jtop js)) (fptr gv js) *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
  field_at Ews tClosure (DOT _function) fcl cl *
  field_at Ews tClosure (DOT _upvalueCount) (vint ncl) cl *
  field_at Ews tClosure (DOT _upvalues) upscl cl *
  (if zeq ncl 0 then emp else data_at Ews (tarray (tptr tUpvalue) ncl) uscl upscl) *
  fn_code fcl bs cap code vals vcap varr * cother U c f0 n ups us cl *
  cwand gv U js t stk c f0 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr
  |-- vmw gv U [c] js t stk * cnode U c f0 n ups us.
Proof.
  intros. eapply derives_trans; [|apply (close_c gv U js t stk c f0 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr pos'); auto].
  unfold fr_fields, cfields. cancel.
Qed.

Lemma close_cu_nz : forall gv U js t stk c f0 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr pos',
  0 <= pos' <= Int.max_signed -> ncl <> 0 ->
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) *
  field_at Ews tFrame (DOT _ip) (vint pos') (fptr gv js) *
  field_at Ews tFrame (DOT _slots) (stack_slot gv (jtop js)) (fptr gv js) *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
  field_at Ews tClosure (DOT _function) fcl cl *
  field_at Ews tClosure (DOT _upvalueCount) (vint ncl) cl *
  field_at Ews tClosure (DOT _upvalues) upscl cl *
  data_at Ews (tarray (tptr tUpvalue) ncl) uscl upscl *
  fn_code fcl bs cap code vals vcap varr * cother U c f0 n ups us cl *
  cwand gv U js t stk c f0 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr
  |-- vmw gv U [c] js t stk * cnode U c f0 n ups us.
Proof.
  intros. eapply derives_trans; [|apply (close_cu gv U js t stk c f0 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr pos'); auto].
  rewrite if_false by auto. cancel.
Qed.

(* the closure c's count, out of its node *)
Lemma cnode_cnt : forall U c f n ups us,
  cnode U c f n ups us |-- !! cprops U f n ups us &&
    (field_at Ews tClosure (DOT _upvalueCount) (vint n) c *
    (field_at Ews tClosure (DOT _upvalueCount) (vint n) c -* cnode U c f n ups us)).
Proof.
  intros. assert_PROP (cprops U f n ups us) as Hp by (unfold cnode; entailer!).
  apply andp_right; [apply prop_right; auto|].
  unfold cnode at 1, cfields at 1. Intros.
  eapply derives_trans with (@field_at CompSpecs Ews tClosure (DOT _upvalueCount) (vint n) c *
    (crest c (next_of c U) n ups * @field_at CompSpecs Ews tClosure (DOT _function) f c *
     @field_at CompSpecs Ews tClosure (DOT _upvalues) ups c *
     (if zeq n 0 then emp else @data_at CompSpecs Ews (tarray (tptr tUpvalue) n) us ups))).
  { cancel. }
  apply sepcon_derives; [apply derives_refl|].
  rewrite <- wand_sepcon_adjoint. unfold cnode, cfields. entailer!.
Qed.

Lemma cnode_arr_close : forall U c f n (ups : val) (us' : list val),
  Zlength us' = n -> Forall (null_or U 7) us' ->
  field_at Ews tClosure (DOT _upvalues) ups c *
  data_at Ews (tarray (tptr tUpvalue) n) us' ups *
  (ALL us'' : list val, !! (Zlength us'' = n /\ Forall (null_or U 7) us'') -->
     (field_at Ews tClosure (DOT _upvalues) ups c *
      data_at Ews (tarray (tptr tUpvalue) n) us'' ups -* cnode U c f n ups us''))
  |-- cnode U c f n ups us'.
Proof.
  intros. eapply derives_trans.
  { apply sepcon_derives; [apply derives_refl|]. apply allp_left with us'.
    rewrite prop_imp by auto. apply derives_refl. }
  apply modus_ponens_wand.
Qed.

Lemma cother_ne : forall U c f n ups us cl, cl <> c ->
  cother U c f n ups us cl = cnode U c f n ups us.
Proof. intros. unfold cother. rewrite if_false by auto. reflexivity. Qed.

Lemma U_ok_cons' : forall U q k, U_ok U -> isptr q -> ~ In q (map fst U) -> 0 <= k <= 7 ->
  U_ok ((q, k) :: U).
Proof.
  intros U q k [Hnd Hf] Hq Hn Hk. split.
  - simpl. constructor; auto.
  - constructor; auto.
Qed.

Lemma Forall_vin_cons' : forall U q k stk, Forall (value_in U) stk ->
  Forall (value_in ((q, k) :: U)) stk.
Proof.
  intros. eapply Forall_impl; [| eassumption]. intros v Hv.
  eapply value_in_mono; [| exact Hv]. apply grows_incl, grows_cons.
Qed.

Lemma null_or_mono : forall U U' us, incl U U' -> Forall (null_or U 7) us -> Forall (null_or U' 7) us.
Proof. intros. eapply Forall_impl; [|eassumption]. intros p [Hp|Hp]; [left; auto | right; auto]. Qed.

Lemma nm_cell_fold : forall bs pos vals varr ty bv fv ov k nx,
  andb (pos <? Zlength bs) (Znth pos bs <? Zlength vals) = true ->
  data_at Ews tValue (vint ty, (bv, (fv, ov))) (offset_val (sizeof tValue * Znth pos bs) varr) *
  (if zeq ty 3 then data_at Ews tObj (vint k, nx) ov else emp) |--
  nm_cell bs pos vals varr ty bv fv ov k nx.
Proof. intros. unfold nm_cell. rewrite H. apply derives_refl. Qed.

Lemma nm_cell_unfold : forall bs pos vals varr ty bv fv ov k nx,
  andb (pos <? Zlength bs) (Znth pos bs <? Zlength vals) = true ->
  nm_cell bs pos vals varr ty bv fv ov k nx |--
  data_at Ews tValue (vint ty, (bv, (fv, ov))) (offset_val (sizeof tValue * Znth pos bs) varr) *
  (if zeq ty 3 then data_at Ews tObj (vint k, nx) ov else emp).
Proof. intros. unfold nm_cell. rewrite H. apply derives_refl. Qed.
