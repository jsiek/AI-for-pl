(* body_run, the upvalue cases: the frame's closure with its upvalue array,
   the object list and the open chain out of the VM (readUpvalue), and an
   upvalue's location *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Definition up_fields (gv : globals) (U : universe) (js : list Z) (cl : val) (pos : Z) (f : val) (n : Z)
    (ups : val) (us : list val) : mpred :=
  data_at Ews tObj (vint 2, next_of cl U) cl *
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) *
  field_at Ews tFrame (DOT _ip) (vint pos) (fptr gv js) *
  field_at Ews tClosure (DOT _function) f cl *
  field_at Ews tClosure (DOT _upvalueCount) (vint n) cl *
  field_at Ews tClosure (DOT _upvalues) ups cl *
  (if zeq n 0 then emp else data_at Ews (tarray (tptr tUpvalue) n) us ups).

Lemma node2_up : forall gv U cl nx,
  node gv U cl 2 nx |-- EX f : val, EX n : Z, EX ups : val, EX us : list val,
    !! (In (f, 3) U /\ 0 <= n <= 256 /\ Zlength us = n /\ Forall (null_or U 7) us /\
        (n = 0 -> ups = nullval)) &&
    (data_at Ews tObj (vint 2, nx) cl *
     field_at Ews tClosure (DOT _function) f cl *
     field_at Ews tClosure (DOT _upvalueCount) (vint n) cl *
     field_at Ews tClosure (DOT _upvalues) ups cl *
     (if zeq n 0 then emp else data_at Ews (tarray (tptr tUpvalue) n) us ups) *
     (data_at Ews tObj (vint 2, nx) cl *
      field_at Ews tClosure (DOT _function) f cl *
      field_at Ews tClosure (DOT _upvalueCount) (vint n) cl *
      field_at Ews tClosure (DOT _upvalues) ups cl *
      (if zeq n 0 then emp else data_at Ews (tarray (tptr tUpvalue) n) us ups) -*
      node gv U cl 2 nx)).
Proof.
  intros. unfold node at 1. cbn [obj_body]. Intros f n ups us.
  Exists f n ups us.
  destruct (Z.eq_dec n 0) as [E0|E0].
  - rewrite !if_true by auto. Intros.
    apply andp_right; [apply prop_right; repeat split; auto; lia |].
    cancel. rewrite <- wand_sepcon_adjoint.
    unfold node. cbn [obj_body]. Exists f n ups us. rewrite if_true by auto. entailer!.
  - rewrite !if_false by auto.
    apply andp_right; [apply prop_right; repeat split; auto; try lia; intro; contradiction |].
    cancel. rewrite <- wand_sepcon_adjoint.
    unfold node. cbn [obj_body]. Exists f n ups us. rewrite if_false by auto. entailer!.
Qed.

(* the frame's closure (all its fields) and function lent out of the VM,
   the object list and the open chain open *)
Definition up_wand (gv : globals) (U : universe) (js : list Z) (t : Z) (stk : list (reptype tValue))
    (cl f : val) (n : Z) (ups : val) (us : list val) (os : list (val * Z)) : mpred :=
  ALL pos' : Z, !! (0 <= pos' <= Int.max_signed) -->
    (up_fields gv U js cl pos' f n ups us * node gv U f 3 (next_of f U) *
     objlist_l gv U (f :: cl :: map fst os) U * open_chain gv U os (head_ptr os) -*
     vmw gv U [] js t stk).

Lemma vw_up : forall gv U js t stk, js <> [] ->
  vmw gv U [] js t stk |-- EX cl : val, EX pos : Z, EX f : val, EX n : Z, EX ups : val,
    EX us : list val, EX os : list (val * Z),
   !! (In (cl, 2) U /\ In (f, 3) U /\ 0 <= pos <= Int.max_signed /\ 0 <= n <= 256 /\
       Zlength us = n /\ Forall (null_or U 7) us /\ (n = 0 -> ups = nullval) /\ U_ok U) &&
   (up_fields gv U js cl pos f n ups us * node gv U f 3 (next_of f U) *
    objlist_l gv U (f :: cl :: map fst os) U * open_chain gv U os (head_ptr os) *
    up_wand gv U js t stk cl f n ups us os).
Proof.
  intros gv U js t stk Hjs. unfold up_wand.
  unfold vmw, vm_state. Intros frs gl st ini os.
  assert (Hn : 1 <= Zlength js <= 64).
  { destruct js; [congruence|]. rewrite Zlength_cons in *. pose proof (Zlength_nonneg js). lia. }
  set (i := Zlength js - 1) in *.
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
  sep_apply (node2_up gv U cl (next_of cl U)). Intros f n ups us.
  assert (Hf : ~ In f (cl :: [] ++ map fst os)).
  { intros [E|E]; [ eapply (vh_kind_ne U f 3 cl 2); eauto; lia |].
    revert E. eapply vh_not_lent with (k := 3); eauto; try lia; auto. }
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
  Exists cl pos f n ups us os.
  apply andp_right.
  { apply prop_right. repeat split; auto; try rep_lia.
    all: unfold U_ok in HU; tauto. }
  unfold up_fields.
  change (f :: cl :: [] ++ map fst os) with (f :: cl :: map fst os).
  cancel.
  apply allp_right; intro pos'.
  apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Hp'.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (modus_ponens_wand
    (data_at Ews tObj (vint 2, next_of cl U) cl *
     field_at Ews tClosure (DOT _function) f cl *
     field_at Ews tClosure (DOT _upvalueCount) (vint n) cl *
     field_at Ews tClosure (DOT _upvalues) ups cl *
     (if zeq n 0 then emp else data_at Ews (tarray (tptr tUpvalue) n) us ups))
    (node gv U cl 2 (next_of cl U))).
  Exists (upd_Znth i frs (cl, (vint pos', stack_slot gv (Znth i js)))) gl st ini os.
  rewrite (vh_lend gv U ([] ++ map fst os) cl 2) by auto.
  rewrite (vh_lend gv U (cl :: [] ++ map fst os) f 3) by auto.
  change (f :: cl :: [] ++ map fst os) with (f :: cl :: map fst os).
  vm_unf.
  rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
  rewrite <- (focus_elem_upd Ews tFrame 64 i frs) by auto.
  change (field_address (tarray tFrame 64) [ArraySubsc i] (field_address tVM (DOT _frames) (gv _vm)))
    with (fptr gv js).
  unfold_data_at (data_at Ews tFrame _ (fptr gv js)).
  entailer!.
  all: repeat split; try (rewrite upd_Znth_Zlength; lia).
  all: try (intros a Ha; destruct (Z.eq_dec a (Zlength js - 1)) as [->|Hne];
         [ rewrite upd_Znth_same by lia; unfold frame_in; split; auto; split; auto; exists pos'; split; auto
         | rewrite upd_Znth_diff by lia; auto ]).
Qed.

Lemma up_close : forall gv U js t stk cl pos f n ups us os, 0 <= pos <= Int.max_signed ->
  data_at Ews tObj (vint 2, next_of cl U) cl *
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) *
  field_at Ews tFrame (DOT _ip) (vint pos) (fptr gv js) *
  field_at Ews tClosure (DOT _function) f cl *
  field_at Ews tClosure (DOT _upvalueCount) (vint n) cl *
  field_at Ews tClosure (DOT _upvalues) ups cl *
  (if zeq n 0 then emp else data_at Ews (tarray (tptr tUpvalue) n) us ups) *
  node gv U f 3 (next_of f U) *
  objlist_l gv U (f :: cl :: map fst os) U * open_chain gv U os (head_ptr os) *
  up_wand gv U js t stk cl f n ups us os
  |-- vmw gv U [] js t stk.
Proof.
  intros. unfold up_wand. eapply derives_trans.
  { apply sepcon_derives; [apply derives_refl|]. apply allp_left with pos. rewrite prop_imp by auto.
    apply derives_refl. }
  eapply derives_trans; [| apply (modus_ponens_wand (up_fields gv U js cl pos f n ups us *
     node gv U f 3 (next_of f U) * objlist_l gv U (f :: cl :: map fst os) U *
     open_chain gv U os (head_ptr os)))].
  unfold up_fields. cancel.
Qed.

Lemma up_fields_out : forall gv U js cl pos f n ups us,
  up_fields gv U js cl pos f n ups us |--
  data_at Ews tObj (vint 2, next_of cl U) cl *
  field_at Ews tFrame (DOT _closure) cl (fptr gv js) *
  field_at Ews tFrame (DOT _ip) (vint pos) (fptr gv js) *
  field_at Ews tClosure (DOT _function) f cl *
  field_at Ews tClosure (DOT _upvalueCount) (vint n) cl *
  field_at Ews tClosure (DOT _upvalues) ups cl *
  (if zeq n 0 then emp else data_at Ews (tarray (tptr tUpvalue) n) us ups).
Proof. intros. unfold up_fields. cancel. Qed.

Lemma null_or_pn : forall U us, U_ok U -> Forall (null_or U 7) us -> Forall is_pointer_or_null us.
Proof.
  intros U us HU H. eapply Forall_impl; [|exact H]. intros a [E|E].
  - subst; simpl; auto.
  - pose proof (vh_U_ptr U a 7 HU E). destruct a; try contradiction; simpl; auto.
Qed.

Lemma up_in : forall U us i, Forall (null_or U 7) us -> 0 <= i < Zlength us ->
  Znth i us <> nullval -> In (Znth i us, 7) U.
Proof.
  intros U us i H Hi Hn. rewrite Forall_forall in H.
  destruct (H (Znth i us) (Znth_In i us Hi)) as [E|E]; [contradiction | exact E].
Qed.

Lemma up_valid : forall gv U os f cl u, U_ok U -> In (u, 7) U -> In (f, 3) U -> In (cl, 2) U ->
  objlist_l gv U (f :: cl :: map fst os) U * open_chain gv U os (head_ptr os) |-- valid_pointer u.
Proof.
  intros gv U os f cl u HU Hu Hf Hcl.
  destruct (in_dec Val.eq u (map fst os)) as [Hi|Hi].
  - apply sepcon_valid_pointer2. sep_apply (vh_open_in gv U os (head_ptr os) u Hi). Intros h.
    apply sepcon_valid_pointer1. apply data_at_valid_ptr; [auto | simpl; computable].
  - apply sepcon_valid_pointer1. eapply objlist_l_valid; eauto.
    + simpl. intros [E|[E|E]].
      * exact (vh_kind_ne U u 7 f 3 HU Hu Hf ltac:(lia) (eq_sym E)).
      * exact (vh_kind_ne U u 7 cl 2 HU Hu Hcl ltac:(lia) (eq_sym E)).
      * contradiction.
    + destruct HU; auto.
Qed.

Lemma fc_fold : forall p cl fn pos bs cap code sh,
  field_at Ews tFrame (DOT _closure) cl p * field_at Ews tFrame (DOT _ip) (vint pos) p *
  field_at Ews tClosure (DOT _function) fn cl *
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn *
  field_at Ews tFunction (DOT _chunk DOT _code) code fn * code_at sh cap bs code |--
  frame_code p cl fn pos bs cap code sh.
Proof. intros. unfold frame_code. cancel. Qed.

Lemma fc_unfold : forall p cl fn pos bs cap code sh,
  frame_code p cl fn pos bs cap code sh |--
  field_at Ews tFrame (DOT _closure) cl p * field_at Ews tFrame (DOT _ip) (vint pos) p *
  field_at Ews tClosure (DOT _function) fn cl *
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn *
  field_at Ews tFunction (DOT _chunk DOT _code) code fn * code_at sh cap bs code.
Proof. intros. unfold frame_code. cancel. Qed.

Definition fn_consts (fn : val) (vals : list (reptype tValue)) (vcap : Z) (varr : val) : mpred :=
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) fn *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn *
  vals_at vcap vals varr.

Lemma fn_code_out : forall fn bs cap code vals vcap varr,
  fn_code fn bs cap code vals vcap varr |--
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn *
  field_at Ews tFunction (DOT _chunk DOT _code) code fn * code_at Ews cap bs code *
  fn_consts fn vals vcap varr.
Proof. intros. unfold fn_code, fn_consts. cancel. Qed.

Lemma fn_code_in : forall fn bs cap code vals vcap varr,
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn *
  field_at Ews tFunction (DOT _chunk DOT _code) code fn * code_at Ews cap bs code *
  fn_consts fn vals vcap varr |-- fn_code fn bs cap code vals vcap varr.
Proof. intros. unfold fn_code, fn_consts. cancel. Qed.

(* ---------- an upvalue's location ---------- *)

Lemma oc_loc : forall gv U os p u, In u (map fst os) ->
  open_chain gv U os p |-- EX i : Z, !! (0 <= i < 16384) &&
    (field_at Ews tUpvalue (DOT _location) (stack_slot gv i) u *
     (field_at Ews tUpvalue (DOT _location) (stack_slot gv i) u -* open_chain gv U os p)).
Proof.
  intros gv U os. induction os as [|[u' i] os IH]; intros p u Hin; simpl in Hin |- *.
  - contradiction.
  - Intros c. destruct Hin as [<-|Hin].
    + Exists i. apply andp_right; [apply prop_right; lia|].
      cancel. rewrite <- wand_sepcon_adjoint. Exists c. entailer!.
    + sep_apply (IH (head_ptr os) u Hin). Intros j. Exists j.
      apply andp_right; [apply prop_right; lia|].
      cancel. rewrite <- wand_sepcon_adjoint.
      sep_apply (modus_ponens_wand (field_at Ews tUpvalue (DOT _location) (stack_slot gv j) u)
                   (open_chain gv U os (head_ptr os))).
      Exists c. entailer!.
Qed.

(* the closed cell of an upvalue lent out of the list, any value of U *)
Definition up_cellw (gv : globals) (U : universe) (u loc : val) : mpred :=
  ALL v : reptype tValue, !! value_in U v --> (data_at Ews tValue v loc -* node gv U u 7 (next_of u U)).

Definition up_w (gv : globals) (U : universe) (js : list Z) (t : Z) (stk : list (reptype tValue))
    (u loc : val) (b : bool) : mpred :=
  if b then (field_at Ews tUpvalue (DOT _location) loc u -* vmw gv U [] js t stk)
  else (field_at Ews tUpvalue (DOT _location) loc u -*
        EX c : reptype tValue, !! value_in U c &&
          (vmw gv U [u] js t stk * data_at Ews tValue c loc * up_cellw gv U u loc)).

Lemma up_cellw_inst : forall gv U u loc c, value_in U c ->
  up_cellw gv U u loc |-- (data_at Ews tValue c loc -* node gv U u 7 (next_of u U)).
Proof.
  intros. unfold up_cellw. apply allp_left with c. rewrite prop_imp by auto. apply derives_refl.
Qed.

Lemma node7_wand : forall gv U u nx loc onx, is_pointer_or_null onx ->
  loc = field_address tUpvalue (DOT _closed) u ->
  malloc_token Ews (tarray (obj_type 7) 1) u * data_at Ews tObj (vint 7, nx) u *
  field_at Ews tUpvalue (DOT _location) loc u * field_at Ews tUpvalue (DOT _next) onx u |--
  ALL v : reptype tValue, !! value_in U v --> (data_at Ews tValue v loc -* node gv U u 7 nx).
Proof.
  intros gv U u nx loc onx Hon Eloc.
  apply allp_right; intro v.
  apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Hv.
  rewrite <- wand_sepcon_adjoint.
  unfold node. cbn [obj_body]. Exists loc v onx.
  subst loc. rewrite (field_at_data_at Ews tUpvalue (DOT _closed)). simpl nested_field_type.
  assert (Hd : field_address tUpvalue (DOT _closed) u = field_address tUpvalue (DOT _closed) u \/
               exists i, 0 <= i < 16384 /\ field_address tUpvalue (DOT _closed) u = stack_slot gv i)
    by (left; reflexivity).
  entailer!.
Qed.

Lemma up_loc : forall gv U js t stk u, In (u, 7) U ->
  vmw gv U [] js t stk |-- EX loc : val, EX b : bool,
    !! (if b then exists i, 0 <= i < 16384 /\ loc = stack_slot gv i
        else loc = field_address tUpvalue (DOT _closed) u) &&
    (field_at Ews tUpvalue (DOT _location) loc u * up_w gv U js t stk u loc b).
Proof.
  intros gv U js t stk u Hu. unfold vmw, vm_state. Intros frs gl st ini os.
  assert (HU : U_ok U) by auto.
  assert (Hnd : NoDup (map fst U)) by (destruct HU; auto).
  destruct (in_dec Val.eq u (map fst os)) as [Hi|Hi].
  - sep_apply (oc_loc gv U os (head_ptr os) u Hi). Intros i.
    Exists (stack_slot gv i) true. cbv beta iota.
    apply andp_right; [apply prop_right; exists i; auto|].
    unfold up_w. cancel. rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (field_at Ews tUpvalue (DOT _location) (stack_slot gv i) u)
                 (open_chain gv U os (head_ptr os))).
    unfold vmw, vm_state. Exists frs gl st ini os. entailer!.
  - assert (Hi' : ~ In u ([] ++ map fst os)) by (simpl; auto).
    rewrite (objlist_l_lend gv U ([] ++ map fst os) U u 7) by auto.
    unfold node at 1. cbn [obj_body]. Intros loc c nx.
    match goal with H : loc = _ \/ _ |- _ => destruct H as [Ec | [i [Hi2 Ei]]] end.
    + Exists loc false. cbv beta iota.
      apply andp_right; [apply prop_right; auto|].
      unfold up_w. cancel. rewrite <- wand_sepcon_adjoint.
      Exists c. apply andp_right; [apply prop_right; auto|].
      sep_apply (node7_wand gv U u (next_of u U) loc nx); auto.
      rewrite (field_at_data_at Ews tUpvalue (DOT _closed)). simpl nested_field_type.
      rewrite <- Ec.
      assert (Hlu : lent_ok U [u]).
      { split; [repeat constructor; simpl; tauto | repeat constructor; exists 7; split; [lia|auto]]. }
      assert (Hfu : Forall (fun q => ~ In q (map fst os)) [u]) by (repeat constructor; auto).
      unfold up_cellw, vmw, vm_state. Exists frs gl st ini os.
      change ([u] ++ map fst os) with (u :: [] ++ map fst os).
      entailer!.
    + Exists loc true. cbv beta iota.
      apply andp_right; [apply prop_right; exists i; auto|].
      unfold up_w. cancel. rewrite <- wand_sepcon_adjoint.
      unfold vmw, vm_state. Exists frs gl st ini os.
      rewrite (objlist_l_lend gv U ([] ++ map fst os) U u 7) by auto.
      unfold node. cbn [obj_body]. Exists loc c nx.
      assert (Hd : loc = field_address tUpvalue (DOT _closed) u \/
                   exists i, 0 <= i < 16384 /\ loc = stack_slot gv i) by (right; eauto).
      entailer!.
Qed.
