(* body_run, OP_EQUAL: both popped cells and both object headers (half
   shares, so possibly of one object) out of the VM at once *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* a temporary of type bool holds a bool (the typing of the environment) *)
Lemma temp_tc_bool {cs : compspecs} : forall Delta P Q R i v,
  Maps.PTree.get i (temp_types Delta) = Some tbool ->
  ENTAIL Delta, PROPx P (LOCALx (temp i v :: Q) (SEPx R)) |--
    !! (exists b : bool, v = Val.of_bool b).
Proof.
  intros Delta P Q R i v Hi.
  go_lowerx. apply prop_right.
  match goal with H : tc_environ _ _ |- _ => pose proof (tc_eval'_id_i _ _ _ _ H Hi) as Htc end.
  match goal with H1 : liftx and _ _ rho |- _ =>
    unfold_lift in H1; simpl in H1; destruct H1 as [Ev Hnu] end.
  rewrite <- Ev in Htc. specialize (Htc Hnu).
  destruct v; simpl in Htc; try contradiction.
  destruct Htc as [-> | ->]; [exists false | exists true]; reflexivity.
Qed.

Lemma value_in_split : forall U v, value_in U v -> exists z b f o,
  v = (vint z, (Val.of_bool b, (Vfloat f, o))) /\ 0 <= z <= 3 /\ is_pointer_or_null o /\
  (z = 3 -> exists k, In (o, k) U).
Proof.
  intros U [t [bv [n o]]] [[z [-> Hz]] [Hb [Hn [Ho Hk]]]].
  destruct n; simpl in Hn; try contradiction.
  destruct bv; simpl in Hb; try contradiction.
  destruct Hb as [-> | ->].
  - exists z, false, f, o. split; [reflexivity|]. split; [lia|]. split; [auto|].
    intro E. apply Hk. rewrite E. reflexivity.
  - exists z, true, f, o. split; [reflexivity|]. split; [lia|]. split; [auto|].
    intro E. apply Hk. rewrite E. reflexivity.
Qed.

Lemma hdr_split : forall (h : reptype tObj) o,
  data_at Ews tObj h o = data_at lsh' tObj h o * data_at rsh' tObj h o.
Proof. intros. symmetry. apply data_at_share_join. apply lr_join. Qed.

Lemma oc_focus2 : forall gv U os p u1 u2, u1 <> u2 -> In u1 (map fst os) -> In u2 (map fst os) ->
  open_chain gv U os p |--
    (data_at Ews tObj (vint 7, next_of u1 U) u1 * data_at Ews tObj (vint 7, next_of u2 U) u2) *
    (data_at Ews tObj (vint 7, next_of u1 U) u1 * data_at Ews tObj (vint 7, next_of u2 U) u2 -*
     open_chain gv U os p).
Proof.
  intros gv U os. induction os as [|[u' i] os IH]; intros p u1 u2 Hne H1 H2; simpl in H1, H2 |- *.
  - contradiction.
  - Intros c. destruct H1 as [<-|H1].
    + destruct H2 as [E|H2]; [congruence|].
      sep_apply (oc_focus gv U os (head_ptr os) u2 H2). cancel.
      rewrite <- wand_sepcon_adjoint.
      sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of u2 U) u2) (open_chain gv U os (head_ptr os))).
      Exists c. entailer!.
    + destruct H2 as [<-|H2].
      * sep_apply (oc_focus gv U os (head_ptr os) u1 H1). cancel.
        rewrite <- wand_sepcon_adjoint.
        sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of u1 U) u1) (open_chain gv U os (head_ptr os))).
        Exists c. entailer!.
      * sep_apply (IH (head_ptr os) u1 u2 Hne H1 H2). cancel.
        rewrite <- wand_sepcon_adjoint.
        sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of u1 U) u1 * data_at Ews tObj (vint 7, next_of u2 U) u2)
                     (open_chain gv U os (head_ptr os))).
        Exists c. entailer!.
Qed.

(* one object's header out of the open chain and the object list *)
Lemma S_hdr1 : forall gv U os o k, U_ok U -> In (o, k) U ->
  open_chain gv U os (head_ptr os) * objlist_l gv U (map fst os) U |--
  EX h : reptype tObj, data_at Ews tObj h o *
    (data_at Ews tObj h o -* open_chain gv U os (head_ptr os) * objlist_l gv U (map fst os) U).
Proof.
  intros gv U os o k HU Hin.
  assert (Hnd : NoDup (map fst U)) by (destruct HU; auto).
  destruct (in_dec Val.eq o (map fst os)) as [Hi|Hi].
  - sep_apply (oc_focus gv U os (head_ptr os) o Hi).
    Exists (vint 7, next_of o U). cancel.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of o U) o) (open_chain gv U os (head_ptr os))).
    cancel.
  - rewrite (objlist_l_lend gv U (map fst os) U o k) by auto.
    unfold node.
    Exists (vint k, next_of o U). cancel.
    rewrite <- wand_sepcon_adjoint. cancel.
Qed.

(* two distinct objects' headers *)
Lemma S_hdr2' : forall gv U os o1 o2 k1 k2, U_ok U -> In (o1, k1) U -> In (o2, k2) U -> o1 <> o2 ->
  open_chain gv U os (head_ptr os) * objlist_l gv U (map fst os) U |--
  EX h1 : reptype tObj, EX h2 : reptype tObj,
   (data_at Ews tObj h1 o1 * data_at Ews tObj h2 o2) *
   (data_at Ews tObj h1 o1 * data_at Ews tObj h2 o2 -*
    open_chain gv U os (head_ptr os) * objlist_l gv U (map fst os) U).
Proof.
  intros gv U os o1 o2 k1 k2 HU H1 H2 Hne.
  assert (Hnd : NoDup (map fst U)) by (destruct HU; auto).
  destruct (in_dec Val.eq o1 (map fst os)) as [I1|I1];
  destruct (in_dec Val.eq o2 (map fst os)) as [I2|I2].
  - sep_apply (oc_focus2 gv U os (head_ptr os) o1 o2 Hne I1 I2).
    Exists (vint 7, next_of o1 U) (vint 7, next_of o2 U). cancel.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of o1 U) o1 * data_at Ews tObj (vint 7, next_of o2 U) o2)
                 (open_chain gv U os (head_ptr os))).
    cancel.
  - rewrite (objlist_l_lend gv U (map fst os) U o2 k2) by auto.
    sep_apply (oc_focus gv U os (head_ptr os) o1 I1).
    unfold node.
    Exists (vint 7, next_of o1 U) (vint k2, next_of o2 U). cancel.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of o1 U) o1) (open_chain gv U os (head_ptr os))).
    cancel.
  - rewrite (objlist_l_lend gv U (map fst os) U o1 k1) by auto.
    sep_apply (oc_focus gv U os (head_ptr os) o2 I2).
    unfold node.
    Exists (vint k1, next_of o1 U) (vint 7, next_of o2 U). cancel.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of o2 U) o2) (open_chain gv U os (head_ptr os))).
    cancel.
  - rewrite (objlist_l_lend gv U (map fst os) U o1 k1) by auto.
    rewrite (objlist_l_lend gv U (o1 :: map fst os) U o2 k2)
      by (solve [auto | simpl; intros [E|E]; [congruence | contradiction]]).
    unfold node.
    Exists (vint k1, next_of o1 U) (vint k2, next_of o2 U). cancel.
    rewrite <- wand_sepcon_adjoint. cancel.
Qed.

(* the headers valuesEqual reads: of a (if an object) at lsh', of b at rsh' *)
Lemma S_hdr2 : forall gv U os za zb oa ob, U_ok U ->
  (za = 3 -> exists k, In (oa, k) U) -> (zb = 3 -> exists k, In (ob, k) U) ->
  open_chain gv U os (head_ptr os) * objlist_l gv U (map fst os) U |--
  EX ha : reptype tObj, EX hb : reptype tObj,
   ((if zeq za 3 then data_at lsh' tObj ha oa else emp) *
    (if zeq zb 3 then data_at rsh' tObj hb ob else emp)) *
   ((if zeq za 3 then data_at lsh' tObj ha oa else emp) *
    (if zeq zb 3 then data_at rsh' tObj hb ob else emp) -*
    open_chain gv U os (head_ptr os) * objlist_l gv U (map fst os) U).
Proof.
  intros gv U os za zb oa ob HU Ha Hb.
  destruct (zeq za 3) as [Ea|Ea]; destruct (zeq zb 3) as [Eb|Eb].
  - destruct (Ha Ea) as [ka Hka]. destruct (Hb Eb) as [kb Hkb].
    destruct (Val.eq oa ob) as [<-|Hne].
    + sep_apply (S_hdr1 gv U os oa ka HU Hka). Intros h. Exists h h.
      rewrite (hdr_split h oa). cancel.
    + sep_apply (S_hdr2' gv U os oa ob ka kb HU Hka Hkb Hne). Intros ha hb. Exists ha hb.
      rewrite (hdr_split ha oa), (hdr_split hb ob). cancel.
      rewrite <- wand_sepcon_adjoint.
      eapply derives_trans; [| apply (modus_ponens_wand
        (data_at lsh' tObj ha oa * data_at rsh' tObj ha oa * (data_at lsh' tObj hb ob * data_at rsh' tObj hb ob)))].
      cancel.
  - destruct (Ha Ea) as [ka Hka].
    sep_apply (S_hdr1 gv U os oa ka HU Hka). Intros h. Exists h h.
    rewrite (hdr_split h oa). rewrite !sepcon_emp. cancel.
    rewrite <- wand_sepcon_adjoint.
    eapply derives_trans; [| apply (modus_ponens_wand (data_at lsh' tObj h oa * data_at rsh' tObj h oa))].
    cancel.
  - destruct (Hb Eb) as [kb Hkb].
    sep_apply (S_hdr1 gv U os ob kb HU Hkb). Intros h. Exists h h.
    rewrite (hdr_split h ob). rewrite !emp_sepcon. cancel.
    rewrite <- wand_sepcon_adjoint.
    eapply derives_trans; [| apply (modus_ponens_wand (data_at lsh' tObj h ob * data_at rsh' tObj h ob))].
    cancel.
  - Exists (vint 0, nullval) (vint 0, nullval). rewrite !emp_sepcon.
    rewrite <- wand_sepcon_adjoint. rewrite sepcon_emp. apply derives_refl.
Qed.

(* two distinct stack cells and the headers of their objects *)
Lemma vmw_eq2 : forall gv U js t stk i j za zb oa ob,
  0 <= i < 16384 -> 0 <= j < 16384 -> i <> j ->
  (za = 3 -> exists k, In (oa, k) U) -> (zb = 3 -> exists k, In (ob, k) U) ->
  vmw gv U [] js t stk |-- EX ha : reptype tObj, EX hb : reptype tObj,
   (data_at Ews tValue (Znth i stk) (stack_slot gv i) * data_at Ews tValue (Znth j stk) (stack_slot gv j) *
    (if zeq za 3 then data_at lsh' tObj ha oa else emp) *
    (if zeq zb 3 then data_at rsh' tObj hb ob else emp)) *
   (data_at Ews tValue (Znth i stk) (stack_slot gv i) * data_at Ews tValue (Znth j stk) (stack_slot gv j) *
    (if zeq za 3 then data_at lsh' tObj ha oa else emp) *
    (if zeq zb 3 then data_at rsh' tObj hb ob else emp) -* vmw gv U [] js t stk).
Proof.
  intros gv U js t stk i j za zb oa ob Hi Hj Hij Ha Hb.
  unfold vmw, vm_state. Intros frs gl st ini os.
  assert (HU : U_ok U) by auto.
  assert (Hl : Zlength stk = 16384) by auto.
  vm_unf.
  sep_apply (vh_stack_focus2 gv stk i j Hi Hj Hij Hl).
  change ([] ++ map fst os) with (map fst os).
  sep_apply (S_hdr2 gv U os za zb oa ob HU Ha Hb). Intros ha hb.
  Exists ha hb. cancel.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (modus_ponens_wand
    ((if zeq za 3 then data_at lsh' tObj ha oa else emp) * (if zeq zb 3 then data_at rsh' tObj hb ob else emp))
    (open_chain gv U os (head_ptr os) * objlist_l gv U (map fst os) U)).
  sep_apply (vh_stack_unfocus2 gv stk i j (Znth i stk)).
  rewrite upd_Znth_triv by (auto; lia).
  Exists frs gl st ini os. vm_unf.
  change ([] ++ map fst os) with (map fst os).
  entailer!.
Qed.

(* OP_EQUAL *)
Lemma case_15 : run_case 15.
Proof.
  case_start.
  apply -> seq_assoc.
  destruct (Z.leb 2 (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  need_ok gv U1 js1 t1 stk1 Hne.
  assert (Hv0 : value_in U1 (Znth (t1 - 1) stk1))
    by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  assert (Hv1 : value_in U1 (Znth (t1 - 2) stk1))
    by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  destruct (value_in_split _ _ Hv0) as (z0 & b0 & f0 & o0 & E0 & Hz0 & Ho0 & Hk0).
  destruct (value_in_split _ _ Hv1) as (z1 & b1 & f1 & o1 & E1 & Hz1 & Ho1 & Hk1).
  pop_tac gv U1 js1 t1 stk1.
  pop_tac gv U1 js1 (t1 - 1) stk1. replace (t1 - 1 - 1) with (t1 - 2) by lia.
  sep_apply (vmw_eq2 gv U1 js1 (t1 - 2) stk1 (t1 - 2) (t1 - 1) z1 z0 o1 o0); try lia; auto.
  Intros ha hb.
  rewrite E0, E1.
  forward_call (stack_slot gv (t1 - 2), stack_slot gv (t1 - 1), Ews, Ews, z1, z0, b1, b0, f1, f0,
                o1, o0, lsh', rsh', ha, hb).
  { repeat split; auto with share; try lia; first [apply lsh'_readable | apply rsh'_readable]. }
  Intros r.
  assert_PROP (exists b : bool, r = Val.of_bool b) as Hr.
  { apply temp_tc_bool. reflexivity. }
  destruct Hr as [bq ->].
  forward_call (v_value, 0, bq, Float.of_int (Int.repr 0), nullval).
  { entailer!; destruct bq; simpl; auto. }
  match goal with |- context [?A -* vmw ?a ?b ?c ?d ?e ?f] =>
    sep_apply (modus_ponens_wand A (vmw a b c d e f)) end.
  push_value gv U1 js1 (t1 - 2) stk1 v_value
    ((vint 0, (Val.of_bool bq, (Vfloat (Float.of_int (Int.repr 0)), nullval))) : reptype tValue).
  forward.
  fin_inv U1 js1 (t1 - 2 + 1) (upd_Znth (t1 - 2) stk1
    ((vint 0, (Val.of_bool bq, (Vfloat (Float.of_int (Int.repr 0)), nullval))) : reptype tValue)).
  all: try (apply Forall_upd_Znth; auto; apply vin_simple; lia).
Qed.
