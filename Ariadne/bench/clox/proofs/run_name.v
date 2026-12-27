(* body_run, the name lookups: readString's constant and, if it is an
   object, that object's header, while the frame's closure and function
   are lent out of the VM (the constant may be either of them); the
   globals table *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
Require Import Clox.run_c3e Clox.run_up.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Lemma vw_fn_h : forall gv U fn nx,
  node gv U fn 3 nx |-- EX bs : list Z, EX cap : Z, EX code : val,
    EX vals : list (reptype tValue), EX vcap : Z, EX varr : val,
    !! (Zlength bs <= cap <= Int.max_signed /\ Forall (fun x => 0 <= x <= Byte.max_unsigned) bs /\
        Zlength vals <= vcap <= Int.max_signed /\ (0 < Zlength vals -> isptr varr) /\
        Forall (value_in U) vals) &&
    (fn_code fn bs cap code vals vcap varr * data_at Ews tObj (vint 3, nx) fn *
     (fn_code fn bs cap code vals vcap varr * data_at Ews tObj (vint 3, nx) fn -* node gv U fn 3 nx)).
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

(* an object's header out of the list and the open chain (L lent) *)
Lemma S_hdr1L : forall gv U os L o k, U_ok U -> In (o, k) U -> ~ In o L ->
  Forall (fun e => In (fst e, 7) U) os ->
  objlist_l gv U (L ++ map fst os) U * open_chain gv U os (head_ptr os) |--
  data_at Ews tObj (vint k, next_of o U) o *
  (data_at Ews tObj (vint k, next_of o U) o -*
   objlist_l gv U (L ++ map fst os) U * open_chain gv U os (head_ptr os)).
Proof.
  intros gv U os L o k HU Hin HL Hos.
  assert (Hnd : NoDup (map fst U)) by (destruct HU; auto).
  destruct (in_dec Val.eq o (map fst os)) as [Hi|Hi].
  - assert (k = 7).
    { apply in_map_iff in Hi. destruct Hi as [[u i] [Eu Hi]]. simpl in Eu. subst u.
      rewrite Forall_forall in Hos. specialize (Hos _ Hi). simpl in Hos. eapply vh_U_kind; eauto. }
    subst k.
    sep_apply (oc_focus gv U os (head_ptr os) o Hi). cancel.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, next_of o U) o) (open_chain gv U os (head_ptr os))).
    cancel.
  - rewrite (objlist_l_lend gv U (L ++ map fst os) U o k) by (auto; rewrite in_app_iff; tauto).
    unfold node. cancel. rewrite <- wand_sepcon_adjoint. cancel.
Qed.

(* any object's header, the frame's function and closure lent with their
   headers held *)
Lemma H_hdr : forall gv U os f cl o k, U_ok U -> In (o, k) U -> In (f, 3) U -> In (cl, 2) U ->
  Forall (fun e => In (fst e, 7) U) os ->
  data_at Ews tObj (vint 3, next_of f U) f * data_at Ews tObj (vint 2, next_of cl U) cl *
  objlist_l gv U (f :: cl :: map fst os) U * open_chain gv U os (head_ptr os) |--
  data_at Ews tObj (vint k, next_of o U) o *
  (data_at Ews tObj (vint k, next_of o U) o -*
   data_at Ews tObj (vint 3, next_of f U) f * data_at Ews tObj (vint 2, next_of cl U) cl *
   objlist_l gv U (f :: cl :: map fst os) U * open_chain gv U os (head_ptr os)).
Proof.
  intros gv U os f cl o k HU Ho Hf Hcl Hos.
  destruct (Val.eq o f) as [->|Hof].
  - assert (k = 3) by (eapply vh_U_kind; eauto). subst k.
    cancel. rewrite <- wand_sepcon_adjoint. cancel.
  - destruct (Val.eq o cl) as [->|Hocl].
    + assert (k = 2) by (eapply vh_U_kind; eauto). subst k.
      cancel. rewrite <- wand_sepcon_adjoint. cancel.
    + change (f :: cl :: map fst os) with ([f; cl] ++ map fst os).
      sep_apply (S_hdr1L gv U os [f; cl] o k HU Ho ltac:(simpl; intros [E|[E|[]]]; congruence) Hos).
      cancel. rewrite <- wand_sepcon_adjoint.
      sep_apply (modus_ponens_wand (data_at Ews tObj (vint k, next_of o U) o)
                   (objlist_l gv U ([f; cl] ++ map fst os) U * open_chain gv U os (head_ptr os))).
      cancel.
Qed.

Definition nm_consts (f : val) (vals : list (reptype tValue)) (varr : val) : mpred :=
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) f *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr f.

Definition nm_cell (bs : list Z) (pos : Z) (vals : list (reptype tValue)) (varr : val)
    (ty : Z) (bv fv ov : val) (k : Z) (nx : val) : mpred :=
  if andb (pos <? Zlength bs) (Znth pos bs <? Zlength vals)
  then (data_at Ews tValue (vint ty, (bv, (fv, ov))) (offset_val (sizeof tValue * Znth pos bs) varr) *
        (if zeq ty 3 then data_at Ews tObj (vint k, nx) ov else emp))
  else emp.

Lemma nm_consts_out : forall f vals varr, nm_consts f vals varr |--
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) f *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr f.
Proof. intros. unfold nm_consts. cancel. Qed.

Lemma nm_consts_in : forall f vals varr,
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint (Zlength vals)) f *
  field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr f |-- nm_consts f vals varr.
Proof. intros. unfold nm_consts. cancel. Qed.

Lemma nm_cell_eq : forall bs pos vals varr ty bv fv ov k nx,
  nm_cell bs pos vals varr ty bv fv ov k nx =
  if andb (pos <? Zlength bs) (Znth pos bs <? Zlength vals)
  then (data_at Ews tValue (vint ty, (bv, (fv, ov))) (offset_val (sizeof tValue * Znth pos bs) varr) *
        (if zeq ty 3 then data_at Ews tObj (vint k, nx) ov else emp))
  else emp.
Proof. reflexivity. Qed.

Definition nm_wand (gv : globals) (U : universe) (js : list Z) (t : Z) (stk : list (reptype tValue))
    (cl f : val) (bs : list Z) (cap : Z) (code : val) (vals : list (reptype tValue)) (varr : val)
    (pos : Z) (ty : Z) (bv fv ov : val) (k : Z) : mpred :=
  ALL pos' : Z, !! (0 <= pos' <= Int.max_signed) -->
    (frame_code (fptr gv js) cl f pos' bs cap code Ews * nm_consts f vals varr *
     nm_cell bs pos vals varr ty bv fv ov k (next_of ov U) -* vmw gv U [] js t stk).

Lemma nm_close : forall gv U js t stk cl f bs cap code vals varr pos ty bv fv ov k pos',
  0 <= pos' <= Int.max_signed ->
  frame_code (fptr gv js) cl f pos' bs cap code Ews * nm_consts f vals varr *
  nm_cell bs pos vals varr ty bv fv ov k (next_of ov U) *
  nm_wand gv U js t stk cl f bs cap code vals varr pos ty bv fv ov k |-- vmw gv U [] js t stk.
Proof.
  intros. unfold nm_wand. eapply derives_trans.
  { apply sepcon_derives; [apply derives_refl|]. apply allp_left with pos'. rewrite prop_imp by auto.
    apply derives_refl. }
  apply modus_ponens_wand.
Qed.

Lemma vw_name : forall gv U js t stk, js <> [] ->
  vmw gv U [] js t stk |-- EX cl : val, EX pos : Z, EX f : val, EX bs : list Z, EX cap : Z,
    EX code : val, EX vals : list (reptype tValue), EX varr : val,
    EX ty : Z, EX bv : val, EX fv : val, EX ov : val, EX k : Z,
   !! (code_ok pos bs cap /\ Zlength vals <= Int.max_signed /\ (0 < Zlength vals -> isptr varr) /\
       0 <= ty <= 3 /\ is_pointer_or_null ov /\ 0 <= k <= 7 /\
       (andb (pos <? Zlength bs) (Znth pos bs <? Zlength vals) = true ->
          Znth (Znth pos bs) vals = (vint ty, (bv, (fv, ov))) /\ (ty = 3 -> In (ov, k) U)) /\
       In (cl, 2) U /\ In (f, 3) U /\ U_ok U) &&
   (frame_code (fptr gv js) cl f pos bs cap code Ews * nm_consts f vals varr *
    nm_cell bs pos vals varr ty bv fv ov k (next_of ov U) *
    nm_wand gv U js t stk cl f bs cap code vals varr pos ty bv fv ov k).
Proof.
  intros gv U js t stk Hjs.
  sep_apply (vw_up gv U js t stk Hjs). Intros cl pos f n ups us os.
  sep_apply (vw_fn_h gv U f (next_of f U)). Intros bs cap code vals vcap varr.
  sep_apply (up_fields_out gv U js cl pos f n ups us).
  sep_apply (open_chain_in gv U os (head_ptr os)). Intros.
  match goal with H : Forall (fun e => In (fst e, 7) U) os |- _ => rename H into Hos end.
  match goal with H : U_ok U |- _ => rename H into HU end.
  unfold nm_wand, nm_consts, nm_cell, frame_code, fn_code.
  destruct (andb (pos <? Zlength bs) (Znth pos bs <? Zlength vals)) eqn:Ev.
  - pose proof Ev as Ev2. apply andb_prop in Ev2. destruct Ev2 as [Eb Ei].
    apply Z.ltb_lt in Eb. apply Z.ltb_lt in Ei.
    assert (Hb0 : 0 <= Znth pos bs <= 255) by (apply byte_range; auto; lia).
    assert (Hvi : value_in U (Znth (Znth pos bs) vals)).
    { match goal with H : Forall (value_in U) vals |- _ =>
        rewrite Forall_forall in H; apply H, Znth_In; lia end. }
    destruct (value_in_split U _ Hvi) as (ty & bb & fv & ov & Evl & Hty & Hov & Hk).
    sep_apply (vals_cell vcap vals varr (Znth pos bs) ltac:(split; [lia | first [assumption | tauto | lia]])
                 ltac:(first [assumption | tauto | lia])).
    rewrite Evl.
    destruct (zeq ty 3) as [E3|E3].
    + destruct (Hk E3) as [k Hk'].
      assert (Hk7 : 0 <= k <= 7).
      { destruct HU as [_ HU']. rewrite Forall_forall in HU'. apply (HU' _ Hk'). }
      sep_apply (H_hdr gv U os f cl ov k HU Hk' ltac:(assumption) ltac:(assumption) Hos).
      Exists cl pos f bs cap code vals varr ty (Val.of_bool bb) (Vfloat fv) ov k.
      rewrite (if_true (ty = 3)) by auto.
      rewrite Ev; cbv iota.
      apply andp_right.
      { apply prop_right. unfold code_ok. repeat split; auto; try lia.
        all: try (unfold U_ok in HU; tauto).
        all: intros _; split; [assumption | intros _; assumption]. }
      cancel.
      apply allp_right; intro pos'.
      apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Hp'.
      rewrite <- wand_sepcon_adjoint.
      sep_apply (modus_ponens_wand (data_at Ews tObj (vint k, next_of ov U) ov)
        (data_at Ews tObj (vint 3, next_of f U) f * data_at Ews tObj (vint 2, next_of cl U) cl *
         objlist_l gv U (f :: cl :: map fst os) U * open_chain gv U os (head_ptr os))).
      match goal with |- context [?A -* vals_at vcap vals varr] =>
        sep_apply (modus_ponens_wand A (vals_at vcap vals varr)) end.
      match goal with |- context [?A -* node gv U f 3 (next_of f U)] =>
        sep_apply (modus_ponens_wand A (node gv U f 3 (next_of f U))) end.
      sep_apply (up_close gv U js t stk cl pos' f n ups us os Hp').
      apply derives_refl.
    + Exists cl pos f bs cap code vals varr ty (Val.of_bool bb) (Vfloat fv) ov 0.
      rewrite (if_false (ty = 3)) by auto.
      rewrite Ev; cbv iota.
      apply andp_right.
      { apply prop_right. unfold code_ok. repeat split; auto; try lia.
        all: try (unfold U_ok in HU; tauto).
        all: intros _; split; [assumption | intro; contradiction]. }
      cancel.
      apply allp_right; intro pos'.
      apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Hp'.
      rewrite <- wand_sepcon_adjoint.
      match goal with |- context [?A -* vals_at vcap vals varr] =>
        sep_apply (modus_ponens_wand A (vals_at vcap vals varr)) end.
      match goal with |- context [?A -* node gv U f 3 (next_of f U)] =>
        sep_apply (modus_ponens_wand A (node gv U f 3 (next_of f U))) end.
      sep_apply (up_close gv U js t stk cl pos' f n ups us os Hp').
      apply derives_refl.
  - Exists cl pos f bs cap code vals varr 0 nullval nullval nullval 0.
    rewrite Ev; cbv iota.
    apply andp_right.
    { apply prop_right. unfold code_ok. repeat split; auto; try lia.
        all: try (unfold U_ok in HU; tauto).
        all: intro; discriminate. }
    cancel.
    apply allp_right; intro pos'.
    apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Hp'.
    rewrite <- wand_sepcon_adjoint.
    match goal with |- context [?A -* node gv U f 3 (next_of f U)] =>
      sep_apply (modus_ponens_wand A (node gv U f 3 (next_of f U))) end.
    sep_apply (up_close gv U js t stk cl pos' f n ups us os Hp').
    apply derives_refl.
Qed.

(* the globals table and the object list out of the VM *)
Lemma vmw_glob : forall gv U js t stk,
  vmw gv U [] js t stk |-- EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    EX LL : list val,
    !! (table_in U cnt cap es /\ lent_ok U LL /\ U_ok U) &&
    (data_at Ews tTable (table_val cnt cap e) (field_address tVM (DOT _globals) (gv _vm)) *
     table_heap cap es e * objlist_l gv U LL U * mem_mgr gv *
     (ALL cnt' : Z, ALL cap' : Z, ALL es' : list (reptype tEntry), ALL e' : val,
      !! (table_in U cnt' cap' es') -->
      (data_at Ews tTable (table_val cnt' cap' e') (field_address tVM (DOT _globals) (gv _vm)) *
       table_heap cap' es' e' * objlist_l gv U LL U * mem_mgr gv -* vmw gv U [] js t stk))).
Proof.
  intros. unfold vmw, vm_state. Intros frs gl st ini os.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert_PROP (NoDup (map fst os)) as Hnd.
  { sep_apply (vh_open_nodup gv U os (head_ptr os)). entailer!. }
  assert (HL : lent_ok U ([] ++ map fst os)).
  { unfold lent_ok. simpl app. split; [exact Hnd |].
    rewrite Forall_forall. intros q Hq. apply in_map_iff in Hq.
    destruct Hq as [[u i] [<- Hi]]. rewrite Forall_forall in Hos. exists 7; split; [lia | apply (Hos _ Hi)]. }
  vm_unf.
  sep_apply (vh_table_open U gl). Intros cnt cap es e. subst gl.
  rewrite vh_glob.
  Exists cnt cap es e ([] ++ map fst os).
  apply andp_right; [apply prop_right; auto |].
  cancel.
  apply allp_right; intro cnt'. apply allp_right; intro cap'.
  apply allp_right; intro es'. apply allp_right; intro e'.
  apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Ht.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (vh_table_close U cnt' cap' es' e' Ht).
  rewrite <- vh_glob.
  Exists frs (table_val cnt' cap' e') st ini os. vm_unf. entailer!.
Qed.

(* the globals table, the object list and stack cell j *)
Lemma vmw_glob1 : forall gv U js t stk j, 0 <= j < 16384 ->
  vmw gv U [] js t stk |-- EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    EX LL : list val,
    !! (table_in U cnt cap es /\ lent_ok U LL /\ U_ok U) &&
    (data_at Ews tTable (table_val cnt cap e) (field_address tVM (DOT _globals) (gv _vm)) *
     table_heap cap es e * objlist_l gv U LL U * mem_mgr gv *
     data_at Ews tValue (Znth j stk) (stack_slot gv j) *
     (ALL cnt' : Z, ALL cap' : Z, ALL es' : list (reptype tEntry), ALL e' : val,
      !! (table_in U cnt' cap' es') -->
      (data_at Ews tTable (table_val cnt' cap' e') (field_address tVM (DOT _globals) (gv _vm)) *
       table_heap cap' es' e' * objlist_l gv U LL U * mem_mgr gv *
       data_at Ews tValue (Znth j stk) (stack_slot gv j) -* vmw gv U [] js t stk))).
Proof.
  intros gv U js t stk j Hj. unfold vmw, vm_state. Intros frs gl st ini os.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert_PROP (NoDup (map fst os)) as Hnd.
  { sep_apply (vh_open_nodup gv U os (head_ptr os)). entailer!. }
  assert (HL : lent_ok U ([] ++ map fst os)).
  { unfold lent_ok. simpl app. split; [exact Hnd |].
    rewrite Forall_forall. intros q Hq. apply in_map_iff in Hq.
    destruct Hq as [[u i] [<- Hi]]. rewrite Forall_forall in Hos. exists 7; split; [lia | apply (Hos _ Hi)]. }
  assert (Hl : Zlength stk = 16384) by auto.
  vm_unf.
  sep_apply (vh_stack_focus gv stk j Hj Hl).
  sep_apply (vh_table_open U gl). Intros cnt cap es e. subst gl.
  rewrite vh_glob.
  Exists cnt cap es e ([] ++ map fst os).
  apply andp_right; [apply prop_right; auto |].
  cancel.
  apply allp_right; intro cnt'. apply allp_right; intro cap'.
  apply allp_right; intro es'. apply allp_right; intro e'.
  apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Ht.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (vh_table_close U cnt' cap' es' e' Ht).
  rewrite <- vh_glob.
  sep_apply (vh_stack_unfocus gv stk j (Znth j stk)).
  rewrite upd_Znth_triv by (auto; lia).
  Exists frs (table_val cnt' cap' e') st ini os. vm_unf. entailer!.
Qed.

Lemma glob_close1 : forall gv U js t stk j cnt cap es e LL, table_in U cnt cap es ->
  data_at Ews tTable (table_val cnt cap e) (field_address tVM (DOT _globals) (gv _vm)) *
  table_heap cap es e * objlist_l gv U LL U * mem_mgr gv *
  data_at Ews tValue (Znth j stk) (stack_slot gv j) *
  (ALL cnt' : Z, ALL cap' : Z, ALL es' : list (reptype tEntry), ALL e' : val,
   !! (table_in U cnt' cap' es') -->
   (data_at Ews tTable (table_val cnt' cap' e') (field_address tVM (DOT _globals) (gv _vm)) *
    table_heap cap' es' e' * objlist_l gv U LL U * mem_mgr gv *
    data_at Ews tValue (Znth j stk) (stack_slot gv j) -* vmw gv U [] js t stk))
  |-- vmw gv U [] js t stk.
Proof.
  intros. eapply derives_trans.
  { apply sepcon_derives; [apply derives_refl|].
    apply allp_left with cnt. apply allp_left with cap. apply allp_left with es. apply allp_left with e.
    rewrite prop_imp by auto. apply derives_refl. }
  apply modus_ponens_wand.
Qed.

Lemma glob_close : forall gv U js t stk cnt cap es e LL, table_in U cnt cap es ->
  data_at Ews tTable (table_val cnt cap e) (field_address tVM (DOT _globals) (gv _vm)) *
  table_heap cap es e * objlist_l gv U LL U * mem_mgr gv *
  (ALL cnt' : Z, ALL cap' : Z, ALL es' : list (reptype tEntry), ALL e' : val,
   !! (table_in U cnt' cap' es') -->
   (data_at Ews tTable (table_val cnt' cap' e') (field_address tVM (DOT _globals) (gv _vm)) *
    table_heap cap' es' e' * objlist_l gv U LL U * mem_mgr gv -* vmw gv U [] js t stk))
  |-- vmw gv U [] js t stk.
Proof.
  intros. eapply derives_trans.
  { apply sepcon_derives; [apply derives_refl|].
    apply allp_left with cnt. apply allp_left with cap. apply allp_left with es. apply allp_left with e.
    rewrite prop_imp by auto. apply derives_refl. }
  apply modus_ponens_wand.
Qed.

(* readString's side conditions *)
Ltac rs_side := match goal with H : code_ok _ _ _ |- _ =>
  let H1 := fresh in let H2 := fresh in let H3 := fresh in
  pose proof H as (H1 & H2 & H3) end;
  unfold code_ok; repeat split; auto with share; try rep_lia; try apply Zlength_nonneg.

(* READ_STRING(name): the frame opened (vw_name), the call; on failure
   the runtime error; on success the VM closed again, name = ov a string
   of U1 *)
Ltac rs_prefix gv U1 js1 t1 stk1 Hne vb v_value ov Hov :=
  sep_apply (vw_name gv U1 js1 t1 stk1 Hne);
  let cl := fresh "cl" in let pos := fresh "pos" in let f := fresh "f" in
  let bs := fresh "bs" in let cap := fresh "cap" in let code := fresh "code" in
  let vals := fresh "vals" in let varr := fresh "varr" in
  let ty := fresh "ty" in let bv := fresh "bv" in let fv := fresh "fv" in let k := fresh "k" in
  match goal with H : U_ok U1 |- _ => clear H end;
  Intros cl pos f bs cap code; Intros vals varr ty bv fv ov k;
  match goal with H : U_ok U1 |- _ => rename H into HU1 end;
  let Hco := fresh "Hco" in
  match goal with H : code_ok pos bs cap |- _ => rename H into Hco end;
  let Hval := fresh "Hval" in
  match goal with H : andb _ _ = true -> _ |- _ => rename H into Hval end;
  sep_apply (nm_consts_out f vals varr);
  sep_apply (derives_refl' _ _ (nm_cell_eq bs pos vals varr ty bv fv ov k (next_of ov U1)));
  let Erb := fresh "Erb" in
  destruct (andb (andb (pos <? Zlength bs) (Znth pos bs <? Zlength vals)) (andb (zeq ty 3) (zeq k 6))) eqn:Erb;
  [ | eapply semax_dw with (Q := FF); [| apply semax_ff];
      forward_call (fptr gv js1, vb, cl, f, code, pos, cap, bs, Ews, Tsh, Zlength vals, varr,
                    Ews, Ews, ty, bv, fv, ov, k, next_of ov U1);
      [ rs_side .. | ];
      sep_apply (nm_consts_in f vals varr);
      sep_apply (derives_refl' _ _ (eq_sym (nm_cell_eq bs pos vals varr ty bv fv ov k (next_of ov U1))));
      rewrite Erb;
      let Hp1 := fresh "Hp1" in
      assert (Hp1 : 0 <= (if pos <? Zlength bs then pos + 1 else pos) <= Int.max_signed)
        by (destruct Hco as (? & ? & ?); let EE := fresh "EE" in
            destruct (pos <? Zlength bs) eqn:EE; [apply Z.ltb_lt in EE|]; rep_lia);
      sep_apply (nm_close gv U1 js1 t1 stk1 cl f bs cap code vals varr pos ty bv fv ov k
                   (if pos <? Zlength bs then pos + 1 else pos) Hp1);
      forward_if; [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ] ];
  let Ev := fresh "Ev" in let E3 := fresh "E3" in let E6 := fresh "E6" in
  apply andb_prop in Erb; destruct Erb as [Ev E6]; apply andb_prop in E6; destruct E6 as [E3 E6];
  apply proj_sumbool_true in E3; apply proj_sumbool_true in E6; subst ty k;
  let Hov := fresh "Hov" in
  assert (Hov : In (ov, 6) U1) by (apply (proj2 (Hval Ev)); reflexivity);
  let Eb := fresh "Eb" in
  assert (Eb : (pos <? Zlength bs) = true) by (apply andb_prop in Ev; tauto);
  eapply semax_dw;
  [ forward_call (fptr gv js1, vb, cl, f, code, pos, cap, bs, Ews, Tsh, Zlength vals, varr,
                  Ews, Ews, 3, bv, fv, ov, 6, next_of ov U1);
    [ rs_side .. | ];
    sep_apply (nm_consts_in f vals varr);
    sep_apply (derives_refl' _ _ (eq_sym (nm_cell_eq bs pos vals varr 3 bv fv ov 6 (next_of ov U1))));
    rewrite Ev; replace (andb (zeq 3 3) (zeq 6 6)) with true by reflexivity; rewrite Eb; cbn [andb];
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]
  | ];
  let Hp1 := fresh "Hp1" in
  assert (Hp1 : 0 <= pos + 1 <= Int.max_signed)
    by (destruct Hco as (? & ? & ?); apply Z.ltb_lt in Eb; rep_lia);
  sep_apply (nm_close gv U1 js1 t1 stk1 cl f bs cap code vals varr pos 3 bv fv ov 6 (pos + 1) Hp1).
