(* Proofs of one group of a split run (ariadne/split.py). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* ---------- general helpers ---------- *)

Lemma vh_fc_fold : forall f cl fn pos bs cap code sh,
  field_at Ews tFrame (DOT _closure) cl f *
  field_at Ews tFrame (DOT _ip) (vint pos) f *
  field_at Ews tClosure (DOT _function) fn cl *
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn *
  field_at Ews tFunction (DOT _chunk DOT _code) code fn *
  code_at sh cap bs code |-- frame_code f cl fn pos bs cap code sh.
Proof. intros. unfold frame_code. apply derives_refl. Qed.

Lemma vh_U_kind : forall U q k1 k2, U_ok U -> In (q, k1) U -> In (q, k2) U -> k1 = k2.
Proof.
  intros U q k1 k2 [Hnd _]. induction U as [|[q' k'] U IH]; simpl; intros H1 H2; [contradiction|].
  simpl in Hnd. inversion Hnd as [|? ? Hn Hnd']; subst.
  destruct H1 as [E1|H1], H2 as [E2|H2].
  - inversion E1; inversion E2; subst; auto.
  - inversion E1; subst. exfalso. apply Hn. apply (in_map fst) in H2. exact H2.
  - inversion E2; subst. exfalso. apply Hn. apply (in_map fst) in H1. exact H1.
  - apply IH; auto.
Qed.

Lemma vh_open_kinds : forall gv U os p,
  open_chain gv U os p |-- !! Forall (fun e => In (fst e, 7) U) os.
Proof.
  intros gv U os. induction os as [|[u i] os IH]; intros p; simpl.
  - entailer!.
  - Intros c. sep_apply (IH (head_ptr os)). entailer!.
Qed.

Lemma vh_not_lent : forall U L (os : list (val * Z)) n k, U_ok U -> lent_ok U L -> In (n, k) U -> k <> 7 -> k <> 6 \/ True ->
  (k = 6 \/ ~ In n L) ->
  Forall (fun e => In (fst e, 7) U) os -> ~ In n (L ++ map fst os).
Proof.
  intros U L os n k HU [_ HL] Hn H7 _ H6 Hos Hin.
  apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - destruct H6 as [->|H6]; [|contradiction].
    rewrite Forall_forall in HL. destruct (HL n Hin) as [k' [Hk' Hk'']].
    apply Hk'. eapply vh_U_kind; eauto.
  - apply in_map_iff in Hin. destruct Hin as [[u i] [E Hi]]. simpl in E. subst u.
    rewrite Forall_forall in Hos. specialize (Hos _ Hi). simpl in Hos.
    apply H7. eapply vh_U_kind; eauto.
Qed.

(* ---------- the stack ---------- *)

Lemma vh_slot_eq : forall gv k,
  field_compatible (tarray tValue 16384) [] (field_address tVM (DOT _stack) (gv _vm)) ->
  0 <= k < 16384 ->
  field_address (tarray tValue 16384) [ArraySubsc k] (field_address tVM (DOT _stack) (gv _vm))
  = stack_slot gv k.
Proof.
  intros. unfold stack_slot. rewrite field_address_offset.
  - simpl. f_equal.
  - eapply field_compatible_cons_Tarray; [reflexivity | assumption | lia].
Qed.

(* built with change: elaborating the list against reptype (tarray ..)
   directly takes minutes, the conversion is instant *)
Definition stack_at (gv : globals) (stk : list (reptype tValue)) : mpred.
Proof.
  refine (data_at Ews (tarray tValue 16384) _ (field_address tVM (DOT _stack) (gv _vm))).
  change (reptype (tarray tValue 16384)) with (list (reptype tValue)). exact stk.
Defined.

Lemma vh_wand_inst : forall (P Q : reptype tValue -> mpred) v,
  P v * (ALL x : reptype tValue, P x -* Q x) |-- Q v.
Proof.
  intros. eapply derives_trans; [apply sepcon_derives; [apply derives_refl | apply (allp_instantiate' _ _ v)]|].
  apply modus_ponens_wand.
Qed.

Lemma vh_stack_focus : forall gv (stk : list (reptype tValue)) k, 0 <= k < 16384 -> Zlength stk = 16384 ->
  stack_at gv stk |--
  data_at Ews tValue (Znth k stk) (stack_slot gv k) *
  (ALL v : reptype tValue, data_at Ews tValue v (stack_slot gv k) -*
     stack_at gv (upd_Znth k stk v)).
Proof.
  intros gv stk k Hk Hl. unfold stack_at.
  assert_PROP (field_compatible (tarray tValue 16384) [] (field_address tVM (DOT _stack) (gv _vm))) as Hfc
    by entailer!.
  rewrite (focus_elem Ews tValue 16384 k stk) by auto.
  rewrite vh_slot_eq by auto.
  cancel.
  apply allp_right; intro v.
  rewrite <- wand_sepcon_adjoint.
  rewrite <- (focus_elem_upd Ews tValue 16384 k stk v) by auto.
  rewrite vh_slot_eq by auto. cancel.
Qed.

Lemma vh_stack_unfocus : forall gv (stk : list (reptype tValue)) k (v : reptype tValue),
  data_at Ews tValue v (stack_slot gv k) *
  (ALL w : reptype tValue, data_at Ews tValue w (stack_slot gv k) -*
     stack_at gv (upd_Znth k stk w))
  |-- stack_at gv (upd_Znth k stk v).
Proof.
  intros. eapply derives_trans; [apply sepcon_derives; [apply derives_refl | apply (allp_instantiate' _ _ v)]|].
  apply modus_ponens_wand.
Qed.

Lemma vh_arr_two : forall sh t n a b (al : list (reptype t)) p,
  0 <= a -> a < b -> b < n -> Zlength al = n -> field_compatible (tarray t n) [] p ->
  data_at sh (tarray t n) al p =
  data_at sh (tarray t a) (sublist 0 a al) p *
  data_at sh t (Znth a al) (field_address (tarray t n) [ArraySubsc a] p) *
  data_at sh (tarray t (b - (a + 1))) (sublist (a + 1) b al)
    (field_address0 (tarray t b) [ArraySubsc (a + 1)] p) *
  data_at sh t (Znth b al) (field_address (tarray t n) [ArraySubsc b] p) *
  data_at sh (tarray t (n - (b + 1))) (sublist (b + 1) n al)
    (field_address0 (tarray t n) [ArraySubsc (b + 1)] p).
Proof.
  intros sh t n a b al p Ha Hab Hb Hl Hc.
  rewrite (focus_elem sh t n b al p) by (auto; lia).
  assert (Hc' : field_compatible (tarray t b) [] p)
    by (eapply field_compatible_array_smaller0; [exact Hc | lia]).
  rewrite (focus_elem sh t b a (sublist 0 b al) p) by (auto; try lia; rewrite Zlength_sublist; lia).
  replace (field_address (tarray t b) [ArraySubsc a] p) with (field_address (tarray t n) [ArraySubsc a] p).
  2:{ rewrite !field_address_offset; auto.
      - eapply field_compatible_cons_Tarray; [reflexivity | assumption | lia].
      - eapply field_compatible_cons_Tarray; [reflexivity | assumption | lia]. }
  rewrite sublist_sublist00 by lia.
  rewrite Znth_sublist by lia. replace (a + 0) with a by lia.
  rewrite sublist_sublist by lia. replace (a + 1 + 0) with (a + 1) by lia. replace (b + 0) with b by lia.
  reflexivity.
Qed.

Lemma vh_stack_focus2 : forall gv (stk : list (reptype tValue)) i j, 0 <= i < 16384 -> 0 <= j < 16384 -> i <> j ->
  Zlength stk = 16384 ->
  stack_at gv stk |--
  data_at Ews tValue (Znth i stk) (stack_slot gv i) *
  data_at Ews tValue (Znth j stk) (stack_slot gv j) *
  (ALL v : reptype tValue, data_at Ews tValue v (stack_slot gv i) -*
     (data_at Ews tValue (Znth j stk) (stack_slot gv j) -*
     stack_at gv (upd_Znth i stk v))).
Proof.
  intros gv stk i j Hi Hj Hij Hl. unfold stack_at.
  assert_PROP (field_compatible (tarray tValue 16384) [] (field_address tVM (DOT _stack) (gv _vm))) as Hfc
    by entailer!.
  destruct (Z_lt_ge_dec i j) as [Hlt | Hge].
  - rewrite (vh_arr_two Ews tValue 16384 i j stk) by (auto; lia).
    rewrite !vh_slot_eq by auto.
    cancel.
    apply allp_right; intro v.
    rewrite <- !wand_sepcon_adjoint.
    rewrite (vh_arr_two Ews tValue 16384 i j (upd_Znth i stk v)) by (auto; try lia; rewrite Zlength_upd_Znth; lia).
    rewrite !vh_slot_eq by auto.
    rewrite upd_Znth_same by lia. rewrite upd_Znth_diff by lia.
    repeat match goal with |- context [sublist ?x ?y (upd_Znth i stk v)] =>
      replace (sublist x y (upd_Znth i stk v)) with (sublist x y stk) by list_solve end.
    cancel.
  - rewrite (vh_arr_two Ews tValue 16384 j i stk) by (auto; lia).
    rewrite !vh_slot_eq by auto.
    cancel.
    apply allp_right; intro v.
    rewrite <- !wand_sepcon_adjoint.
    rewrite (vh_arr_two Ews tValue 16384 j i (upd_Znth i stk v)) by (auto; try lia; rewrite Zlength_upd_Znth; lia).
    rewrite !vh_slot_eq by auto.
    rewrite upd_Znth_same by lia. rewrite upd_Znth_diff by lia.
    repeat match goal with |- context [sublist ?x ?y (upd_Znth i stk v)] =>
      replace (sublist x y (upd_Znth i stk v)) with (sublist x y stk) by list_solve end.
    cancel.
Qed.

Lemma vh_stack_unfocus2 : forall gv (stk : list (reptype tValue)) i j (v : reptype tValue),
  data_at Ews tValue v (stack_slot gv i) *
  data_at Ews tValue (Znth j stk) (stack_slot gv j) *
  (ALL w : reptype tValue, data_at Ews tValue w (stack_slot gv i) -*
     (data_at Ews tValue (Znth j stk) (stack_slot gv j) -*
     stack_at gv (upd_Znth i stk w)))
  |-- stack_at gv (upd_Znth i stk v).
Proof.
  intros. eapply derives_trans.
  - apply sepcon_derives; [apply derives_refl | apply (allp_instantiate' _ _ v)].
  - rewrite sepcon_assoc, (sepcon_comm (data_at _ _ _ (stack_slot gv j))), <- sepcon_assoc.
    eapply derives_trans; [apply sepcon_derives; [apply modus_ponens_wand | apply derives_refl]|].
    rewrite sepcon_comm. apply modus_ponens_wand.
Qed.

Lemma vh_slot_succ : forall gv t,
  offset_val (sizeof tValue) (stack_slot gv t) = stack_slot gv (t + 1).
Proof.
  intros. unfold stack_slot. rewrite offset_offset_val. f_equal. simpl. lia.
Qed.

Lemma vh_slot_pred : forall gv t,
  offset_val (- sizeof tValue) (stack_slot gv t) = stack_slot gv (t - 1).
Proof.
  intros. unfold stack_slot. rewrite offset_offset_val. f_equal. simpl. lia.
Qed.

Lemma vh_slot_shift : forall gv t n,
  offset_val (sizeof tValue * n) (stack_slot gv t) = stack_slot gv (t + n).
Proof. intros. unfold stack_slot. rewrite offset_offset_val. f_equal. simpl. lia. Qed.

Lemma vh_value_in_ok : forall U v, value_in U v -> value_ok v.
Proof.
  intros U [t [b [n o]]] [[z [-> Hz]] [H2 [H3 [H4 _]]]]. simpl. repeat split; auto.
  all: try (destruct o; simpl in *; auto; contradiction).
Qed.

Lemma vh_to_stack_at : forall gv (s : list (reptype tValue)),
  field_at Ews tVM (DOT _stack) s (gv _vm) = stack_at gv s.
Proof. intros. unfold stack_at. rewrite field_at_data_at. reflexivity. Qed.

(* The vm's fields, once: unfold_data_at on tVM takes minutes per use. *)
Lemma vh_vm_unfold : forall gv (frs : list (reptype tFrame)) (fc : val) (stk : list (reptype tValue))
    (sp : val) (gl st : reptype tTable) (ini ou ob : val),
  data_at Ews tVM (frs, (fc, (stk, (sp, (gl, (st, (ini, (ou, ob)))))))) (gv _vm) =
  field_at Ews tVM (DOT _frames) frs (gv _vm) * field_at Ews tVM (DOT _frameCount) fc (gv _vm) *
  spacer Ews 1540 1544 (gv _vm) * stack_at gv stk *
  field_at Ews tVM (DOT _stackTop) sp (gv _vm) * field_at Ews tVM (DOT _globals) gl (gv _vm) *
  field_at Ews tVM (DOT _strings) st (gv _vm) * field_at Ews tVM (DOT _initString) ini (gv _vm) *
  field_at Ews tVM (DOT _openUpvalues) ou (gv _vm) * field_at Ews tVM (DOT _objects) ob (gv _vm).
Proof.
  intros. unfold_data_at (data_at _ tVM _ _). rewrite vh_to_stack_at.
  apply pred_ext; cancel.
Qed.

Definition vm_tup (frs : list (reptype tFrame)) (fc : val) (stk : list (reptype tValue))
    (sp : val) (gl st : reptype tTable) (ini ou ob : val) : reptype tVM.
Proof.
  change (reptype tVM) with (list (reptype tFrame) * (val * (list (reptype tValue) *
    (val * (reptype tTable * (reptype tTable * (val * (val * val))))))))%type.
  exact (frs, (fc, (stk, (sp, (gl, (st, (ini, (ou, ob)))))))).
Defined.

Lemma vh_vm_unfold' : forall gv frs fc stk sp gl st ini ou ob,
  data_at Ews tVM (vm_tup frs fc stk sp gl st ini ou ob) (gv _vm) =
  field_at Ews tVM (DOT _frames) frs (gv _vm) * field_at Ews tVM (DOT _frameCount) fc (gv _vm) *
  spacer Ews 1540 1544 (gv _vm) * stack_at gv stk *
  field_at Ews tVM (DOT _stackTop) sp (gv _vm) * field_at Ews tVM (DOT _globals) gl (gv _vm) *
  field_at Ews tVM (DOT _strings) st (gv _vm) * field_at Ews tVM (DOT _initString) ini (gv _vm) *
  field_at Ews tVM (DOT _openUpvalues) ou (gv _vm) * field_at Ews tVM (DOT _objects) ob (gv _vm).
Proof. intros. exact (vh_vm_unfold gv frs fc stk sp gl st ini ou ob). Qed.

Ltac vm_unf := match goal with |- context [data_at Ews tVM _ (?g _vm)] => rewrite !(vh_vm_unfold g) end.

(* SEP indices by syntactic matching: gather_SEP with a tVM pattern
   unifies it with every clause, minutes each *)
Ltac idx_vm R := lazymatch R with
  | data_at _ tVM _ _ :: _ => constr:(0%Z)
  | _ :: ?R' => let m := idx_vm R' in let r := eval compute in (m + 1)%Z in r end.
Ltac idx_tab R g := lazymatch R with
  | table_at _ g :: _ => constr:(0%Z)
  | _ :: ?R' => let m := idx_tab R' g in let r := eval compute in (m + 1)%Z in r end.
Ltac idx_oc R := lazymatch R with
  | open_chain _ _ _ _ :: _ => constr:(0%Z)
  | _ :: ?R' => let m := idx_oc R' in let r := eval compute in (m + 1)%Z in r end.
Ltac idx_ol R := lazymatch R with
  | objlist_l _ _ _ _ :: _ => constr:(0%Z)
  | _ :: ?R' => let m := idx_ol R' in let r := eval compute in (m + 1)%Z in r end.

Lemma vh_vm_vp : forall (p : val) (X : reptype tVM) i, 0 <= i < sizeof tVM ->
  data_at Ews tVM X p |-- valid_pointer (offset_val i p).
Proof.
  intros. eapply derives_trans; [apply data_at_memory_block |].
  apply memory_block_valid_pointer; auto.
  all: try (apply readable_nonidentity; auto).
Qed.

Lemma vh_sub_pi : forall p n, isptr p -> Int.min_signed <= n <= Int.max_signed ->
  force_val (sem_sub_pi tValue Signed p (vint n)) = offset_val (- (sizeof tValue * n)) p.
Proof.
  intros. destruct p; try contradiction.
  unfold sem_sub_pi; simpl. f_equal.
  rewrite !ptrofs_of_ints_unfold.
  rewrite !Int.signed_repr by rep_lia.
  rewrite <- (Ptrofs.repr_unsigned i).
  rewrite !ptrofs_mul_repr, !ptrofs_sub_repr, ptrofs_add_repr.
  f_equal; try lia.
Qed.

Lemma vh_add_pi : forall p n, isptr p -> Int.min_signed <= n <= Int.max_signed ->
  force_val (sem_add_ptr_int tValue Signed p (vint n)) = offset_val (sizeof tValue * n) p.
Proof.
  intros. destruct p; try contradiction.
  unfold sem_add_ptr_int; simpl. f_equal.
  rewrite !ptrofs_of_ints_unfold.
  rewrite !Int.signed_repr by rep_lia.
  rewrite <- (Ptrofs.repr_unsigned i).
  rewrite !ptrofs_mul_repr, ptrofs_add_repr.
  f_equal; try lia.
Qed.

(* ---------- objects ---------- *)

Lemma vh_objlist_perm : forall gv U L1 L2 l, (forall q, In q L1 <-> In q L2) ->
  objlist_l gv U L1 l = objlist_l gv U L2 l.
Proof.
  intros gv U L1 L2 l H. induction l as [|[q k] l IH]; simpl; auto.
  rewrite IH. f_equal.
  destruct (in_dec Val.eq q L1), (in_dec Val.eq q L2); auto; exfalso.
  - apply n. apply H; auto.
  - apply n. apply H; auto.
Qed.

Lemma vh_open_in : forall gv U os p u, In u (map fst os) ->
  open_chain gv U os p |-- (EX h : reptype tObj, data_at Ews tObj h u) * TT.
Proof.
  intros gv U os. induction os as [|[u' i] os IH]; intros p u Hin; simpl in Hin |- *.
  - contradiction.
  - Intros c. destruct Hin as [<-|Hin].
    + Exists (vint 7, next_of u' U). cancel.
    + sep_apply (IH (head_ptr os) u Hin). Intros h. Exists h. cancel.
Qed.

Lemma vh_open_nodup : forall gv U os p, open_chain gv U os p |-- !! NoDup (map fst os).
Proof.
  intros gv U os. induction os as [|[u i] os IH]; intros p; simpl.
  - entailer!. constructor.
  - Intros c. destruct (in_dec Val.eq u (map fst os)) as [Hin|Hin].
    + sep_apply (vh_open_in gv U os (head_ptr os) u Hin). Intros h.
      sep_apply (data_at_conflict Ews tObj (vint 7, next_of u U) h u); auto.
      entailer!.
    + sep_apply (IH (head_ptr os)). entailer!. constructor; auto.
Qed.

Lemma vh_close_all : forall gv U L os p, U_ok U ->
  Forall (fun q => ~ In q (map fst os)) L ->
  open_chain gv U os p * objlist_l gv U (L ++ map fst os) U |-- objlist_l gv U L U.
Proof.
  intros gv U L os. revert L. induction os as [|[u i] os IH]; intros L p HU HL.
  - simpl. rewrite app_nil_r. entailer!.
  - assert_PROP (NoDup (map fst ((u, i) :: os))) as Hnd.
    { sep_apply (vh_open_nodup gv U ((u, i) :: os) p). entailer!. }
    simpl map in Hnd. inversion Hnd as [|? ? Hu Hnd']; subst.
    assert_PROP (Forall (fun e => In (fst e, 7) U) ((u, i) :: os)) as Hk.
    { sep_apply (vh_open_kinds gv U ((u, i) :: os) p). entailer!. }
    simpl open_chain. Intros c.
    rewrite (vh_objlist_perm gv U (L ++ u :: map fst os) (u :: L ++ map fst os))
      by (intro; simpl; rewrite !in_app_iff; simpl; tauto).
    assert (HuL : ~ In u (L ++ map fst os)).
    { rewrite in_app_iff. intros [E|E]; [|contradiction].
      rewrite Forall_forall in HL. apply (HL u E). left; auto. }
    eapply derives_trans; [| apply (IH L (head_ptr os) HU)].
    2:{ eapply Forall_impl; [| exact HL]. simpl. intros q Hq E. apply Hq. right; auto. }
    rewrite (objlist_l_lend gv U (L ++ map fst os) U u 7) by (auto; apply HU).
    cancel.
    unfold node. cbn [obj_body obj_type].
    assert (Hptr : is_pointer_or_null (head_ptr os)).
    { destruct os as [|[u2 i2] os']; simpl; auto.
      inversion Hk as [|? ? _ Hk']; subst. inversion Hk' as [|? ? Hu2 _]; subst. simpl in Hu2.
      destruct HU as [_ HU']. rewrite Forall_forall in HU'. specialize (HU' _ Hu2). simpl in HU'.
      destruct HU' as [HU' _]. destruct u2; try contradiction; simpl; auto. }
    Exists (stack_slot gv i) c (head_ptr os). entailer!.
    all: repeat split; auto.
    all: try (right; exists i; split; auto; lia).
Qed.

Lemma vh_mk_cstring : forall sh s p, ~ In Byte.zero s ->
  data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) p |-- cstring sh s p.
Proof. intros. unfold cstring. entailer!. Qed.

Lemma vh_count_split : forall sh fn (v : val),
  field_at sh tFunction (DOT _chunk DOT _constants DOT _count) v fn =
  field_at sh tVArr (DOT _count) v (field_address tFunction (DOT _chunk DOT _constants) fn).
Proof. intros. exact (field_at_app sh tFunction [StructField _count] [StructField _constants; StructField _chunk] v v fn (JMeq_refl _)). Qed.

Lemma vh_values_split : forall sh fn (v : val),
  field_at sh tFunction (DOT _chunk DOT _constants DOT _values) v fn =
  field_at sh tVArr (DOT _values) v (field_address tFunction (DOT _chunk DOT _constants) fn).
Proof. intros. exact (field_at_app sh tFunction [StructField _values] [StructField _constants; StructField _chunk] v v fn (JMeq_refl _)). Qed.

(* ---------- tactics ---------- *)

(* fold the VM back (its data_at, tables, open chain and list) *)
Ltac fold_vm gv U L js t stk frs gl st ini os :=
  lazymatch goal with |- context [SEPx ?R] =>
    let a := idx_vm R in let b := idx_tab R gl in let c := idx_tab R st in
    let d := idx_oc R in let e := idx_ol R in
    gather_SEP' (a :: b :: c :: d :: e :: nil)
  end;
  replace_SEP 0 (vm_state gv U L js t stk);
  [ unfold vm_state; go_lower; Exists frs gl st ini os; vm_unf; entailer! | ].

Ltac lits_get g m s :=
  gather_SEP (lits g);
  replace_SEP 0 (cstring Ers s m * (cstring Ers s m -* lits g));
  [ entailer!;
    first [ match goal with H : m = g ?i, Hin : In (?i, s) lit_table |- _ =>
              rewrite H; apply lits_focus; exact Hin end
          | apply lits_focus; simpl; tauto ]
  | ].

Ltac lits_put g m s :=
  sep_apply (modus_ponens_wand (cstring Ers s m) (lits g)).

Ltac fputs_side := simpl;
  repeat rewrite prop_true_andp
    by (unfold std_stream; first [left; reflexivity | right; left; reflexivity | right; right; reflexivity]);
  cancel.

Ltac bad := first [ discriminate | contradiction
  | match goal with
    | H : Int.one = Int.zero |- _ => inv H
    | H : Int.zero = Int.one |- _ => inv H
    | H : ?x <> ?x |- _ => contradiction
    | H : typed_true _ _ |- _ => inv H
    | H : typed_false _ _ |- _ => inv H
    end
  | exfalso; auto; fail ].

Ltac push_fin frs gl st ini os :=
  rewrite vh_add_pi by (auto; rep_lia); rewrite Z.mul_1_r, vh_slot_succ;
  rewrite vm_state_ni_eq; go_lower;
  repeat rewrite exp_sepcon1; Exists frs;
  repeat rewrite exp_sepcon1; Exists gl;
  repeat rewrite exp_sepcon1; Exists st;
  repeat rewrite exp_sepcon1; Exists ini;
  repeat rewrite exp_sepcon1; Exists os;
  vm_unf.

(* ---------- bodies ---------- *)

Lemma body_pop : semax_body Vprog Gprog f_pop pop_spec.
Proof.
  start_function.
  forward. forward.
  rewrite vh_sub_pi by (auto; rep_lia).
  forward.
  try (entailer!; destruct st; try contradiction; simpl; auto; fail).
  forward.
Qed.

Lemma body_runtimeError : semax_body Vprog Gprog f_runtimeError runtimeError_spec.
Proof.
  start_function.
  destruct H as [id [Hin Hm]].
  unfold vmw, stdio. Intros. repeat flatten_sepcon_in_SEP.
  forward.
  lits_get gv m ms.
  forward_call (Ers, m, ms, gv ___stderr_FILE, false, gv).
  { fputs_side. }
  lits_put gv m ms.
  forward_call (gv, U, L, js, t, stk).
  { unfold vmw, stdio. cancel. }
  entailer!.
Qed.

Lemma body_nameError : semax_body Vprog Gprog f_nameError nameError_spec.
Proof.
  start_function.
  destruct H as [id [Hin Hm]].
  unfold vmw, stdio, vm_state. Intros frs gl st ini os. repeat flatten_sepcon_in_SEP.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert (HnL : ~ In n (L ++ map fst os)).
  { eapply vh_not_lent with (k := 6); eauto; try lia; tauto. }
  assert (HU : U_ok U) by tauto.
  rewrite (objlist_l_lend gv U (L ++ map fst os) U n 6) by (auto; apply HU).
  unfold node at 1. unfold obj_body at 1. Intros s cp h.
  forward.
  lits_get gv m ms.
  forward_call (Ers, m, ms, gv ___stderr_FILE, false, gv).
  { fputs_side. }
  lits_put gv m ms.
  forward. forward.
  sep_apply (vh_mk_cstring Ews s cp ltac:(auto)).
  forward_call (Ews, cp, s, gv ___stderr_FILE, false, gv).
  { fputs_side. }
  forward.
  lits_get gv (gv ___stringlit_84) (bytes_of [39;46]).
  forward_call (Ers, gv ___stringlit_84, bytes_of [39;46], gv ___stderr_FILE, false, gv).
  { fputs_side. }
  lits_put gv (gv ___stringlit_84) (bytes_of [39;46]).
  unfold cstring. Intros.
  gather_SEP (malloc_token Ews _ n) (data_at Ews tObj _ n)
             (field_at Ews tString (DOT _length) _ n) (field_at Ews tString (DOT _chars) _ n)
             (field_at Ews tString (DOT _hash) _ n) (spacer Ews 20 24 n) (spacer Ews 36 40 n)
             (malloc_token Ews (tarray tschar _) cp) (data_at Ews (tarray tschar _) _ cp).
  replace_SEP 0 (node gv U n 6 (next_of n U)).
  { unfold node, obj_body, obj_type. cbv beta iota. go_lower. Exists s. rewrite !exp_sepcon2. Exists cp.
    rewrite !exp_sepcon2. Exists h. entailer!. }
  sep_apply (derives_refl' _ _ (eq_sym (objlist_l_lend gv U (L ++ map fst os) U n 6 ltac:(auto) HnL ltac:(apply HU)))).
  fold_vm gv U L js t stk frs gl st ini os.
  forward_call (gv, U, L, js, t, stk).
  { unfold vmw, stdio. cancel. }
  entailer!.
Qed.

Lemma body_arityError : semax_body Vprog Gprog f_arityError arityError_spec.
Proof.
  start_function.
  unfold vmw, stdio. Intros. repeat flatten_sepcon_in_SEP.
  forward.
  lits_get gv (gv ___stringlit_85) (bytes_of [69;120;112;101;99;116;101;100;32]).
  forward_call (Ers, gv ___stringlit_85, bytes_of [69;120;112;101;99;116;101;100;32], gv ___stderr_FILE, false, gv).
  { fputs_side. }
  lits_put gv (gv ___stringlit_85) (bytes_of [69;120;112;101;99;116;101;100;32]).
  forward.
  forward_call (gv, gv ___stderr_FILE, a).
  { unfold std_stream; auto. }
  forward.
  lits_get gv (gv ___stringlit_86) (bytes_of [32;97;114;103;117;109;101;110;116;115;32;98;117;116;32;103;111;116;32]).
  forward_call (Ers, gv ___stringlit_86, bytes_of [32;97;114;103;117;109;101;110;116;115;32;98;117;116;32;103;111;116;32], gv ___stderr_FILE, false, gv).
  { fputs_side. }
  lits_put gv (gv ___stringlit_86) (bytes_of [32;97;114;103;117;109;101;110;116;115;32;98;117;116;32;103;111;116;32]).
  forward.
  forward_call (gv, gv ___stderr_FILE, n).
  { unfold std_stream; auto. }
  forward.
  lits_get gv (gv ___stringlit_87) (bytes_of [46]).
  forward_call (Ers, gv ___stringlit_87, bytes_of [46], gv ___stderr_FILE, false, gv).
  { fputs_side. }
  lits_put gv (gv ___stringlit_87) (bytes_of [46]).
  forward_call (gv, U, L, js, t, stk).
  { unfold vmw, stdio. cancel. }
  entailer!.
Qed.

Lemma body_readShort : semax_body Vprog Gprog f_readShort readShort_spec.
Proof.
  start_function.
  forward_call (f, v_high, cl, fn, code, pos, cap, bs, sh, Tsh).
  match goal with H : code_ok _ _ _ |- _ => destruct H as [Hpos [Hcap Hb]] end.
  destruct (pos <? Zlength bs) eqn:E1.
  - apply Z.ltb_lt in E1.
    apply semax_if_seq. forward_if; [bad |].
    forward_call (f, v_low, cl, fn, code, pos + 1, cap, bs, sh, Tsh).
    { repeat split; auto; try rep_lia. }
    destruct (pos + 1 <? Zlength bs) eqn:E2.
    + apply Z.ltb_lt in E2.
      forward. forward_if; [bad|].
      pose proof (proj1 (Forall_Znth bs _) Hb pos ltac:(lia)) as B1.
      pose proof (proj1 (Forall_Znth bs _) Hb (pos+1) ltac:(lia)) as B2.
      simpl in B1, B2.
      forward.
      { entailer!. simpl. try rewrite Int.unsigned_repr by rep_lia. rep_lia. }
      forward.
      { entailer!. simpl. try rewrite Int.unsigned_repr by rep_lia. rep_lia. }
      forward. forward.
      entailer!.
      replace (pos + 1 + 1) with (pos + 2) by lia. rewrite Int.zero_ext_idem by lia. cancel.
    + forward. forward_if; [| bad].
      forward. entailer!.
  - apply Z.ltb_ge in E1.
    apply semax_if_seq. forward_if; [| bad].
    forward. forward_if; [| bad].
    forward.
    replace (pos + 1 <? Zlength bs) with false by (symmetry; apply Z.ltb_ge; lia).
    entailer!.
Qed.

Lemma body_readConstant : semax_body Vprog Gprog f_readConstant readConstant_spec.
Proof.
  start_function.
  match goal with H : code_ok _ _ _ |- _ => pose proof H as Hok; destruct H as [Hpos [Hcap Hb]] end.
  assert_PROP (field_compatible tFunction (DOT _chunk DOT _constants) fn) as FC.
  { entailer!. unfold field_compatible in *. destruct H2 as [? [? [? [? HL]]]].
    repeat split; auto.
    all: simpl; try (unfold in_members; simpl; tauto). }
  rewrite vh_count_split, vh_values_split.
  unfold frame_code. Intros. repeat flatten_sepcon_in_SEP.
  forward. forward. forward.
  sep_apply (vh_fc_fold f cl fn pos bs cap code sh).
  forward_call (f, v_index, cl, fn, code, pos, cap, bs, sh, Tsh).
  match goal with |- context [temp _constants ?x] =>
    assert (Hx : x = field_address tFunction (DOT _chunk DOT _constants) fn);
    [ unfold field_address; rewrite if_true by auto; simpl; normalize | rewrite Hx; clear Hx ] end.
  assert (Hca : isptr (field_address tFunction (DOT _chunk DOT _constants) fn))
    by (apply field_address_isptr; auto).
  remember (field_address tFunction (DOT _chunk DOT _constants) fn) as ca eqn:Eca.
  assert_PROP (field_compatible tVArr (DOT _count) ca /\ field_compatible tVArr (DOT _values) ca) as FcFv.
  { entailer!. }
  destruct FcFv as [Fc Fv].
  assert (Oc : offset_val 4 ca = field_address tVArr (DOT _count) ca)
    by (rewrite field_address_offset by auto; reflexivity).
  assert (Ov : offset_val 8 ca = field_address tVArr (DOT _values) ca)
    by (rewrite field_address_offset by auto; reflexivity).
  destruct (pos <? Zlength bs) eqn:E1.
  - apply Z.ltb_lt in E1.
    pose proof (proj1 (Forall_Znth bs _) Hb pos ltac:(lia)).
    apply semax_if_seq. forward_if; [bad |].
    forward.
    { entailer!. simpl. try rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    forward. forward.
    destruct (Znth pos bs <? nv) eqn:E2.
    + apply Z.ltb_lt in E2.
      forward_if.
      { exfalso. destruct (zlt (Znth pos bs) nv); [discriminate | lia]. }
      simpl in H. assert (isptr varr) by (apply H1; lia).
      forward. forward.
      forward.
      rewrite vh_add_pi by (auto; rep_lia).
      forward.
      try subst ca. rewrite vh_count_split, vh_values_split. simpl andb. entailer!.
    + apply Z.ltb_ge in E2.
      forward_if; [ | exfalso; destruct (zlt (Znth pos bs) nv); [lia | discriminate] ].
      forward. try subst ca. rewrite vh_count_split, vh_values_split. simpl andb. entailer!.
  - apply semax_if_seq. forward_if; [| bad].
    forward. forward_if; [| bad].
    forward. try subst ca. rewrite vh_count_split, vh_values_split. simpl andb. entailer!.
Qed.

Lemma body_readString : semax_body Vprog Gprog f_readString readString_spec.
Proof.
  start_function.
  forward_call (f, v_constant, cl, fn, code, pos, cap, bs, sh, Tsh, nv, varr).
  destruct (andb (pos <? Zlength bs) (Znth pos bs <? nv)) eqn:E.
  - apply semax_if_seq. forward_if; [bad|].
    Intros. forward.
    forward_call (shv, sho, offset_val (sizeof tValue * Znth pos bs) varr, t, bv, fv, ov, k, nx, 6).
    destruct (andb (zeq t 3) (zeq k 6)) eqn:E2.
    + forward. forward_if; [bad|]. forward. forward. forward. forward. entailer!.
    + forward. forward_if; [|bad]. forward. entailer!.
  - apply semax_if_seq. forward_if; [|bad]. forward. forward_if; [|bad].
    forward. entailer!.
Qed.

Lemma push_ovf : forall gv U L L0 js t stk R, push_frame gv U L L0 js t stk R ->
  vm_state gv U L js t stk * lits gv * stdio gv * mem_mgr gv * R |-- vmw gv U L0 js t stk * TT.
Proof. intros. unfold push_frame, vmw in *. eapply derives_trans; [|exact H]. cancel. Qed.

Lemma vh_slot_inj : forall gv a b, field_compatible tVM (DOT _stack) (gv _vm) ->
  0 <= a <= 16384 -> 0 <= b <= 16384 -> stack_slot gv a = stack_slot gv b -> a = b.
Proof.
  intros gv a b FC Ha Hb E. unfold stack_slot in E.
  rewrite field_address_offset in E by auto.
  destruct FC as [Hp [_ [Hsz _]]].
  destruct (gv _vm) as [| | | | | blk o]; try contradiction.
  simpl in E, Hsz. inv E.
  pose proof (Ptrofs.unsigned_range o) as Ho.
  match goal with H : Ptrofs.Z_mod_modulus _ = _ |- _ => rename H into E end.
  rewrite !Ptrofs.Z_mod_modulus_eq, Ptrofs.add_unsigned in E.
  rewrite (Ptrofs.unsigned_repr 1544), (Ptrofs.unsigned_repr (24 * a)),
    (Ptrofs.unsigned_repr (24 * b)) in E by rep_lia.
  rewrite (Ptrofs.unsigned_repr (Ptrofs.unsigned o + 1544)) in E by rep_lia.
  rewrite !Z.mod_small in E by rep_lia.
  lia.
Qed.

Lemma vh_vmw_ni_split : forall ni gv U L js t stk,
  vmw_ni ni gv U L js t stk = vm_state_ni ni gv U L js t stk * lits gv * stdio gv * mem_mgr gv.
Proof. intros. destruct ni; reflexivity. Qed.

Lemma body_push : semax_body Vprog Gprog f_push push_spec.
Proof.
  start_function.
  match goal with H : ni = true -> _ |- _ => rename H into Hni end.
  unfold POSTCONDITION, abbreviate. rewrite !vh_vmw_ni_split.
  rewrite vm_state_ni_eq. Intros frs gl st ini os. repeat flatten_sepcon_in_SEP.
  assert_PROP (field_compatible tVM (DOT _stack) (gv _vm)) as FCs.
  { entailer!. }
  assert (Hvm : isptr (gv _vm)) by (destruct FCs; auto).
  assert (Hst : isptr (stack_slot gv t)).
  { unfold stack_slot. apply isptr_offset_val'. apply field_address_isptr; auto. }
  assert (Hend : force_val (sem_add_ptr_int tValue Signed (offset_val 1544 (gv _vm))
                  (Vint (Int.mul (Int.repr 64) (Int.add (Int.repr 255) (Int.repr 1)))))
                 = stack_slot gv 16384).
  { unfold stack_slot. rewrite field_address_offset by auto. simpl nested_field_offset.
    change (Int.mul (Int.repr 64) (Int.add (Int.repr 255) (Int.repr 1))) with (Int.repr 16384).
    rewrite vh_add_pi by (auto; rep_lia). reflexivity. }
  forward.
  forward_if (t < 16384).
  { unfold stack_slot. rewrite field_address_offset by auto. simpl nested_field_offset.
    rewrite offset_offset_val.
    apply denote_tc_test_eq_split;
    repeat apply sepcon_valid_pointer1; apply vh_vm_vp; simpl; rep_lia. }
  - destruct ni.
    { exfalso. specialize (Hni eq_refl).
      assert (t = 16384); [|lia].
      match goal with H : stack_slot gv t = _ |- _ =>
        rewrite ?Hend in H; apply (vh_slot_inj gv t 16384 FCs); [lia | lia | exact H] end. }
    change (ini_ok false U ini) with (In (ini, 6) U) in *.
    fold_vm gv U L js t stk frs gl st ini os.
    match goal with HF : push_frame _ _ _ _ _ _ _ ?R |- _ =>
      sep_apply (push_ovf gv U L L0 js t stk R HF) end.
    repeat flatten_sepcon_in_SEP.
    forward_call (gv, U, L0, js, t, stk, gv ___stringlit_89, bytes_of [83;116;97;99;107;32;111;118;101;114;102;108;111;119;46]).
    all: try solve [entailer!; try (exists ___stringlit_89; split; [simpl; tauto | auto])].
    all: try solve [exists ___stringlit_89; split; [simpl; tauto | auto]].
    all: try solve [split; [exists ___stringlit_89; split; [simpl; tauto | auto] | auto]].
    forward_call 70.
    contradiction.
  - assert (t <> 16384) by (intro; subst t; congruence).
    forward. entailer!.
  - Intros.
    vm_unf. repeat flatten_sepcon_in_SEP.
    match goal with HH : value_in U v |- _ => pose proof (vh_value_in_ok _ _ HH) as Hv end.
    forward.
    destruct src as [k|];
      match goal with HS : push_src _ _ _ _ _ _ _ |- _ => unfold push_src in HS end.
    + match goal with HS : vp = _ /\ _ |- _ => destruct HS as [? [? ?]] end. subst vp v.
      destruct (Z.eq_dec k t).
      * subst k. sep_apply (vh_stack_focus gv stk t ltac:(lia) ltac:(assumption)).
        forward_call (Ews, stack_slot gv t, stack_slot gv t, Znth t stk, true).
        { cancel. }
        sep_apply (vh_stack_unfocus gv stk t (Znth t stk)).
        match goal with |- context [push_res ?a ?b ?c ?d ?e ?f ?g] => sep_apply (push_res_post a b c d e f g) end.
        forward.
        forward.
        push_fin frs gl st ini os. entailer!.
        all: try first [list_solve | (apply Forall_upd_Znth; auto) | (eapply Forall_impl; [|eassumption]; simpl; intros; lia)].
      * sep_apply (vh_stack_focus2 gv stk t k ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)).
        sep_apply (data_at_data_at_ Ews tValue (Znth t stk) (stack_slot gv t)).
        forward_call (Ews, stack_slot gv t, stack_slot gv k, Znth k stk, false).
        { simpl. cancel. }
        sep_apply (vh_stack_unfocus2 gv stk t k (Znth k stk)).
        match goal with |- context [push_res ?a ?b ?c ?d ?e ?f ?g] => sep_apply (push_res_post a b c d e f g) end.
        forward.
        forward.
        push_fin frs gl st ini os. entailer!.
        all: try first [list_solve | (apply Forall_upd_Znth; auto) | (eapply Forall_impl; [|eassumption]; simpl; intros; lia)].
    + match goal with HS : push_res _ _ _ _ _ _ _ |-- _ |- _ => sep_apply HS end.
      repeat flatten_sepcon_in_SEP.
      sep_apply (vh_stack_focus gv stk t ltac:(lia) ltac:(assumption)).
      sep_apply (data_at_data_at_ Ews tValue (Znth t stk) (stack_slot gv t)).
      forward_call (sh, stack_slot gv t, vp, v, false).
      { simpl. cancel. }
      sep_apply (vh_stack_unfocus gv stk t v).
      sep_apply (modus_ponens_wand (data_at sh tValue v vp) (push_res gv U sh vp v None lq)).
      sep_apply (push_res_post gv U sh vp v None lq).
      forward.
      forward.
      push_fin frs gl st ini os. entailer!.
      all: try first [list_solve | (apply Forall_upd_Znth; auto) | (eapply Forall_impl; [|eassumption]; simpl; intros; lia)].
Qed.

Lemma body_freeVM : semax_body Vprog Gprog f_freeVM freeVM_spec.
Proof.
  start_function.
  unfold vmw, vm_state. Intros frs gl st ini os. repeat flatten_sepcon_in_SEP.
  unfold table_at. Intros cnt1 cap1 es1 e1 cnt2 cap2 es2 e2.
  subst gl st.
  vm_unf. repeat flatten_sepcon_in_SEP.
  rewrite (field_at_data_at Ews tVM (DOT _globals)).
  rewrite (field_at_data_at Ews tVM (DOT _strings)).
  simpl nested_field_type.
  forward_call (field_address tVM (DOT _globals) (gv _vm), cnt1, cap1, es1, e1, gv).
  forward_call (field_address tVM (DOT _strings) (gv _vm), cnt2, cap2, es2, e2, gv).
  forward.
  assert (HU : U_ok U) by tauto.
  sep_apply (vh_close_all gv U [] os (head_ptr os) HU (Forall_nil _)).
  forward_call (gv, U).
  replace (Vlong (Int64.repr (Int.signed (Int.repr 0)))) with nullval by reflexivity.
  Exists (vm_tup frs (vint (Zlength js)) stk (stack_slot gv t) (table_val 0 0 nullval)
           (table_val 0 0 nullval) nullval (head_ptr os) (head_ptr U)).
  rewrite (vh_vm_unfold' gv), (field_at_data_at Ews tVM (DOT _globals)), (field_at_data_at Ews tVM (DOT _strings)).
  simpl nested_field_type.
  entailer!.
Qed.

Lemma vh_table_open : forall U tv, table_at U tv |--
  EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    !! (tv = table_val cnt cap e /\ table_in U cnt cap es) && table_heap cap es e.
Proof. intros. unfold table_at. apply derives_refl. Qed.

Lemma vh_table_close : forall U cnt cap es e, table_in U cnt cap es ->
  table_heap cap es e |-- table_at U (table_val cnt cap e).
Proof. intros. unfold table_at. Exists cnt cap es e. entailer!. Qed.

Lemma vh_meth_open : forall U tv, meth_at U tv |--
  EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    !! (tv = table_val cnt cap e /\ table_in U cnt cap es /\ Forall (meth_ok U) es) &&
    table_heap cap es e.
Proof. intros. unfold meth_at. apply derives_refl. Qed.

Lemma vh_meth_close : forall U cnt cap es e, table_in U cnt cap es -> Forall (meth_ok U) es ->
  table_heap cap es e |-- meth_at U (table_val cnt cap e).
Proof. intros. unfold meth_at. Exists cnt cap es e. entailer!. Qed.

(* a table set with a closure keeps a method table *)
Lemma meth_ok_set : forall U es es' (key : val) (v : reptype tValue),
  Forall (meth_ok U) es ->
  (exists b n o, v = (vint 3, (b, (n, o))) /\ In (o, 2) U) ->
  (forall x, In x es' -> fst x <> nullval -> In x es \/ x = (key, v)) ->
  Forall (meth_ok U) es'.
Proof.
  intros U es es' key v Hes Hv Hr. apply Forall_forall. intros x Hx Hn.
  destruct (Hr x Hx Hn) as [Hi | ->].
  - rewrite Forall_forall in Hes. apply (Hes x Hi Hn).
  - simpl. exact Hv.
Qed.

Lemma vh_node1_fold : forall gv U k nx cn cnt cap es e, In (cn, 6) U -> table_in U cnt cap es ->
  Forall (meth_ok U) es ->
  malloc_token Ews (tarray tClass 1) k * data_at Ews tObj (vint 1, nx) k *
  field_at Ews tClass (DOT _name) cn k *
  data_at Ews tTable (table_val cnt cap e) (field_address tClass (DOT _methods) k) *
  table_heap cap es e |-- node gv U k 1 nx.
Proof.
  intros. sep_apply (vh_meth_close U cnt cap es e H0 H1).
  unfold node. simpl obj_body. simpl obj_type.
  rewrite exp_sepcon2. Exists cn. rewrite exp_sepcon2. Exists (table_val cnt cap e).
  rewrite (field_at_data_at Ews tClass (DOT _methods)). simpl nested_field_type.
  entailer!.
Qed.

Ltac vm_fin frs gl st ini os :=
  unfold vmw, vm_state; go_lower;
  repeat rewrite exp_sepcon1; Exists frs;
  repeat rewrite exp_sepcon1; Exists gl;
  repeat rewrite exp_sepcon1; Exists st;
  repeat rewrite exp_sepcon1; Exists ini;
  repeat rewrite exp_sepcon1; Exists os;
  vm_unf.

Lemma body_defineMethod : semax_body Vprog Gprog f_defineMethod defineMethod_spec.
Proof.
  start_function.
  unfold vmw, vm_state. Intros frs gl st ini os. repeat flatten_sepcon_in_SEP.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert_PROP (NoDup (map fst os)) as Hnd.
  { sep_apply (vh_open_nodup gv U os (head_ptr os)). entailer!. }
  assert_PROP (field_compatible tVM (DOT _stack) (gv _vm)) as FCs.
  { entailer!. }
  assert (HU : U_ok U) by auto.
  assert (Hst : forall j, isptr (stack_slot gv j)).
  { intro j. unfold stack_slot. apply isptr_offset_val'. apply field_address_isptr; auto. }
  vm_unf. repeat flatten_sepcon_in_SEP.
  forward_call (gv, 0, stack_slot gv t).
  forward_call (gv, 1, stack_slot gv t).
  replace (offset_val (- (1 + 0) * sizeof tValue) (stack_slot gv t)) with (stack_slot gv (t - 1))
    by (unfold stack_slot; rewrite offset_offset_val; f_equal; simpl; lia).
  replace (offset_val (- (1 + 1) * sizeof tValue) (stack_slot gv t)) with (stack_slot gv (t - 2))
    by (unfold stack_slot; rewrite offset_offset_val; f_equal; simpl; lia).
  match goal with H : obj_val U 1 _ |- _ => destruct H as [b2 [n2 [k [E2 Hk]]]] end.
  match goal with H : obj_val U 2 _ |- _ => destruct H as [b1 [n1 [m [E1 Hm]]]] end.
  assert (Hl : Zlength stk = 16384) by auto.
  sep_apply (vh_stack_focus gv stk (t - 2) ltac:(lia) Hl).
  repeat flatten_sepcon_in_SEP.
  assert (Ek : snd (snd (snd (Znth (t - 2) stk))) = k) by (rewrite E2; reflexivity).
  assert (Et : fst (Znth (t - 2) stk) = vint 3) by (rewrite E2; reflexivity).
  assert (Hkp : isptr k).
  { destruct HU as [_ HU']. rewrite Forall_forall in HU'. destruct (HU' _ Hk) as [Hp _]. exact Hp. }
  forward.
  sep_apply (vh_stack_unfocus gv stk (t - 2) (Znth (t - 2) stk)).
  rewrite upd_Znth_triv by (auto; lia).
  match goal with |- context [temp _t'3 ?x] => replace x with k by (rewrite E2; reflexivity) end.
  forward.
  assert (HkL : ~ In k ([] ++ map fst os)).
  { eapply vh_not_lent with (k := 1); eauto; try lia; auto. }
  rewrite (objlist_l_lend gv U ([] ++ map fst os) U k 1) by (auto; apply HU).
  unfold node at 1. cbn [obj_body obj_type]. Intros cn tv.
  sep_apply (vh_meth_open U tv). Intros cnt cap es e.
  subst tv.
  assert_PROP (field_compatible tClass (DOT _methods) k) as FCm by entailer!.
  rewrite (field_at_data_at Ews tClass (DOT _methods)). simpl nested_field_type.
  sep_apply (vh_stack_focus gv stk (t - 1) ltac:(lia) Hl).
  repeat flatten_sepcon_in_SEP.
  assert (Hv : value_in U (Znth (t - 1) stk)) by (apply Forall_Znth; auto; lia).
  forward_call (gv, field_address tClass (DOT _methods) k, cnt, cap, es, e, nm, U,
                k :: [] ++ map fst os, Ews, stack_slot gv (t - 1), Znth (t - 1) stk).
  { unfold lent_ok. simpl app.
    split; [constructor; [exact HkL | exact Hnd] |].
    constructor; [exists 1; split; [lia | auto] |].
    simpl. rewrite Forall_forall. intros q Hq. apply in_map_iff in Hq.
    destruct Hq as [[u i] [<- Hi]]. rewrite Forall_forall in Hos. exists 7; split; [lia | apply (Hos _ Hi)]. }
  Intros vret. destruct vret as [[[[b cnt'] cap'] es'] e']. simpl fst; simpl snd. Intros.
  sep_apply (vh_stack_unfocus gv stk (t - 1) (Znth (t - 1) stk)).
  rewrite upd_Znth_triv by (auto; lia).
  assert (Hmo : Forall (meth_ok U) es').
  { apply (meth_ok_set U es es' nm (Znth (t - 1) stk));
      [ assumption | exists b1, n1, m; split; assumption | assumption ]. }
  sep_apply (vh_node1_fold gv U k (next_of k U) cn cnt' cap' es' e'); auto.
  sep_apply (derives_refl' _ _ (eq_sym (objlist_l_lend gv U ([] ++ map fst os) U k 1 ltac:(auto) HkL ltac:(apply HU)))).
  forward_call (gv, stack_slot gv t).
  rewrite vh_slot_pred.
  assert (Hjs' : Forall (fun j => 0 <= j <= t - 1) js).
  { apply Forall_forall; intros j Hj.
    match goal with H1 : Forall (fun j => 0 <= j <= t) js, H2 : Forall (fun j => j <= t - 1) js |- _ =>
      rewrite Forall_forall in H1, H2; specialize (H1 j Hj); specialize (H2 j Hj); lia end. }
  cbv [stackframe_of fn_vars f_defineMethod map fold_right]. rewrite sepcon_emp.
  vm_fin frs gl st ini os.
  entailer!. apply derives_refl.
Qed.

(* ---------- call ---------- *)

Lemma vh_node2_fun : forall gv U cl nx,
  node gv U cl 2 nx |-- EX f : val, !! In (f, 3) U &&
    (field_at Ews tClosure (DOT _function) f cl *
     (field_at Ews tClosure (DOT _function) f cl -* node gv U cl 2 nx)).
Proof.
  intros. unfold node at 1. cbn [obj_body]. Intros f n ups us. Exists f.
  entailer!. rewrite <- wand_sepcon_adjoint. unfold node. cbn [obj_body].
  Exists f (Zlength us) ups us. entailer!.
Qed.

Lemma vh_node3_arity : forall gv U f nx,
  node gv U f 3 nx |-- EX ar : Z, !! (0 <= ar <= Int.max_signed) &&
    (field_at Ews tFunction (DOT _arity) (vint ar) f *
     (field_at Ews tFunction (DOT _arity) (vint ar) f -* node gv U f 3 nx)).
Proof.
  intros. unfold node at 1. cbn [obj_body].
  Intros ar uc nm bs ls cap code lines vals vcap varr. unfold fun_body at 1. Intros.
  Exists ar. entailer!. rewrite <- wand_sepcon_adjoint. unfold node. cbn [obj_body].
  Exists ar uc nm bs ls cap code lines vals vcap varr. unfold fun_body. entailer!.
Qed.

Lemma vh_lend : forall gv U LL q k, U_ok U -> In (q, k) U -> ~ In q LL ->
  objlist_l gv U LL U = node gv U q k (next_of q U) * objlist_l gv U (q :: LL) U.
Proof. intros. apply objlist_l_lend; auto. apply H. Qed.

Lemma vh_kind_ne : forall U q k1 q' k2, U_ok U -> In (q, k1) U -> In (q', k2) U -> k1 <> k2 -> q <> q'.
Proof. intros. intro E. subst. apply H2. eapply vh_U_kind; eauto. Qed.

Lemma vh_frame_slot : forall gv t a, isptr (stack_slot gv t) ->
  0 <= a <= 255 ->
  force_val (sem_sub_pi tValue Signed
     (force_val (sem_sub_pi tValue Signed (stack_slot gv t) (vint a))) (vint 1))
  = stack_slot gv (t - a - 1).
Proof.
  intros.
  rewrite (vh_sub_pi (stack_slot gv t) a) by (auto; rep_lia).
  rewrite vh_sub_pi by (try apply isptr_offset_val'; auto; rep_lia).
  unfold stack_slot. rewrite !offset_offset_val. f_equal. simpl. lia.
Qed.

Lemma vh_add_pf : forall p n, isptr p -> Int.min_signed <= n <= Int.max_signed ->
  force_val (sem_add_ptr_int tFrame Signed p (vint n)) = offset_val (sizeof tFrame * n) p.
Proof.
  intros. destruct p; try contradiction.
  unfold sem_add_ptr_int; simpl. f_equal.
  rewrite !ptrofs_of_ints_unfold.
  rewrite !Int.signed_repr by rep_lia.
  rewrite <- (Ptrofs.repr_unsigned i).
  rewrite !ptrofs_mul_repr, ptrofs_add_repr.
  f_equal; try lia.
Qed.

Ltac vm_fin_ng frs gl st ini os :=
  unfold vmw, vm_state;
  repeat rewrite exp_sepcon1; Exists frs;
  repeat rewrite exp_sepcon1; Exists gl;
  repeat rewrite exp_sepcon1; Exists st;
  repeat rewrite exp_sepcon1; Exists ini;
  repeat rewrite exp_sepcon1; Exists os;
  vm_unf.

Lemma vh_frames_push : forall gv U (js : list Z) (frs : list (reptype tFrame)) t ar cl,
  Zlength frs = 64 -> Zlength js < 64 -> In (cl, 2) U ->
  Forall (fun j => j <= t - ar - 1) js -> 0 <= t - ar - 1 ->
  Forall (fun j => 0 <= j <= t) js -> 0 <= ar ->
  (forall a, 0 <= a < Zlength js -> frame_in gv U (Znth a frs) (Znth a js)) ->
  (forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) ->
  Zlength (upd_Znth (Zlength js) frs (cl, (vint 0, stack_slot gv (t - ar - 1)))) = 64 /\
  Zlength (js ++ [t - ar - 1]) <= 64 /\
  (forall a : Z, 0 <= a < Zlength (js ++ [t - ar - 1]) ->
     frame_in gv U (Znth a (upd_Znth (Zlength js) frs (cl, (vint 0, stack_slot gv (t - ar - 1)))))
       (Znth a (js ++ [t - ar - 1]))) /\
  (forall a b : Z, 0 <= a <= b /\ b < Zlength (js ++ [t - ar - 1]) ->
     Znth a (js ++ [t - ar - 1]) <= Znth b (js ++ [t - ar - 1])) /\
  Forall (fun j : Z => 0 <= j <= t) (js ++ [t - ar - 1]).
Proof.
  intros gv U js frs t ar cl Hf Hj Hcl Hle Ht Hr Har Hin Hsrt.
  pose proof (Zlength_nonneg js) as Hn.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  repeat split.
  - rewrite upd_Znth_Zlength; lia.
  - lia.
  - intros a Ha. destruct (zlt a (Zlength js)).
    + rewrite upd_Znth_diff by lia. rewrite app_Znth1 by lia. apply Hin; lia.
    + assert (a = Zlength js) by lia. subst a.
      rewrite upd_Znth_same by lia. rewrite app_Znth2 by lia. rewrite Z.sub_diag, Znth_0_cons.
      unfold frame_in. split; auto. split; [exists 0; split; [reflexivity | rep_lia] | reflexivity].
  - intros a b [Hab Hb]. destruct (zlt b (Zlength js)).
    + rewrite !app_Znth1 by lia. apply Hsrt; lia.
    + assert (b = Zlength js) by lia. subst b.
      rewrite (@app_Znth2 Z _ js _ (Zlength js)) by lia. rewrite Z.sub_diag, Znth_0_cons.
      destruct (zlt a (Zlength js)).
      * rewrite app_Znth1 by lia. rewrite Forall_forall in Hle. apply Hle. apply Znth_In; lia.
      * assert (a = Zlength js) by lia. subst a.
        rewrite app_Znth2 by lia. rewrite Z.sub_diag, Znth_0_cons. lia.
  - apply Forall_app; split; auto. constructor; [lia | constructor].
Qed.

Lemma body_call: semax_body Vprog Gprog f_call call_spec.
Proof.
  start_function.
  unfold vmw, vm_state. Intros frs gl st ini os. repeat flatten_sepcon_in_SEP.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert (HU : U_ok U) by auto.
  assert (Hcl : ~ In cl ([] ++ map fst os)).
  { eapply vh_not_lent with (k := 2); eauto; try lia; auto. }
  rewrite (vh_lend gv U ([] ++ map fst os) cl 2) by auto.
  sep_apply (vh_node2_fun gv U cl (next_of cl U)). Intros f.
  assert (Hf : ~ In f (cl :: [] ++ map fst os)).
  { intros [E|E]; [ eapply (vh_kind_ne U f 3 cl 2); eauto; lia |].
    revert E. eapply vh_not_lent with (k := 3); eauto; try lia; auto. }
  rewrite (vh_lend gv U (cl :: [] ++ map fst os) f 3) by auto.
  sep_apply (vh_node3_arity gv U f (next_of f U)). Intros ar.
  forward. forward.
  forward_if.
  - forward. forward.
    sep_apply (modus_ponens_wand (field_at Ews tFunction (DOT _arity) (vint ar) f) (node gv U f 3 (next_of f U))).
    sep_apply (derives_refl' _ _ (eq_sym (vh_lend gv U (cl :: [] ++ map fst os) f 3 HU ltac:(assumption) Hf))).
    sep_apply (modus_ponens_wand (field_at Ews tClosure (DOT _function) f cl) (node gv U cl 2 (next_of cl U))).
    sep_apply (derives_refl' _ _ (eq_sym (vh_lend gv U ([] ++ map fst os) cl 2 HU ltac:(assumption) Hcl))).
    fold_vm gv U (@nil val) js t stk frs gl st ini os.
    forward_call (gv, U, @nil val, js, t, stk, ar, a).
    { unfold vmw. cancel. }
    { repeat split; try rep_lia; try (right; reflexivity). }
    forward.
    Exists false. entailer!.
  - sep_apply (modus_ponens_wand (field_at Ews tFunction (DOT _arity) (vint ar) f) (node gv U f 3 (next_of f U))).
    sep_apply (derives_refl' _ _ (eq_sym (vh_lend gv U (cl :: [] ++ map fst os) f 3 HU ltac:(assumption) Hf))).
    sep_apply (modus_ponens_wand (field_at Ews tClosure (DOT _function) f cl) (node gv U cl 2 (next_of cl U))).
    sep_apply (derives_refl' _ _ (eq_sym (vh_lend gv U ([] ++ map fst os) cl 2 HU ltac:(assumption) Hcl))).
    forward.
    forward_if.
    + fold_vm gv U (@nil val) js t stk frs gl st ini os.
      forward_call (gv, U, @nil val, js, t, stk, gv ___stringlit_89, bytes_of [83;116;97;99;107;32;111;118;101;114;102;108;111;119;46]).
      { unfold vmw. entailer!. all: try (exists ___stringlit_89; split; [simpl; tauto | auto]). }
      { split; [exists ___stringlit_89; split; [simpl; tauto | auto] | right; reflexivity]. }
      forward.
      Exists false. entailer!.
    + assert (Hjs : Zlength js < 64) by (assert (Zlength js <> 64) by (intro E; rewrite E in *; contradiction); lia).
      assert_PROP (field_compatible tVM (DOT _stack) (gv _vm)) as FCs.
      { entailer!. }
      assert (Hst : isptr (stack_slot gv t)).
      { unfold stack_slot. apply isptr_offset_val'. apply field_address_isptr; auto. }
      vm_unf. repeat flatten_sepcon_in_SEP.
      assert (Hvm : isptr (gv _vm)) by (destruct FCs; auto).
      assert_PROP (field_compatible tVM [ArraySubsc (Zlength js); StructField _frames] (gv _vm)) as FCf.
      { entailer!. pose proof (Zlength_nonneg js). rewrite field_compatible_cons; simpl; split; try lia; auto. }
      assert (Hfr : force_val (sem_add_ptr_int tFrame Signed (offset_val 0 (gv _vm))
                       (vint (Zlength js))) =
                    field_address tVM [ArraySubsc (Zlength js); StructField _frames] (gv _vm)).
      { rewrite vh_add_pf by (try apply isptr_offset_val'; auto; rep_lia). rewrite field_address_offset by auto.
        rewrite !offset_offset_val. f_equal; try (simpl; lia). }
      change ([ArraySubsc (Zlength js); StructField _frames]) with ([ArraySubsc (Zlength js)] ++ [StructField _frames]) in Hfr.
      rewrite field_address_app in Hfr. simpl nested_field_type in Hfr.
      forward. forward. forward.
      match goal with |- context [temp _frame ?x] =>
        replace x with (field_address (tarray tFrame 64) [ArraySubsc (Zlength js)] (field_address tVM (DOT _frames) (gv _vm)))
          by (rewrite <- Hfr; reflexivity) end.
      rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
      assert_PROP (field_compatible (tarray tFrame 64) [] (field_address tVM (DOT _frames) (gv _vm))) as FCa.
      { entailer!. }
      rewrite (focus_elem Ews tFrame 64 (Zlength js) frs) by (auto; pose proof (Zlength_nonneg js); lia).
      repeat flatten_sepcon_in_SEP.
      assert_PROP (field_compatible tFrame [] (field_address (tarray tFrame 64) [ArraySubsc (Zlength js)]
                     (field_address tVM (DOT _frames) (gv _vm)))) as FCe.
      { entailer!. }
      remember (field_address (tarray tFrame 64) [ArraySubsc (Zlength js)]
                     (field_address tVM (DOT _frames) (gv _vm))) as fr eqn:Efr.
      assert (O0 : offset_val 0 fr = field_address tFrame (DOT _closure) fr)
        by (rewrite field_address_offset by auto with field_compatible; reflexivity).
      assert (O8 : offset_val 8 fr = field_address tFrame (DOT _ip) fr)
        by (rewrite field_address_offset by auto with field_compatible; reflexivity).
      assert (O16 : offset_val 16 fr = field_address tFrame (DOT _slots) fr)
        by (rewrite field_address_offset by auto with field_compatible; reflexivity).
      forward. forward. forward.
      forward.
      { entailer!. rewrite vh_sub_pi by (auto; rep_lia). apply isptr_offset_val'; auto. }
      forward.
      Exists true.
      try subst fr.
      cbv beta iota. apply andp_right; [apply prop_right; reflexivity |].
      vm_fin_ng (upd_Znth (Zlength js) frs (cl, (vint 0, stack_slot gv (t - ar - 1)))) gl st ini os.
      rewrite vh_frame_slot by (auto; lia).
      rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
      rewrite <- (focus_elem_upd Ews tFrame 64 (Zlength js) frs) by (auto; pose proof (Zlength_nonneg js); lia).
      try rewrite add_repr.
      entailer!.
      * apply vh_frames_push; auto; lia.
      * replace (Zlength (js ++ [t - ar - 1])) with (Zlength js + 1)
          by (rewrite Zlength_app; auto).
        apply derives_refl.
Qed.

(* ---------- initVM ---------- *)

Lemma vh_vm_init : forall gv (frs : list (reptype tFrame)) (stk : list (reptype tValue)),
  Zlength frs = 64 -> Zlength stk = 16384 -> Forall (value_in []) stk ->
  field_compatible tVM (DOT _stack) (gv _vm) ->
  field_at Ews tVM (DOT _frames) frs (gv _vm) *
  field_at Ews tVM (DOT _frameCount) (vint 0) (gv _vm) *
  spacer Ews 1540 1544 (gv _vm) * stack_at gv stk *
  field_at Ews tVM (DOT _stackTop) (field_address tVM (DOT _stack) (gv _vm)) (gv _vm) *
  data_at Ews tTable (table_val 0 0 nullval) (field_address tVM (DOT _globals) (gv _vm)) *
  data_at Ews tTable (table_val 0 0 nullval) (field_address tVM (DOT _strings) (gv _vm)) *
  field_at Ews tVM (DOT _initString) nullval (gv _vm) *
  field_at Ews tVM (DOT _openUpvalues) nullval (gv _vm) *
  field_at Ews tVM (DOT _objects) nullval (gv _vm) * lits gv * stdio gv * mem_mgr gv
  |-- vmw0 gv [] [] [] 0 stk.
Proof.
  intros gv frs stk Hf Hs Hv FC.
  assert (E0 : stack_slot gv 0 = field_address tVM (DOT _stack) (gv _vm)).
  { unfold stack_slot. rewrite Z.mul_0_r. apply isptr_offset_val_zero. apply field_address_isptr; auto. }
  unfold vmw0, vm_state0.
  repeat rewrite exp_sepcon1; Exists frs.
  repeat rewrite exp_sepcon1; Exists (table_val 0 0 nullval).
  repeat rewrite exp_sepcon1; Exists (table_val 0 0 nullval).
  repeat rewrite exp_sepcon1; Exists nullval.
  repeat rewrite exp_sepcon1; Exists (@nil (val * Z)).
  rewrite !sepcon_andp_prop'. apply andp_right.
  { apply prop_right. rewrite !Zlength_nil.
    repeat split; auto; try lia; try (intros; lia); try (left; reflexivity); try constructor. }
  rewrite (vh_vm_unfold gv).
  rewrite (field_at_data_at Ews tVM (DOT _globals)), (field_at_data_at Ews tVM (DOT _strings)).
  simpl nested_field_type. rewrite E0.
  unfold table_at at 1. repeat (rewrite exp_sepcon1 || rewrite exp_sepcon2).
  Exists 0 0 (@nil (reptype tEntry)) nullval.
  unfold table_at. repeat (rewrite exp_sepcon1 || rewrite exp_sepcon2).
  Exists 0 0 (@nil (reptype tEntry)) nullval.
  unfold table_heap. simpl open_chain. simpl objlist_l. simpl head_ptr.
  rewrite !if_true by auto.
  entailer!.
  all: try (unfold table_in; repeat split; try lia; try constructor; try (unfold MAXCAP; lia); try (simpl; lia); try rep_lia).
Qed.

Lemma vh_vm_fold : forall gv U L js t stk (frs : list (reptype tFrame)) (gl st : reptype tTable) ini os,
  (Zlength frs = 64 /\ Zlength js <= 64 /\
   (forall a, 0 <= a < Zlength js -> frame_in gv U (Znth a frs) (Znth a js)) /\
   (forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) /\
   Forall (fun j => 0 <= j <= t) js /\
   Zlength stk = 16384 /\ Forall (value_in U) stk /\ 0 <= t <= 16384 /\
   In (ini, 6) U /\ U_ok U /\ lent_ok U L /\
   Forall (fun q => ~ In q (map fst os)) L) ->
  field_at Ews tVM (DOT _frames) frs (gv _vm) *
  field_at Ews tVM (DOT _frameCount) (vint (Zlength js)) (gv _vm) *
  spacer Ews 1540 1544 (gv _vm) * stack_at gv stk *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
  field_at Ews tVM (DOT _globals) gl (gv _vm) * field_at Ews tVM (DOT _strings) st (gv _vm) *
  field_at Ews tVM (DOT _initString) ini (gv _vm) *
  field_at Ews tVM (DOT _openUpvalues) (head_ptr os) (gv _vm) *
  field_at Ews tVM (DOT _objects) (head_ptr U) (gv _vm) *
  table_at U gl * table_at U st * open_chain gv U os (head_ptr os) *
  objlist_l gv U (L ++ map fst os) U
  |-- vm_state gv U L js t stk.
Proof.
  intros. unfold vm_state. Exists frs gl st ini os.
  rewrite (vh_vm_unfold gv).
  rewrite !sepcon_andp_prop'.
  apply andp_right; [apply prop_right; exact H | cancel].
Qed.

Lemma vh_frs_len : forall gv (frs : list (reptype tFrame)),
  field_at Ews tVM (DOT _frames) frs (gv _vm) |-- !! (Zlength frs = 64).
Proof.
  intros. rewrite field_at_data_at.
  eapply derives_trans; [apply data_at_local_facts |].
  apply prop_derives. intros [_ VF].
  simpl nested_field_type in VF.
  rewrite value_fits_eq in VF. simpl in VF. destruct VF as [VF _].
  rewrite <- VF. reflexivity.
Qed.

Lemma body_initVM : semax_body Vprog Gprog f_initVM initVM_spec.
Proof.
  start_function.
  assert_PROP (field_compatible tVM (DOT _stack) (gv _vm)) as FCs.
  { entailer!. }
  change (reptype tVM) with (list (reptype tFrame) * (val * (list (reptype tValue) *
    (val * (reptype tTable * (reptype tTable * (val * (val * val))))))))%type in v.
  destruct v as [frs [fc [stk [sp [gl [st [ini [ou ob]]]]]]]].
  simpl in H, H0.
  fold (vm_tup frs fc stk sp gl st ini ou ob).
  rewrite (vh_vm_unfold' gv). repeat flatten_sepcon_in_SEP.
  assert_PROP (Zlength frs = 64) as Hfrs.
  { go_lower. sep_apply (vh_frs_len gv frs). entailer!. }
  forward_call gv.
  forward.
  rewrite (field_at_data_at Ews tVM (DOT _globals)).
  rewrite (field_at_data_at Ews tVM (DOT _strings)).
  simpl nested_field_type.
  forward_call (field_address tVM (DOT _globals) (gv _vm)).
  forward_call (field_address tVM (DOT _strings) (gv _vm)).
  forward.
  try replace (Vlong (Int64.repr (Int.signed (Int.repr 0)))) with nullval by reflexivity.
  sep_apply (vh_vm_init gv frs stk Hfrs H H0 FCs).
  sep_apply (vmw_ni_true gv [] [] [] 0 stk).
  forward_call (gv, @nil (val * Z), @nil val, @nil Z, 0, stk, gv ___stringlit_36, Ers, bytes_of [105;110;105;116], true, @nil (val * reptype tObj), true).
  { try unfold Frame.
    match goal with |- context [fold_right_sepcon ?F] => unify F (@nil mpred) end.
    simpl. cancel. }
  { repeat split.
    all: first
      [ solve [auto with share]
      | apply incl_nil_l
      | (left; reflexivity)
      | (unfold bytes_of; rewrite Zlength_map; cbn; rep_lia)
      | (intro X; apply (in_map Byte.unsigned) in X; compute in X; intuition discriminate)
      | (intros _; exists ___stringlit_36; split; [unfold lit_table; repeat first [apply in_eq | apply in_cons] | reflexivity])
      | (intros _; rep_lia) ]. }
  Intros vret. destruct vret as [[U1 q] stk1]. simpl fst; simpl snd. Intros.
  sep_apply (vmw_ni_true' gv U1 [] [] 0 stk1).
  unfold vmw0, vm_state0. Intros frs1 gl1 st1 ini1 os1. repeat flatten_sepcon_in_SEP.
  vm_unf. repeat flatten_sepcon_in_SEP.
  forward.
  sep_apply (vh_vm_fold gv U1 (@nil val) (@nil Z) 0 stk1 frs1 gl1 st1 q os1
               (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10
                 (conj H2 (conj H12 (conj H13 H14)))))))))))).
  forward_call (gv, U1, 0, stk1).
  { unfold vmw. cancel. }
  Intros vret. destruct vret as [U2 stk2]. simpl fst; simpl snd. Intros.
  Exists U2 stk2. entailer!.
Qed.

(* ---------- closeUpvalues ---------- *)

Lemma vh_slot_wvp : forall gv stk j, 0 <= j <= 16384 ->
  stack_at gv stk |-- weak_valid_pointer (stack_slot gv j).
Proof.
  intros. unfold stack_at, stack_slot.
  eapply derives_trans; [apply data_at_memory_block |].
  replace (sizeof (tarray tValue 16384)) with (24 * 16384)%Z by reflexivity.
  replace (sizeof tValue) with 24 by reflexivity.
  apply memory_block_weak_valid_pointer; [lia | lia | apply readable_nonidentity; auto].
Qed.

Lemma vh_tc_order : forall gv stk i k, 0 <= i <= 16384 -> 0 <= k <= 16384 ->
  isptr (field_address tVM (DOT _stack) (gv _vm)) ->
  stack_at gv stk * TT |-- denote_tc_test_order (stack_slot gv i) (stack_slot gv k).
Proof.
  intros. rewrite isptr_denote_tc_test_order by (unfold stack_slot; apply isptr_offset_val'; auto).
  unfold test_order_ptrs.
  replace (sameblock (stack_slot gv i) (stack_slot gv k)) with true.
  2:{ unfold stack_slot. destruct (field_address tVM (DOT _stack) (gv _vm)); try contradiction.
      unfold sameblock; simpl. destruct (peq b b); [reflexivity | congruence]. }
  apply andp_right; apply sepcon_weak_valid_pointer1; apply vh_slot_wvp; auto.
Qed.

Lemma vh_oc_cons : forall gv U u i os' c, In (u, 7) U -> value_in U c -> 0 <= i < 16384 ->
  Forall (fun e => snd e < i) os' ->
  malloc_token Ews (tarray tUpvalue 1) u * data_at Ews tObj (vint 7, next_of u U) u *
  field_at Ews tUpvalue (DOT _location) (stack_slot gv i) u *
  field_at Ews tUpvalue (DOT _closed) c u *
  field_at Ews tUpvalue (DOT _next) (head_ptr os') u *
  open_chain gv U os' (head_ptr os')
  |-- open_chain gv U ((u, i) :: os') (head_ptr ((u, i) :: os')).
Proof. intros. simpl open_chain. Exists c. entailer!. Qed.

Lemma vh_node7_fold : forall gv U u nx c loc onx, value_in U c -> is_pointer_or_null onx ->
  loc = field_address tUpvalue (DOT _closed) u ->
  malloc_token Ews (tarray tUpvalue 1) u * data_at Ews tObj (vint 7, nx) u *
  field_at Ews tUpvalue (DOT _location) loc u *
  data_at Ews tValue c (field_address tUpvalue (DOT _closed) u) *
  field_at Ews tUpvalue (DOT _next) onx u |-- node gv U u 7 nx.
Proof.
  intros. unfold node. cbn [obj_type obj_body].
  Exists loc c onx.
  rewrite (field_at_data_at Ews tUpvalue (DOT _closed)). simpl nested_field_type.
  entailer!.
Qed.

Lemma vh_oc_pn : forall gv U os p, open_chain gv U os p |-- !! is_pointer_or_null p.
Proof.
  intros. destruct os as [|[u i] os]; simpl; [entailer! | Intros c; entailer!].
Qed.

Lemma vh_cmp_bool : forall gv i k, isptr (field_address tVM (DOT _stack) (gv _vm)) ->
  exists b, force_val (sem_cast tint tbool (eval_binop Oge (tptr tValue) (tptr tValue)
              (stack_slot gv i) (stack_slot gv k))) = Val.of_bool b.
Proof.
  intros. unfold stack_slot.
  destruct (field_address tVM (DOT _stack) (gv _vm)); try contradiction.
  simpl. unfold sem_cmp_pp. simpl.
  try (match goal with |- context [eq_block ?x ?x] => destruct (eq_block x x) as [_|C]; [|congruence] end).
  simpl.
  match goal with |- context [Ptrofs.ltu ?a ?b] => destruct (Ptrofs.ltu a b) end;
  simpl; first [exists true; reflexivity | exists false; reflexivity].
Qed.

Ltac slot_tc gv := go_lower; apply prop_right; unfold stack_slot;
  destruct (field_address tVM (DOT _stack) (gv _vm)); try contradiction; simpl; auto.

(* The comparison's outcome is not used: closing an upvalue and stopping
   both keep the invariant. *)
Lemma body_closeUpvalues : semax_body Vprog Gprog f_closeUpvalues closeUpvalues_spec.
Proof.
  start_function.
  assert_PROP (field_compatible tVM (DOT _stack) (gv _vm)) as FCs.
  { go_lower. unfold vmw, vm_state. Intros frs gl st ini os. entailer!. }
  assert (Hsp : isptr (field_address tVM (DOT _stack) (gv _vm))) by (apply field_address_isptr; auto).
  forward_loop (PROP () LOCAL (temp _last (stack_slot gv k); gvars gv) SEP (vmw gv U L js t stk))
    break: (PROP () LOCAL (gvars gv) SEP (vmw gv U L js t stk)).
  { entailer!. }
  - unfold vmw, vm_state. Intros frs gl st ini os. repeat flatten_sepcon_in_SEP.
    vm_unf. repeat flatten_sepcon_in_SEP.
    assert_PROP (NoDup (map fst os)) as Hnd.
    { sep_apply (vh_open_nodup gv U os (head_ptr os)). entailer!. }
    destruct os as [|[u i] os'].
    + forward. all: try solve [entailer!].
      apply semax_if_seq. forward_if.
      { first [bad | (exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end)]. }
      forward.
      forward_if; [bad |].
      sep_apply (vh_vm_fold gv U L js t stk frs gl st ini []
        (conj H0 (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
          (conj H8 (conj H9 (conj H10 H11)))))))))))).
      forward. unfold vmw. entailer!.
    + simpl open_chain. Intros c. repeat flatten_sepcon_in_SEP.
      forward. all: try solve [entailer!].
      apply semax_if_seq. forward_if.
      * forward. forward.
        { go_lower. apply prop_right. unfold stack_slot.
          destruct (field_address tVM (DOT _stack) (gv _vm)); try contradiction. simpl. auto. }
        forward.
        { entailer!. apply derives_trans with (stack_at gv stk * TT); [cancel | apply vh_tc_order; [lia | lia | first [assumption | apply field_address_isptr; assumption | apply field_address_isptr; auto with field_compatible]]]. }
        destruct (vh_cmp_bool gv i k Hsp) as [bb Ebb]. rewrite Ebb.
        assert (Hnot : ~ In u (L ++ map fst os')).
        { rewrite in_app_iff. intros [HL|HO].
          - rewrite Forall_forall in H11. apply (H11 u HL). simpl. left; reflexivity.
          - simpl in Hnd. inversion Hnd; subst; contradiction. }
        assert (H11' : Forall (fun q => ~ In q (map fst os')) L).
        { eapply Forall_impl; [|exact H11]. intros q Hq Hq'. apply Hq. simpl. right. exact Hq'. }
        forward_if.
        -- forward. all: first [ match goal with |- semax _ _ _ _ => idtac end | slot_tc gv ].
           forward. all: first [ match goal with |- semax _ _ _ _ => idtac end | slot_tc gv ].
           assert_PROP (field_compatible tUpvalue (DOT _closed) u /\ is_pointer_or_null (head_ptr os')) as FP.
           { sep_apply (field_at_local_facts Ews tUpvalue (DOT _closed) c u).
             sep_apply (vh_oc_pn gv U os' (head_ptr os')).
             entailer!. }
           destruct FP as [FCu Pnx].
           assert (Oc : offset_val 24 u = field_address tUpvalue (DOT _closed) u)
             by (rewrite field_address_offset by auto; reflexivity).
           assert (Hv : value_in U (Znth i stk)) by (apply Forall_Znth; auto; lia).
           sep_apply (vh_stack_focus gv stk i ltac:(lia) H5).
           rewrite (field_at_data_at Ews tUpvalue (DOT _closed)). simpl nested_field_type.
           sep_apply (data_at_data_at_ Ews tValue c (field_address tUpvalue (DOT _closed) u)).
           forward_call (Ews, field_address tUpvalue (DOT _closed) u, stack_slot gv i, Znth i stk, false).
           { cancel. }
           { eapply vh_value_in_ok; exact Hv. }
           sep_apply (vh_stack_unfocus gv stk i (Znth i stk)).
           rewrite upd_Znth_triv by (auto; lia).
           forward.
           forward.
           forward.
           match goal with |- context [field_at Ews tUpvalue (DOT _location) ?l u] =>
             replace l with (field_address tUpvalue (DOT _closed) u)
               by (simpl; first [reflexivity | rewrite <- Oc; reflexivity | rewrite Oc; reflexivity]) end.
           sep_apply (vh_node7_fold gv U u (next_of u U) (Znth i stk) (field_address tUpvalue (DOT _closed) u)
                        (head_ptr os') Hv Pnx eq_refl).
           rewrite (vh_objlist_perm gv U (L ++ map fst ((u, i) :: os')) (u :: L ++ map fst os') U)
             by (intro q; simpl; rewrite !in_app_iff; simpl; tauto).
           sep_apply (derives_refl' _ _ (eq_sym (objlist_l_lend gv U (L ++ map fst os') U u 7
                        ltac:(assumption) Hnot ltac:(apply H9)))).
           sep_apply (vh_vm_fold gv U L js t stk frs gl st ini os'
             (conj H0 (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
               (conj H8 (conj H9 (conj H10 H11')))))))))))).
           unfold vmw. entailer!.
        -- sep_apply (vh_oc_cons gv U u i os' c ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)).
           sep_apply (vh_vm_fold gv U L js t stk frs gl st ini ((u, i) :: os')
             (conj H0 (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
               (conj H8 (conj H9 (conj H10 H11)))))))))))).
           forward. unfold vmw. entailer!.
      * assert_PROP (isptr u) as Pu by entailer!.
        exfalso. destruct u; try contradiction.
        match goal with H : ?a = ?b |- _ => simpl in H; discriminate H end.
  - first [ (forward; entailer!) | entailer! ].
Qed.

(* ---------- defineNative ---------- *)

Lemma vh_vmw_U : forall gv U L js t stk, vmw gv U L js t stk |-- !! (U_ok U /\ Zlength stk = 16384).
Proof. intros. unfold vmw, vm_state. Intros frs gl st ini os. apply prop_right. tauto. Qed.

Lemma vh_U_ptr : forall U q k, U_ok U -> In (q, k) U -> isptr q.
Proof. intros U q k [_ HU] H. rewrite Forall_forall in HU. destruct (HU _ H) as [Hp _]. exact Hp. Qed.

Lemma vh_glob : forall gv v, field_at Ews tVM (DOT _globals) v (gv _vm) =
  data_at Ews tTable v (field_address tVM (DOT _globals) (gv _vm)).
Proof. intros. rewrite field_at_data_at. reflexivity. Qed.

Lemma body_defineNative : semax_body Vprog Gprog f_defineNative defineNative_spec.
Proof.
  start_function. subst t.
  unfold vmw. Intros. repeat flatten_sepcon_in_SEP.
  rewrite data_at__Tsh_split. flatten_sepcon_in_SEP.
  lits_get gv (gv ___stringlit_88) (bytes_of [99;108;111;99;107]).
  flatten_sepcon_in_SEP.
  forward_call (Ers, bytes_of [99;108;111;99;107], gv ___stringlit_88).
  lits_put gv (gv ___stringlit_88) (bytes_of [99;108;111;99;107]).
  gather_SEP (vm_state _ _ _ _ _ _) (lits _) (stdio _) (mem_mgr _).
  replace_SEP 0 (vmw gv U [] [] 0 stk) by (unfold vmw; entailer!).
  sep_apply (vmw_ni_false gv U [] [] 0 stk).
  forward_call (gv, U, @nil val, @nil Z, 0, stk, gv ___stringlit_88, Ers, bytes_of [99;108;111;99;107], true, @nil (val * reptype tObj), false).
  { try unfold Frame.
    match goal with |- context [fold_right_sepcon ?F] =>
      unify F [data_at_ Ews tValue v_value; data_at_ (Share.comp Ews) tValue v_value] end.
    simpl. cancel. }
  { repeat split.
    all: first
      [ solve [auto with share]
      | apply incl_nil_l
      | (left; reflexivity)
      | (unfold bytes_of; rewrite Zlength_map; cbn; rep_lia)
      | (intro X; apply (in_map Byte.unsigned) in X; compute in X; intuition discriminate)
      | (intros _; exists ___stringlit_88; split; [unfold lit_table; repeat first [apply in_eq | apply in_cons] | reflexivity])
      | (intros _; rep_lia) ]. }
  Intros vret. destruct vret as [[U1 q1] stk1]. simpl fst; simpl snd. Intros.
  sep_apply (vmw_ni_false' gv U1 [] [] 0 stk1).
  sep_apply (vh_vmw_U gv U1 [] [] 0 stk1). Intros.
  assert (Hq1 : isptr q1) by (eapply vh_U_ptr; eauto).
  forward_call (v_value, 3, false, Float.of_int (Int.repr 0), q1).
  sep_apply (push_res_cell gv U1 Ews v_value (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q1)))).
  ni_pre.
  forward_call (gv, U1, @nil val, @nil Z, 0, stk1, v_value, Ews,
                (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q1))), @None Z,
                @None (val * Z), @nil val, false).
  { repeat split; try (let Hn := fresh in intro Hn; discriminate Hn); try apply push_src_cell; try apply push_frame_same;
    auto with share; try (left; reflexivity);
    try (exists 3; split; [reflexivity | lia]); try (intros _; eexists; eassumption);
    simpl; auto. }
  Intros. ni_post.
  sep_apply (push_res_cell' gv U1 Ews v_value (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q1)))).
  simpl in H, H0.
  set (v1 := (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q1)))).
  cbn [val_arg]. replace (0 + 1) with 1 by lia.
  forward_call (gv, U1, @nil val, @nil Z, 1, upd_Znth 0 stk1 v1).
  Intros q2. unfold new_post. Intros.
  forward_call (v_value, 3, false, Float.of_int (Int.repr 0), q2).
  set (v2 := (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q2)))).
  sep_apply (push_res_cell gv ((q2, 5) :: U1) Ews v_value v2).
  ni_pre.
  forward_call (gv, (q2, 5) :: U1, @nil val, @nil Z, 1, upd_Znth 0 stk1 v1, v_value, Ews, v2, @None Z,
                @None (val * Z), @nil val, false).
  { repeat split; try (let Hn := fresh in intro Hn; discriminate Hn); try apply push_src_cell; try apply push_frame_same;
    auto with share; try (left; reflexivity);
    try (exists 3; split; [reflexivity | lia]); try (intros _; exists 5; left; reflexivity);
    simpl; auto. }
  Intros. ni_post.
  sep_apply (push_res_cell' gv ((q2, 5) :: U1) Ews v_value v2).
  replace (1 + 1) with 2 by lia.
  set (U2 := (q2, 5) :: U1).
  set (stk3 := upd_Znth 1 (upd_Znth 0 stk1 v1) v2).
  assert (E0 : Znth 0 stk3 = v1).
  { unfold stk3. rewrite upd_Znth_diff by (rewrite ?Zlength_upd_Znth; lia).
    rewrite upd_Znth_same by lia. reflexivity. }
  unfold vmw, vm_state. Intros frs gl st ini os. repeat flatten_sepcon_in_SEP.
  assert_PROP (Forall (fun e => In (fst e, 7) U2) os) as Hos.
  { sep_apply (vh_open_kinds gv U2 os (head_ptr os)). entailer!. }
  assert_PROP (NoDup (map fst os)) as Hnd.
  { sep_apply (vh_open_nodup gv U2 os (head_ptr os)). entailer!. }
  assert_PROP (field_compatible tVM (DOT _stack) (gv _vm)) as FCs.
  { entailer!. }
  vm_unf. repeat flatten_sepcon_in_SEP.
  assert (Hl : Zlength stk3 = 16384) by auto.
  sep_apply (vh_stack_focus gv stk3 0 ltac:(lia) Hl).
  repeat flatten_sepcon_in_SEP.
  rewrite E0.
  assert_PROP (field_compatible tValue (DOT _obj) (stack_slot gv 0)) as FC0 by entailer!.
  assert (Eaddr : offset_val 16 (force_val (sem_add_ptr_int tValue Signed (offset_val 1544 (gv _vm)) (vint 0)))
                  = field_address tValue (DOT _obj) (stack_slot gv 0)).
  { unfold stack_slot in FC0 |- *. unfold field_address. rewrite !if_true by auto.
    destruct FCs as [Hp _]. destruct (gv _vm); try contradiction.
    simpl. f_equal. }
  forward.
  match goal with |- context [temp _t'4 ?x] => replace x with q1 by reflexivity end.
  sep_apply (vh_stack_unfocus gv stk3 0 v1).
  rewrite upd_Znth_triv by (auto; lia).
  sep_apply (vh_table_open U2 gl). Intros cnt cap es e. subst gl.
  rewrite vh_glob.
  sep_apply (vh_stack_focus gv stk3 1 ltac:(lia) Hl).
  repeat flatten_sepcon_in_SEP.
  assert (Hv : value_in U2 (Znth 1 stk3)) by (apply Forall_Znth; auto; lia).
  assert (E1 : force_val (sem_add_ptr_int tValue Signed (offset_val 1544 (gv _vm)) (vint 1)) = stack_slot gv 1).
  { unfold stack_slot, field_address. rewrite !if_true by auto.
    destruct FCs as [Hp _]. destruct (gv _vm); try contradiction.
    simpl. f_equal. }
  forward_call (gv, field_address tVM (DOT _globals) (gv _vm), cnt, cap, es, e, q1, U2,
                [] ++ map fst os, Ews, stack_slot gv 1, Znth 1 stk3).
  { split; [simpl; right; auto |].
    unfold lent_ok. simpl app. split; [exact Hnd |].
    rewrite Forall_forall. intros q Hq. apply in_map_iff in Hq.
    destruct Hq as [[u i] [<- Hi]]. rewrite Forall_forall in Hos. exists 7; split; [lia | apply (Hos _ Hi)]. }
  Intros vret. destruct vret as [[[[b cnt'] cap'] es'] e']. simpl fst in *; simpl snd in *. Intros.
  sep_apply (vh_stack_unfocus gv stk3 1 (Znth 1 stk3)).
  rewrite upd_Znth_triv by (auto; lia).
  match goal with Ht : table_in U2 cnt' cap' es' |- _ => sep_apply (vh_table_close U2 cnt' cap' es' e' Ht) end.
  rewrite <- vh_glob.
  assert (Hst : forall j, isptr (stack_slot gv j)).
  { intro j. unfold stack_slot. apply isptr_offset_val'. apply field_address_isptr; auto. }
  forward_call (gv, stack_slot gv 2).
  rewrite vh_slot_pred.
  forward_call (gv, stack_slot gv (2 - 1)).
  rewrite vh_slot_pred. replace (2 - 1 - 1) with 0 by lia.
  sep_apply (data_at_data_at_ Ews tValue v2 v_value).
  sep_apply (data_at__Tsh_join tValue v_value).
  sep_apply (vh_vm_fold gv U2 [] [] 0 stk3 frs (table_val cnt' cap' e') st ini os
    (conj H6 (conj H7 (conj H8 (conj H9 (conj (Forall_nil _) (conj H11 (conj H12
      (conj (ltac:(lia) : 0 <= 0 <= 16384) (conj H14 (conj H15 (conj H16 H17)))))))))))).
  Exists U2 stk3.
  unfold vmw.
  entailer!.
  apply (grows_trans _ _ _ H (grows_cons _ _ _)).
Qed.

(* ---------- next proofs ---------- *)
