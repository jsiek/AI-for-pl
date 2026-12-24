(* captureUpvalue: the search of the open upvalues (a segment of the
   open chain) and the insertion of a new one. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.grpA Clox.grp_vmhelp.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* ---------- the exact outcome of comparing two stack slots ---------- *)

Lemma cap_slot_unsigned : forall o j, 0 <= j < 16384 ->
  Ptrofs.unsigned o + sizeof tVM < Ptrofs.modulus ->
  Ptrofs.unsigned (Ptrofs.add (Ptrofs.add o (Ptrofs.repr 1544)) (Ptrofs.repr (24 * j))) =
  Ptrofs.unsigned o + 1544 + 24 * j.
Proof.
  intros o j Hj Hs.
  change (sizeof tVM) with 394824 in Hs.
  pose proof (Ptrofs.unsigned_range o).
  assert (Hm : Ptrofs.max_unsigned = Ptrofs.modulus - 1) by reflexivity.
  rewrite !Ptrofs.add_unsigned.
  rewrite (Ptrofs.unsigned_repr 1544) by rep_lia.
  rewrite (Ptrofs.unsigned_repr (Ptrofs.unsigned o + 1544)) by lia.
  rewrite (Ptrofs.unsigned_repr (24 * j)) by rep_lia.
  rewrite Ptrofs.unsigned_repr by lia.
  lia.
Qed.

Lemma cap_slot_gt : forall gv i k, field_compatible tVM (DOT _stack) (gv _vm) ->
  0 <= i < 16384 -> 0 <= k < 16384 ->
  force_val (sem_cast tint tbool (eval_binop Ogt (tptr tValue) (tptr tValue)
    (stack_slot gv i) (stack_slot gv k))) = Val.of_bool (Z.gtb i k).
Proof.
  intros gv i k H Hi Hk. unfold stack_slot. rewrite field_address_offset by auto.
  pose proof H as H'. destruct H' as [Hp [_ [Hs _]]].
  destruct (gv _vm) eqn:E; try contradiction.
  simpl in Hs.
  simpl. unfold sem_cmp_pp. simpl.
  destruct (eq_block b b) as [_|C]; [|congruence].
  unfold Ptrofs.ltu.
  rewrite !cap_slot_unsigned by auto.
  destruct (zlt _ _); destruct (Z.gtb_spec i k); try lia; reflexivity.
Qed.

Lemma cap_slot_eq : forall gv i k, field_compatible tVM (DOT _stack) (gv _vm) ->
  0 <= i < 16384 -> 0 <= k < 16384 ->
  force_val (sem_cast tint tbool (eval_binop Oeq (tptr tValue) (tptr tValue)
    (stack_slot gv i) (stack_slot gv k))) = Val.of_bool (Z.eqb i k).
Proof.
  intros gv i k H Hi Hk. unfold stack_slot. rewrite field_address_offset by auto.
  pose proof H as H'. destruct H' as [Hp [_ [Hs _]]].
  destruct (gv _vm) eqn:E; try contradiction.
  simpl in Hs.
  simpl. unfold sem_cmp_pp. simpl.
  destruct (eq_block b b) as [_|C]; [|congruence].
  unfold Ptrofs.eq.
  rewrite !cap_slot_unsigned by auto.
  destruct (zeq _ _); destruct (Z.eqb_spec i k); try lia; reflexivity.
Qed.

(* ---------- the open chain, decreasing ---------- *)

Fixpoint cap_dec (os : list (val * Z)) : Prop :=
  match os with
  | nil => True
  | (_, i) :: os' => Forall (fun e => snd e < i) os' /\ cap_dec os'
  end.

Lemma cap_dec_r : forall seg rest, cap_dec (seg ++ rest) -> cap_dec rest.
Proof. induction seg as [|[u i] seg IH]; simpl; intros rest H; [exact H | apply IH; apply H]. Qed.

Lemma cap_dec_insert : forall seg rest q k, cap_dec (seg ++ rest) ->
  Forall (fun e => k < snd e) seg -> Forall (fun e => snd e < k) rest ->
  cap_dec (seg ++ (q, k) :: rest).
Proof.
  induction seg as [|[u i] seg IH]; simpl; intros rest q k H Hs Hr.
  - split; auto.
  - destruct H as [H1 H2]. inversion Hs as [|? ? Hki Hs']; subst. simpl in Hki.
    split; [|apply IH; auto].
    rewrite Forall_app in H1 |- *. destruct H1 as [H1a H1b].
    split; [exact H1a | constructor; [simpl; lia | exact H1b]].
Qed.

Lemma cap_rest_lt : forall u i rest' k, cap_dec ((u, i) :: rest') -> i < k ->
  Forall (fun e => snd e < k) ((u, i) :: rest').
Proof.
  intros u i rest' k [H1 _] Hik. constructor; [simpl; lia|].
  apply Forall_impl with (P := fun e => snd e < i); [intros; lia | exact H1].
Qed.

Lemma cap_oc_dec : forall gv U os p, open_chain gv U os p |-- !! cap_dec os.
Proof.
  induction os as [|[u i] os IH]; intros p; simpl.
  - entailer!.
  - Intros c. sep_apply (IH (head_ptr os)). entailer!.
Qed.

Lemma cap_oc_head : forall gv U os p, open_chain gv U os p |-- !! (p = head_ptr os).
Proof.
  destruct os as [|[u i] os]; intros p; simpl; [entailer! | Intros c; entailer!].
Qed.

(* a segment of the open chain from p, its last next pointing at z *)
Definition cap_hp (seg : list (val * Z)) (z : val) : val :=
  match seg with nil => z | (u, _) :: _ => u end.

Fixpoint oseg (gv : globals) (U : universe) (seg : list (val * Z)) (p z : val) : mpred :=
  match seg with
  | nil => !! (p = z) && emp
  | (u, i) :: seg' =>
      EX c : reptype tValue,
      !! (p = u /\ In (u, 7) U /\ value_in U c /\ 0 <= i < 16384) &&
      (malloc_token Ews (tarray tUpvalue 1) u * data_at Ews tObj (vint 7, next_of u U) u *
       field_at Ews tUpvalue (DOT _location) (stack_slot gv i) u *
       field_at Ews tUpvalue (DOT _closed) c u *
       field_at Ews tUpvalue (DOT _next) (cap_hp seg' z) u *
       oseg gv U seg' (cap_hp seg' z) z)
  end.

Lemma cap_hp_app : forall seg rest, cap_hp seg (head_ptr rest) = head_ptr (seg ++ rest).
Proof. intros [|[u i] s] rest; reflexivity. Qed.

Lemma cap_hp_snoc : forall seg0 w j z, cap_hp (seg0 ++ [(w, j)]) z = cap_hp seg0 w.
Proof. intros [|[u i] s] w j z; reflexivity. Qed.

Lemma cap_oc_split : forall gv U seg rest p,
  open_chain gv U (seg ++ rest) p |--
  oseg gv U seg p (head_ptr rest) * open_chain gv U rest (head_ptr rest).
Proof.
  intros gv U seg rest. induction seg as [|[u i] seg IH]; intros p.
  - simpl app. apply (prop_from _ _ (p = head_ptr rest)).
    { apply cap_oc_head. }
    intros E. subst p. simpl oseg. entailer!.
  - change (((u, i) :: seg) ++ rest) with ((u, i) :: (seg ++ rest)).
    simpl open_chain. simpl oseg. Intros c. Exists c.
    rewrite cap_hp_app.
    sep_apply (IH (head_ptr (seg ++ rest))).
    entailer!.
Qed.

Lemma cap_oc_join : forall gv U seg rest p, cap_dec (seg ++ rest) ->
  oseg gv U seg p (head_ptr rest) * open_chain gv U rest (head_ptr rest) |--
  open_chain gv U (seg ++ rest) p.
Proof.
  intros gv U seg rest. induction seg as [|[u i] seg IH]; intros p Hd.
  - simpl app. simpl oseg. Intros. subst p. entailer!.
  - change (((u, i) :: seg) ++ rest) with ((u, i) :: (seg ++ rest)) in *.
    destruct Hd as [Hd1 Hd2].
    simpl open_chain. simpl oseg. Intros c. Exists c.
    rewrite cap_hp_app.
    sep_apply (IH (head_ptr (seg ++ rest)) Hd2).
    entailer!.
Qed.

Lemma cap_oseg_snoc_split : forall gv U seg0 w j p z,
  oseg gv U (seg0 ++ [(w, j)]) p z |--
  EX c : reptype tValue,
  !! (In (w, 7) U /\ value_in U c /\ 0 <= j < 16384) &&
  (oseg gv U seg0 p w *
   malloc_token Ews (tarray tUpvalue 1) w * data_at Ews tObj (vint 7, next_of w U) w *
   field_at Ews tUpvalue (DOT _location) (stack_slot gv j) w *
   field_at Ews tUpvalue (DOT _closed) c w *
   field_at Ews tUpvalue (DOT _next) z w).
Proof.
  intros gv U seg0 w j. induction seg0 as [|[u i] seg0 IH]; intros p z.
  - simpl app. simpl oseg. Intros c. Exists c. simpl cap_hp. entailer!.
  - change (((u, i) :: seg0) ++ [(w, j)]) with ((u, i) :: (seg0 ++ [(w, j)])).
    simpl oseg. Intros c. rewrite cap_hp_snoc.
    sep_apply (IH (cap_hp seg0 w) z). Intros cw. Exists cw c.
    entailer!.
Qed.

Lemma cap_oseg_snoc_join : forall gv U seg0 w j p z c,
  In (w, 7) U -> value_in U c -> 0 <= j < 16384 ->
  oseg gv U seg0 p w *
  malloc_token Ews (tarray tUpvalue 1) w * data_at Ews tObj (vint 7, next_of w U) w *
  field_at Ews tUpvalue (DOT _location) (stack_slot gv j) w *
  field_at Ews tUpvalue (DOT _closed) c w *
  field_at Ews tUpvalue (DOT _next) z w
  |-- oseg gv U (seg0 ++ [(w, j)]) p z.
Proof.
  intros gv U seg0 w j p z c Hw Hc Hj. revert p.
  induction seg0 as [|[u i] seg0 IH]; intros p.
  - simpl app. simpl oseg. Intros. subst p. Exists c. simpl cap_hp. entailer!.
  - change (((u, i) :: seg0) ++ [(w, j)]) with ((u, i) :: (seg0 ++ [(w, j)])).
    simpl oseg. Intros cu. Exists cu. rewrite cap_hp_snoc.
    sep_apply (IH (cap_hp seg0 w)).
    entailer!.
Qed.

Lemma cap_seg_cases : forall (seg : list (val * Z)),
  seg = [] \/ exists seg0 w j, seg = seg0 ++ [(w, j)].
Proof.
  intros seg. destruct (rev seg) as [|[w j] r] eqn:E.
  - left. rewrite <- (rev_involutive seg), E. reflexivity.
  - right. exists (rev r), w, j. rewrite <- (rev_involutive seg), E. reflexivity.
Qed.

(* the last upvalue of a segment, or NULL *)
Definition cap_last (seg : list (val * Z)) : val :=
  match rev seg with nil => nullval | (u, _) :: _ => u end.

Lemma cap_last_snoc : forall seg u i, cap_last (seg ++ [(u, i)]) = u.
Proof. intros. unfold cap_last. rewrite rev_unit. reflexivity. Qed.

Lemma cap_slot_vp : forall gv stk j, 0 <= j < 16384 ->
  stack_at gv stk |-- valid_pointer (stack_slot gv j).
Proof.
  intros. unfold stack_at, stack_slot.
  eapply derives_trans; [apply data_at_memory_block |].
  replace (sizeof (tarray tValue 16384)) with (24 * 16384)%Z by reflexivity.
  replace (sizeof tValue) with 24 by reflexivity.
  apply memory_block_valid_pointer; [lia | apply readable_nonidentity; auto].
Qed.

Lemma cap_tc_eq : forall gv stk i k, 0 <= i < 16384 -> 0 <= k < 16384 ->
  stack_at gv stk * TT |-- denote_tc_test_eq (stack_slot gv i) (stack_slot gv k).
Proof.
  intros. apply denote_tc_test_eq_split; apply sepcon_valid_pointer1; apply cap_slot_vp; auto.
Qed.

(* where the search stopped: the end, or an upvalue at or below slot k *)
Definition cap_stop (k : Z) (rest : list (val * Z)) : Prop :=
  match rest with nil => True | (_, i) :: _ => i <= k end.

(* the search found slot k *)
Definition cap_hit (k : Z) (rest : list (val * Z)) : bool :=
  match rest with nil => false | (_, i) :: _ => Z.eqb i k end.

Lemma cap_rest_below : forall k rest, cap_dec rest -> cap_stop k rest ->
  cap_hit k rest = false -> Forall (fun e => snd e < k) rest.
Proof.
  intros k [|[u i] r] Hd Hs Hh; [constructor|].
  simpl in Hs, Hh. apply Z.eqb_neq in Hh. apply cap_rest_lt; auto. lia.
Qed.

Lemma cap_head_snoc_app : forall (s : list (val * Z)) w j r1 r2,
  head_ptr ((s ++ [(w, j)]) ++ r1) = head_ptr ((s ++ [(w, j)]) ++ r2).
Proof. intros [|[u i] s] w j r1 r2; reflexivity. Qed.

Lemma cap_os_fold : forall gv U L js t stk frs gl st ini os,
  vm_props gv U L js t stk frs ini os ->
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
  |-- vm_state_os gv U L js t stk os.
Proof.
  intros. rewrite vm_state_os_unfold. Exists frs gl st ini.
  unfold vm_data. rewrite (vh_vm_unfold gv).
  rewrite !sepcon_andp_prop'.
  apply andp_right; [apply prop_right; exact H | cancel].
Qed.

(* the VM after the new upvalue q moved from the lent set into os2 *)
Lemma cap_fin : forall gv U L q js t stk frs gl st ini os os2 ou,
  vm_props gv U (q :: L) js t stk frs ini os ->
  ou = head_ptr os2 ->
  incl (map fst os2) (q :: map fst os) ->
  field_at Ews tVM (DOT _frames) frs (gv _vm) *
  field_at Ews tVM (DOT _frameCount) (vint (Zlength js)) (gv _vm) *
  spacer Ews 1540 1544 (gv _vm) * stack_at gv stk *
  field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
  field_at Ews tVM (DOT _globals) gl (gv _vm) * field_at Ews tVM (DOT _strings) st (gv _vm) *
  field_at Ews tVM (DOT _initString) ini (gv _vm) *
  field_at Ews tVM (DOT _openUpvalues) ou (gv _vm) *
  field_at Ews tVM (DOT _objects) (head_ptr U) (gv _vm) *
  table_at U gl * table_at U st * open_chain gv U os2 ou *
  objlist_l gv U (L ++ map fst os2) U
  |-- vm_state gv U L js t stk.
Proof.
  intros gv U L q js t stk frs gl st ini os os2 ou Hp E Hos2. subst ou.
  destruct Hp as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & [Hnd Hfa] & H12).
  apply (vh_vm_fold gv U L js t stk frs gl st ini os2).
  repeat (split; [assumption |]).
  apply NoDup_cons_iff in Hnd. destruct Hnd as [HqL HndL].
  split; [split; [exact HndL | exact (Forall_inv_tail Hfa)] |].
  rewrite Forall_forall in *. intros x Hx X.
  destruct (Hos2 x X) as [E|Y].
  - subst x. contradiction.
  - exact (H12 x (or_intror Hx) Y).
Qed.

Ltac cap_os2 := let x := fresh "x" in intro x; rewrite ?map_app; simpl; rewrite ?in_app_iff; simpl; tauto.

(* the new upvalue q at the head of rest *)
Lemma cap_oc_new : forall gv U q k c rest nx, nx = head_ptr rest ->
  value_in ((q, 7) :: U) c -> 0 <= k < 16384 -> Forall (fun e => snd e < k) rest ->
  malloc_token Ews (tarray tUpvalue 1) q * data_at Ews tObj (vint 7, head_ptr U) q *
  field_at Ews tUpvalue (DOT _location) (stack_slot gv k) q *
  field_at Ews tUpvalue (DOT _closed) c q *
  field_at Ews tUpvalue (DOT _next) nx q *
  open_chain gv ((q, 7) :: U) rest (head_ptr rest)
  |-- open_chain gv ((q, 7) :: U) ((q, k) :: rest) q.
Proof.
  intros. subst nx. simpl open_chain. Exists c.
  try rewrite next_of_cons. destruct (Val.eq q q) as [_|C]; [|congruence].
  entailer!. all: left; reflexivity.
Qed.

Lemma cap_oc_join_q : forall gv U seg q k rest p, cap_dec (seg ++ (q, k) :: rest) ->
  oseg gv U seg p q * open_chain gv U ((q, k) :: rest) q |--
  open_chain gv U (seg ++ (q, k) :: rest) p.
Proof. intros. apply (cap_oc_join gv U seg ((q, k) :: rest) p H). Qed.

Lemma cap_in7 : forall (U : universe) (os : list (val * Z)) (u : val) (i : Z), Forall (fun e => In (fst e, 7) U) os -> In (u, i) os -> In (u, 7) U.
Proof. intros. rewrite Forall_forall in H. apply (H _ H0). Qed.

Ltac cbad := first [ bad | (simpl in *; bad)
  | (exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end) ].

Lemma body_captureUpvalue : semax_body Vprog Gprog f_captureUpvalue captureUpvalue_spec.
Proof.
  start_function.
  unfold vmw. rewrite vm_state_os_eq. Intros os.
  rewrite vm_state_os_unfold. Intros frs gl st ini.
  match goal with H : vm_props _ _ _ _ _ _ _ _ _ |- _ => rename H into Hp end.
  pose proof (vm_props_Uok _ _ _ _ _ _ _ _ _ Hp) as HU.
  assert_PROP (field_compatible tVM (DOT _stack) (gv _vm)) as FCs.
  { unfold vm_data. entailer!. }
  assert (Hsp : isptr (field_address tVM (DOT _stack) (gv _vm))) by (apply field_address_isptr; auto).
  assert_PROP (cap_dec os) as Hdec.
  { sep_apply (cap_oc_dec gv U os (head_ptr os)). entailer!. }
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (open_chain_in gv U os (head_ptr os)). entailer!. }
  unfold vm_data. vm_unf. repeat flatten_sepcon_in_SEP.
  assert_PROP (is_pointer_or_null (head_ptr os)) as Pos.
  { sep_apply (vh_oc_pn gv U os (head_ptr os)). entailer!. }
  forward. forward.
  try replace (Vlong (Int64.repr (Int.signed (Int.repr 0)))) with nullval by reflexivity.
  lazymatch goal with |- semax _ (PROPx _ (LOCALx _ (SEPx ?R))) _ _ =>
  forward_loop (EX seg : list (val * Z), EX rest : list (val * Z),
     PROPx [os = seg ++ rest; Forall (fun e => k < snd e) seg]
     (LOCALx [temp _prevUpvalue (cap_last seg); temp _upvalue (head_ptr rest);
              temp _local (stack_slot gv k); gvars gv] (SEPx R)))
   break: (EX seg : list (val * Z), EX rest : list (val * Z),
     PROPx [os = seg ++ rest; Forall (fun e => k < snd e) seg; cap_stop k rest]
     (LOCALx [temp _prevUpvalue (cap_last seg); temp _upvalue (head_ptr rest);
              temp _local (stack_slot gv k); gvars gv] (SEPx R)))
  end.
  { Exists (@nil (val * Z)) os. change (cap_last []) with nullval. entailer!. }
  { (* the loop body *)
    Intros seg rest. subst os.
    destruct rest as [|[u i] rest'].
    - repeat apply -> seq_assoc. apply semax_if_seq. forward_if; [cbad |].
      forward.
      forward_if; [cbad |].
      forward.
      Exists seg (@nil (val * Z)). entailer!.
    - pose proof (cap_dec_r _ _ Hdec) as [Hd1 _].
      sep_apply (cap_oc_split gv U seg ((u, i) :: rest') (head_ptr (seg ++ (u, i) :: rest'))).
      simpl open_chain. Intros c. repeat flatten_sepcon_in_SEP.
      repeat apply -> seq_assoc. apply semax_if_seq. forward_if.
      + forward. all: first [ match goal with |- semax _ _ _ _ => idtac end | slot_tc gv ].
        forward.
        { entailer!. apply derives_trans with (stack_at gv stk * TT); [cancel |].
          apply vh_tc_order; [lia | lia | first [assumption | apply field_address_isptr; assumption | apply field_address_isptr; auto with field_compatible]]. }
        rewrite (cap_slot_gt gv i k FCs ltac:(lia) ltac:(lia)).
        assert_PROP (is_pointer_or_null (head_ptr rest')) as Pr.
        { sep_apply (vh_oc_pn gv U rest' (head_ptr rest')). entailer!. }
        destruct (Z.gtb_spec i k) as [Hik | Hik].
        * forward_if; [| cbad].
          forward. forward.
          sep_apply (vh_oc_cons gv U u i rest' c ltac:(assumption) ltac:(assumption) ltac:(assumption) Hd1).
          sep_apply (cap_oc_join gv U seg ((u, i) :: rest') (head_ptr (seg ++ (u, i) :: rest')) Hdec).
          Exists (seg ++ [(u, i)]) rest'. rewrite cap_last_snoc. entailer!.
          all: try (split; [rewrite <- app_assoc; reflexivity |]).
          all: try (rewrite Forall_app; split; auto).
        * forward_if; [cbad |].
          sep_apply (vh_oc_cons gv U u i rest' c ltac:(assumption) ltac:(assumption) ltac:(assumption) Hd1).
          sep_apply (cap_oc_join gv U seg ((u, i) :: rest') (head_ptr (seg ++ (u, i) :: rest')) Hdec).
          forward.
          Exists seg ((u, i) :: rest'). entailer!.
      + assert_PROP (isptr u) as Pu by entailer!.
        exfalso. destruct u; try contradiction.
        match goal with H : ?a = ?b |- _ => simpl in H; discriminate H end. }
  (* after the loop *)
  Intros seg rest. subst os.
  match goal with Hs : cap_stop _ _ |- _ => rename Hs into Hstop end.
  destruct rest as [|[u i] rest'].
  - (* the end of the chain: not found *)
    repeat apply -> seq_assoc. apply semax_if_seq. forward_if; [cbad |].
    forward.
    repeat apply -> seq_assoc. apply semax_if_seq. forward_if; [cbad |].
    first [ (lazymatch goal with |- semax _ _ (Ssequence Sskip _) _ => forward end) | idtac ].
    (* create the upvalue *)
    sep_apply (cap_os_fold gv U L js t stk frs gl st ini (seg ++ (@nil (val * Z))) Hp).
    forward_call (gv, U, L, js, t, stk, k, seg ++ (@nil (val * Z)), hs).
    Intros vret. destruct vret as [q cq]. simpl fst; simpl snd.
    Intros.
    forward.
    rewrite vm_state_os_unfold. Intros frs2 gl2 st2 ini2.
    match goal with H : vm_props _ ((q, 7) :: U) _ _ _ _ _ _ _ |- _ => rename H into Hp2 end.
    unfold vm_data. vm_unf. repeat flatten_sepcon_in_SEP.
    destruct (cap_seg_cases seg) as [Eseg | [seg0 [w [j Eseg]]]]; subst seg.
    * (* q heads the chain *)
      change (cap_last []) with nullval. rewrite ?app_nil_l.
      repeat apply -> seq_assoc. apply semax_if_seq. forward_if; [| cbad].
      forward.
      forward.
      Exists ((q, 7) :: U) q. unfold vmw.
      sep_apply (cap_oc_new gv U q k cq (@nil (val * Z)) (head_ptr (@nil (val * Z))) eq_refl ltac:(assumption) ltac:(assumption) (@Forall_nil (val * Z) (fun e => snd e < k))).
      rewrite (vh_objlist_perm gv ((q, 7) :: U) _ (L ++ map fst ((q, k) :: (@nil (val * Z)))) ((q, 7) :: U))
        by (intro x; simpl; rewrite ?in_app_iff; simpl; tauto).
      sep_apply (cap_fin gv ((q, 7) :: U) L q js t stk frs2 gl2 st2 ini2 (@nil (val * Z))
                   ((q, k) :: (@nil (val * Z))) q Hp2 eq_refl ltac:(cap_os2)).
      entailer!.
      all: split; [apply grows_cons | left; reflexivity].
    * (* q after w, the last of the segment *)
      rewrite cap_last_snoc.
      sep_apply (cap_oc_split gv ((q, 7) :: U) (seg0 ++ [(w, j)]) (@nil (val * Z))
                   (head_ptr ((seg0 ++ [(w, j)]) ++ (@nil (val * Z))))).
      sep_apply (cap_oseg_snoc_split gv ((q, 7) :: U) seg0 w j
                   (head_ptr ((seg0 ++ [(w, j)]) ++ (@nil (val * Z)))) (head_ptr (@nil (val * Z)))).
      Intros cw. repeat flatten_sepcon_in_SEP.
      repeat apply -> seq_assoc. apply semax_if_seq. forward_if.
      { assert_PROP (isptr w) as Pw by entailer!.
        exfalso. destruct w; try contradiction.
        match goal with H : ?a = ?b |- _ => simpl in H; discriminate H end. }
      forward.
      forward.
      Exists ((q, 7) :: U) q. unfold vmw.
      sep_apply (cap_oseg_snoc_join gv ((q, 7) :: U) seg0 w j
                   (head_ptr ((seg0 ++ [(w, j)]) ++ (@nil (val * Z)))) q cw
                   ltac:(assumption) ltac:(assumption) ltac:(assumption)).
      sep_apply (cap_oc_new gv U q k cq (@nil (val * Z)) (head_ptr (@nil (val * Z))) eq_refl ltac:(assumption) ltac:(assumption) (@Forall_nil (val * Z) (fun e => snd e < k))).
      sep_apply (cap_oc_join_q gv ((q, 7) :: U) (seg0 ++ [(w, j)]) q k (@nil (val * Z))
                   (head_ptr ((seg0 ++ [(w, j)]) ++ (@nil (val * Z))))
                   (cap_dec_insert _ _ q k Hdec ltac:(assumption) (@Forall_nil (val * Z) (fun e => snd e < k)))).
      rewrite (vh_objlist_perm gv ((q, 7) :: U) _
                 (L ++ map fst ((seg0 ++ [(w, j)]) ++ (q, k) :: (@nil (val * Z)))) ((q, 7) :: U))
        by (intro x; rewrite ?map_app; simpl; rewrite ?in_app_iff; simpl; tauto).
      sep_apply (cap_fin gv ((q, 7) :: U) L q js t stk frs2 gl2 st2 ini2
                   ((seg0 ++ [(w, j)]) ++ (@nil (val * Z))) ((seg0 ++ [(w, j)]) ++ (q, k) :: (@nil (val * Z)))
                   (head_ptr ((seg0 ++ [(w, j)]) ++ (@nil (val * Z)))) Hp2
                   (cap_head_snoc_app seg0 w j (@nil (val * Z)) ((q, k) :: (@nil (val * Z))))
                   ltac:(cap_os2)).
      entailer!.
      all: split; [apply grows_cons | left; reflexivity].
  - pose proof (cap_dec_r _ _ Hdec) as [Hd1 _].
    sep_apply (cap_oc_split gv U seg ((u, i) :: rest') (head_ptr (seg ++ (u, i) :: rest'))).
    simpl open_chain. Intros c. repeat flatten_sepcon_in_SEP.
    repeat apply -> seq_assoc. apply semax_if_seq. forward_if.
    2: { assert_PROP (isptr u) as Pu by entailer!.
         exfalso. destruct u; try contradiction.
         match goal with H : ?a = ?b |- _ => simpl in H; discriminate H end. }
    forward. all: first [ match goal with |- semax _ _ _ _ => idtac end | slot_tc gv ].
    forward.
    { entailer!. apply derives_trans with (stack_at gv stk * TT); [cancel |].
      apply cap_tc_eq; lia. }
    rewrite (cap_slot_eq gv i k FCs ltac:(lia) ltac:(lia)).
    sep_apply (vh_oc_cons gv U u i rest' c ltac:(assumption) ltac:(assumption) ltac:(assumption) Hd1).
    sep_apply (cap_oc_join gv U seg ((u, i) :: rest') (head_ptr (seg ++ (u, i) :: rest')) Hdec).
    destruct (Z.eqb_spec i k) as [Eik | Nik].
    + (* found: return it *)
      try subst i.
      repeat apply -> seq_assoc. apply semax_if_seq. forward_if; [| cbad].
      forward.
      Exists U u.
      sep_apply (cap_os_fold gv U L js t stk frs gl st ini (seg ++ (u, k) :: rest') Hp).
      unfold vmw. rewrite vm_state_os_eq. Exists (seg ++ (u, k) :: rest').
      entailer!.
      all: try split.
      all: first [ apply grows_refl | assumption ].
    + repeat apply -> seq_assoc. apply semax_if_seq. forward_if; [cbad |].
      first [ (lazymatch goal with |- semax _ _ (Ssequence Sskip _) _ => forward end) | idtac ].
      assert (Hlt : Forall (fun e => snd e < k) ((u, i) :: rest')).
      { simpl in Hstop. apply cap_rest_lt; [exact (cap_dec_r _ _ Hdec) | lia]. }
      (* create the upvalue *)
      sep_apply (cap_os_fold gv U L js t stk frs gl st ini (seg ++ ((u, i) :: rest')) Hp).
      forward_call (gv, U, L, js, t, stk, k, seg ++ ((u, i) :: rest'), hs).
      Intros vret. destruct vret as [q cq]. simpl fst; simpl snd.
      Intros.
      forward.
      rewrite vm_state_os_unfold. Intros frs2 gl2 st2 ini2.
      match goal with H : vm_props _ ((q, 7) :: U) _ _ _ _ _ _ _ |- _ => rename H into Hp2 end.
      unfold vm_data. vm_unf. repeat flatten_sepcon_in_SEP.
      destruct (cap_seg_cases seg) as [Eseg | [seg0 [w [j Eseg]]]]; subst seg.
      * (* q heads the chain *)
        change (cap_last []) with nullval. rewrite ?app_nil_l.
        repeat apply -> seq_assoc. apply semax_if_seq. forward_if; [| cbad].
        forward.
        forward.
        Exists ((q, 7) :: U) q. unfold vmw.
        sep_apply (cap_oc_new gv U q k cq ((u, i) :: rest') u eq_refl ltac:(assumption) ltac:(assumption) Hlt).
        rewrite (vh_objlist_perm gv ((q, 7) :: U) _ (L ++ map fst ((q, k) :: ((u, i) :: rest'))) ((q, 7) :: U))
          by (intro x; simpl; rewrite ?in_app_iff; simpl; tauto).
        sep_apply (cap_fin gv ((q, 7) :: U) L q js t stk frs2 gl2 st2 ini2 ((u, i) :: rest')
                     ((q, k) :: ((u, i) :: rest')) q Hp2 eq_refl ltac:(cap_os2)).
        entailer!.
        all: split; [apply grows_cons | left; reflexivity].
      * (* q after w, the last of the segment *)
        rewrite cap_last_snoc.
        sep_apply (cap_oc_split gv ((q, 7) :: U) (seg0 ++ [(w, j)]) ((u, i) :: rest')
                     (head_ptr ((seg0 ++ [(w, j)]) ++ ((u, i) :: rest')))).
        sep_apply (cap_oseg_snoc_split gv ((q, 7) :: U) seg0 w j
                     (head_ptr ((seg0 ++ [(w, j)]) ++ ((u, i) :: rest'))) (head_ptr ((u, i) :: rest'))).
        Intros cw. repeat flatten_sepcon_in_SEP.
        repeat apply -> seq_assoc. apply semax_if_seq. forward_if.
        { assert_PROP (isptr w) as Pw by entailer!.
          exfalso. destruct w; try contradiction.
          match goal with H : ?a = ?b |- _ => simpl in H; discriminate H end. }
        forward.
        forward.
        Exists ((q, 7) :: U) q. unfold vmw.
        sep_apply (cap_oseg_snoc_join gv ((q, 7) :: U) seg0 w j
                     (head_ptr ((seg0 ++ [(w, j)]) ++ ((u, i) :: rest'))) q cw
                     ltac:(assumption) ltac:(assumption) ltac:(assumption)).
        sep_apply (cap_oc_new gv U q k cq ((u, i) :: rest') u eq_refl ltac:(assumption) ltac:(assumption) Hlt).
        sep_apply (cap_oc_join_q gv ((q, 7) :: U) (seg0 ++ [(w, j)]) q k ((u, i) :: rest')
                     (head_ptr ((seg0 ++ [(w, j)]) ++ ((u, i) :: rest')))
                     (cap_dec_insert _ _ q k Hdec ltac:(assumption) Hlt)).
        rewrite (vh_objlist_perm gv ((q, 7) :: U) _
                   (L ++ map fst ((seg0 ++ [(w, j)]) ++ (q, k) :: ((u, i) :: rest'))) ((q, 7) :: U))
          by (intro x; rewrite ?map_app; simpl; rewrite ?in_app_iff; simpl; tauto).
        sep_apply (cap_fin gv ((q, 7) :: U) L q js t stk frs2 gl2 st2 ini2
                     ((seg0 ++ [(w, j)]) ++ ((u, i) :: rest')) ((seg0 ++ [(w, j)]) ++ (q, k) :: ((u, i) :: rest'))
                     (head_ptr ((seg0 ++ [(w, j)]) ++ ((u, i) :: rest'))) Hp2
                     (cap_head_snoc_app seg0 w j ((u, i) :: rest') ((q, k) :: ((u, i) :: rest')))
                     ltac:(cap_os2)).
        entailer!.
        all: split; [apply grows_cons | left; reflexivity].
Qed.
