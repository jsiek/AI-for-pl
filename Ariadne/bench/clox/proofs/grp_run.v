(* Proofs of one group of a split run (ariadne/split.py). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

#[local] Hint Resolve FILE_handle_ptr : saturate_local.
#[local] Hint Resolve FILE_handle_valid : valid_pointer.
#[local] Hint Resolve node_valid : valid_pointer.

Local Ltac lit_in := unfold lit_table; repeat (first [left; reflexivity | right]).

Lemma lit_103 : In (___stringlit_103, bytes_of [34;46;10]) lit_table.
Proof. lit_in. Qed.
Lemma lit_104 : In (___stringlit_104, bytes_of [114;98]) lit_table.
Proof. lit_in. Qed.
Lemma lit_102 : In (___stringlit_102, bytes_of [62;32]) lit_table.
Proof. lit_in. Qed.
Lemma lit_7 : In (___stringlit_7, bytes_of [10]) lit_table.
Proof. lit_in. Qed.
Lemma is_lit_105 : forall gv, is_lit gv (gv ___stringlit_105)
  (bytes_of [67;111;117;108;100;32;110;111;116;32;111;112;101;110;32;102;105;108;101;32;34]).
Proof. intros. eexists; split; [lit_in | reflexivity]. Qed.
Lemma is_lit_106 : forall gv, is_lit gv (gv ___stringlit_106)
  (bytes_of [78;111;116;32;101;110;111;117;103;104;32;109;101;109;111;114;121;32;116;111;32;114;101;97;100;32;34]).
Proof. intros. eexists; split; [lit_in | reflexivity]. Qed.

Lemma world_fold : forall gv U t stk,
  cidle gv * vm_state gv U [] [] t stk * lits gv * stdio gv * mem_mgr gv |-- world gv U.
Proof. intros. unfold world, vmw. Exists t stk. cancel. Qed.

Lemma stdio_fold : forall gv,
  data_at Ers FILEp (gv ___stdin_FILE) (gv _stdin) *
  data_at Ers FILEp (gv ___stdout_FILE) (gv _stdout) *
  data_at Ers FILEp (gv ___stderr_FILE) (gv _stderr) |-- stdio gv.
Proof. intros. unfold stdio. cancel. Qed.

Lemma world_fold_vmw : forall gv U t stk, cidle gv * vmw gv U [] [] t stk |-- world gv U.
Proof. intros. unfold world. Exists t stk. cancel. Qed.

Lemma lits_focus_m : forall gv m s, is_lit gv m s ->
  lits gv |-- cstring Ers s m * (cstring Ers s m -* lits gv).
Proof. intros gv m s [id [Hid ->]]. apply lits_focus; auto. Qed.

(* sep_apply fails on lits unless it stays folded *)
Local Opaque lits.

Lemma body_fileError : semax_body Vprog Gprog f_fileError fileError_spec.
Proof.
  start_function.
  unfold world, vmw, stdio. Intros t stk.
  forward.
  sep_apply (lits_focus_m gv m ms H).
  forward_call (Ers, m, ms, gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream; auto. }
  sep_apply (modus_ponens_wand (cstring Ers ms m) (lits gv)).
  forward.
  forward_call (sh, p, s, gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream; auto. }
  forward.
  sep_apply (lits_focus gv _ _ lit_103).
  forward_call (Ers, gv ___stringlit_103, bytes_of [34;46;10], gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream; auto. }
  forward_call 74.
  entailer!.
Qed.

(* ---------- the object list and the VM ---------- *)

Lemma In_fst_unique : forall (U : list (val * Z)) a b c,
  NoDup (map fst U) -> In (a, b) U -> In (a, c) U -> b = c.
Proof.
  induction U as [|[x y] U IH]; simpl; intros a b c Hn H1 H2; [contradiction|].
  inversion Hn as [|? ? Hx Hn']; subst.
  destruct H1 as [E1|H1], H2 as [E2|H2].
  - inversion E1; inversion E2; subst; reflexivity.
  - inversion E1; subst. exfalso. apply Hx. apply (in_map fst) in H2. exact H2.
  - inversion E2; subst. exfalso. apply Hx. apply (in_map fst) in H1. exact H1.
  - eapply IH; eauto.
Qed.

Lemma open_chain_in : forall gv U os p,
  open_chain gv U os p |-- !! Forall (fun e => In (fst e, 7) U) os && open_chain gv U os p.
Proof.
  intros. apply andp_right; [|apply derives_refl].
  revert p. induction os as [|[u i] os IH]; intros p; simpl.
  - apply prop_right. constructor.
  - Intros c. sep_apply (IH (head_ptr os)). Intros. apply prop_right.
    constructor; simpl; tauto.
Qed.

Lemma vmw_lend : forall gv U L js t stk f k,
  In (f, k) U -> k <> 6 -> k <> 7 -> ~ In f L ->
  vmw gv U L js t stk |-- vmw gv U (f :: L) js t stk * node gv U f k (next_of f U).
Proof.
  intros gv U L js t stk f k Hin H6 H7 HL. unfold vmw, vm_state.
  Intros frs gl st ini os.
  sep_apply (open_chain_in gv U os (head_ptr os)). Intros.
  match goal with H : U_ok U |- _ => destruct H as [Hnd HU] end.
  match goal with H : lent_ok U L |- _ => destruct H as [HnL HL6] end.
  assert (Hf : ~ In f (map fst os)).
  { intro Hi. apply in_map_iff in Hi. destruct Hi as [[u i] [Eu Hi]]. simpl in Eu; subst u.
    match goal with H : Forall (fun e => In (fst e, 7) U) os |- _ =>
      pose proof (proj1 (Forall_forall _ _) H _ Hi) as Hu end.
    simpl in Hu. assert (k = 7) by (eapply In_fst_unique; eauto). contradiction. }
  rewrite (objlist_l_lend gv U (L ++ map fst os) U f k)
    by (auto; rewrite in_app_iff; tauto).
  Exists frs gl st ini os.
  change ((f :: L) ++ map fst os) with (f :: (L ++ map fst os)).
  entailer!.
  repeat split; auto.
  all: try solve [constructor; auto].
  all: try solve [constructor; [exists k; auto | auto]].
Qed.

Lemma vmw_unlend : forall gv U L js t stk f k,
  In (f, k) U ->
  vmw gv U (f :: L) js t stk * node gv U f k (next_of f U) |-- vmw gv U L js t stk.
Proof.
  intros gv U L js t stk f k Hin. unfold vmw, vm_state.
  Intros frs gl st ini os.
  match goal with H : U_ok U |- _ => destruct H as [Hnd HU] end.
  match goal with H : lent_ok U (f :: L) |- _ => destruct H as [HnL HL6] end.
  inversion HnL as [|? ? HfL HnL']; subst.
  inversion HL6 as [|? ? _ HL6']; subst.
  match goal with H : Forall (fun q => ~ In q (map fst os)) (f :: L) |- _ =>
    inversion H as [|? ? Hfo Hos]; subst end.
  Exists frs gl st ini os.
  rewrite (objlist_l_lend gv U (L ++ map fst os) U f k)
    by (auto; rewrite in_app_iff; tauto).
  change ((f :: L) ++ map fst os) with (f :: (L ++ map fst os)).
  entailer!.
  all: repeat split; auto.
Qed.

Lemma vmw_facts : forall gv U L js t stk,
  vmw gv U L js t stk |--
  !! (0 <= t <= 16384 /\ Zlength stk = 16384 /\ Forall (fun j => 0 <= j <= t) js /\
      U_ok U /\ lent_ok U L) && vmw gv U L js t stk.
Proof.
  intros. apply andp_right; [|apply derives_refl].
  unfold vmw, vm_state. Intros frs gl st ini os. apply prop_right. tauto.
Qed.

Lemma stack_slot_isptr : forall gv t,
  field_compatible tVM [] (gv _vm) -> isptr (stack_slot gv t).
Proof.
  intros. unfold stack_slot.
  rewrite field_address_offset by auto with field_compatible.
  destruct H as [Hp _]. destruct (gv _vm); try contradiction. simpl. auto.
Qed.

Lemma vmw_top : forall gv U L js t stk t',
  0 <= t' <= 16384 -> Forall (fun j => 0 <= j <= t') js ->
  vmw gv U L js t stk |--
  !! isptr (stack_slot gv t) &&
  (field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm) *
   (field_at Ews tVM (DOT _stackTop) (stack_slot gv t') (gv _vm) -* vmw gv U L js t' stk)).
Proof.
  intros. unfold vmw, vm_state. Intros frs gl st ini os.
  apply andp_right.
  { entailer!. apply stack_slot_isptr; auto. }
  unfold_data_at (data_at Ews tVM _ (gv _vm)).
  cancel.
  rewrite <- wand_sepcon_adjoint.
  Exists frs gl st ini os.
  unfold_data_at (data_at Ews tVM _ (gv _vm)).
  entailer!.
Qed.

Lemma stack_slot_prev : forall gv t,
  offset_val (- sizeof tValue) (stack_slot gv (t + 1)) = stack_slot gv t.
Proof.
  intros. unfold stack_slot. rewrite offset_offset_val. f_equal. simpl. lia.
Qed.

Lemma node3_ucount : forall gv U f nx,
  node gv U f 3 nx |-- EX n : Z, !! (0 <= n <= 256) &&
    (field_at Ews tFunction (DOT _upvalueCount) (vint n) f *
     (field_at Ews tFunction (DOT _upvalueCount) (vint n) f -* node gv U f 3 nx)).
Proof.
  intros. unfold node. simpl obj_body.
  Intros ar uc nm bs ls cap code lines vals vcap varr.
  unfold fun_body. Intros.
  Exists uc. apply andp_right; [apply prop_right; lia|].
  cancel.
  rewrite <- wand_sepcon_adjoint.
  Exists ar uc nm bs ls cap code lines vals vcap varr.
  unfold fun_body. entailer!.
Qed.

Lemma node_grow_cons : forall gv U q k' f k,
  ~ In q (map fst U) -> In (f, k) U ->
  node gv U f k (next_of f U) |-- node gv ((q, k') :: U) f k (next_of f ((q, k') :: U)).
Proof.
  intros. rewrite next_of_cons.
  destruct (Val.eq f q).
  - subst. exfalso. apply H. apply (in_map fst) in H0. exact H0.
  - apply node_mono. intros x Hx. right. exact Hx.
Qed.

Lemma cstringn_data_at__ : forall sh s n p,
  cstringn sh s n p |-- data_at_ sh (tarray tschar n) p.
Proof. intros. unfold cstringn. normalize. apply data_at_data_at_. Qed.

Local Ltac bad_if := match goal with
  | H : typed_true _ _ |- _ => solve [inv H]
  | H : typed_false _ _ |- _ => solve [inv H]
  | H : ?a <> ?a |- _ => solve [exfalso; apply H; reflexivity]
  | H : ?a = ?b |- _ => solve [inv H] end.

(* forward_if whose join is the current state (the then-branch does not
   fall through), or with a fact added, or unreachable *)
Local Ltac fif_same := match goal with |- semax _ ?P _ _ => forward_if P end.
Local Ltac fif_with Q := match goal with |- semax _ (PROPx ?A ?B) _ _ => forward_if (PROPx (Q :: A) B) end.
Local Ltac fif_false := forward_if (PROP (False) LOCAL () SEP ()).

Lemma value_in_obj : forall U o k, In (o, k) U -> isptr o ->
  value_in U (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), o))).
Proof.
  intros. unfold value_in.
  split; [exists 3; split; [reflexivity | lia]|].
  split; [simpl; first [auto | left; reflexivity | right; reflexivity | split; auto]|].
  split; [simpl; auto|].
  split; [destruct o; try contradiction; simpl; auto|].
  intros _. exists k. auto.
Qed.

Lemma node3_ucount_hdr : forall gv U f nx,
  node gv U f 3 nx |-- EX n : Z, !! (0 <= n <= 256) &&
    (field_at Ews tFunction (DOT _upvalueCount) (vint n) f * data_at Ews tObj (vint 3, nx) f *
     (field_at Ews tFunction (DOT _upvalueCount) (vint n) f * data_at Ews tObj (vint 3, nx) f
        -* node gv U f 3 nx)).
Proof.
  intros. unfold node. simpl obj_body.
  Intros ar uc nm bs ls cap code lines vals vcap varr.
  unfold fun_body. Intros.
  Exists uc. apply andp_right; [apply prop_right; lia|].
  cancel.
  rewrite <- wand_sepcon_adjoint.
  Exists ar uc nm bs ls cap code lines vals vcap varr.
  unfold fun_body. entailer!.
Qed.

Lemma lent_hdrs_one : forall q h, data_at Ews tObj h q |-- lent_hdrs [(q, h)].
Proof. intros. unfold lent_hdrs. simpl. cancel. Qed.

Lemma lent_hdrs_one' : forall q h, lent_hdrs [(q, h)] |-- data_at Ews tObj h q.
Proof. intros. unfold lent_hdrs. simpl. cancel. Qed.

Lemma body_interpret : semax_body Vprog Gprog f_interpret interpret_spec.
Proof.
  start_function.
  forward_call (gv, U, sh, s, n, src).
  Intros vret. destruct vret as [U1 r]. cbn [fst snd] in *.
  unfold world. Intros t stk.
  sep_apply (vmw_facts gv U1 [] [] t stk). Intros.
  match goal with H : null_or U1 3 r |- _ => destruct H as [Hr | Hr] end.
  { subst r. fif_false.
    - forward. Exists 1. unfold world_post. Exists U1. entailer!.
      sep_apply (world_fold_vmw gv U1 t stk). cancel.
    - bad_if. }
  sep_apply (vmw_lend gv U1 [] [] t stk r 3 Hr ltac:(lia) ltac:(lia) ltac:(simpl; tauto)).
  assert (Hpr : isptr r).
  { match goal with H : U_ok U1 |- _ => destruct H as [_ HU] end.
    rewrite Forall_forall in HU. apply (HU (r, 3) Hr). }
  fif_same.
  { destruct r; try contradiction. bad_if. }
  { forward. entailer!. }
  rewrite data_at__Tsh_split.
  forward_call (v_value, 3, false, Float.of_int (Int.repr 0), r).
  { entailer!. }
  set (v1 := (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), r)))).
  sep_apply (push_res_cell gv U1 Ews v_value v1).
  forward_call (gv, U1, [r], @nil Z, t, stk, v_value, Ews, v1, @None Z,
                @None (val * Z), [r]).
  { repeat match goal with |- _ /\ _ => split end; try apply push_src_cell; try apply push_frame_same;
      try (left; reflexivity); auto with share.
    apply (value_in_obj U1 r 3); auto. }
  Intros.
  sep_apply (push_res_cell' gv U1 Ews v_value v1).
  sep_apply (node3_ucount_hdr gv U1 r (next_of r U1)). Intros nuc.
  sep_apply (lent_hdrs_one r (vint 3, next_of r U1)).
  forward_call (gv, U1, [r], @nil Z, t + 1, upd_Znth t stk v1, r, Ews, nuc,
                [(r, (vint 3, next_of r U1))]).
  all: try solve [repeat split; auto with share; try lia; intros x Hx; exact Hx].
  Intros q. unfold new_post. Intros.
  sep_apply (lent_hdrs_one' r (vint 3, next_of r U1)).
  sep_apply (vmw_top gv ((q, 2) :: U1) [r] [] (t + 1) (upd_Znth t stk v1) t
               ltac:(lia) (Forall_nil _)).
  Intros.
  forward_call (gv, stack_slot gv (t + 1)).
  rewrite stack_slot_prev.
  sep_apply (modus_ponens_wand (field_at Ews tVM (DOT _stackTop) (stack_slot gv t) (gv _vm))
               (vmw gv ((q, 2) :: U1) [r] [] t (upd_Znth t stk v1))).
  sep_apply (data_at_data_at_ Ews tValue v1 v_value).
  forward_call (v_value, 3, false, Float.of_int (Int.repr 0), q).
  set (v2 := (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), q)))).
  sep_apply (push_res_cell gv ((q, 2) :: U1) Ews v_value v2).
  forward_call (gv, (q, 2) :: U1, [r], @nil Z, t, upd_Znth t stk v1, v_value, Ews, v2, @None Z,
                @None (val * Z), [r]).
  { repeat match goal with |- _ /\ _ => split end; try apply push_src_cell; try apply push_frame_same;
      try (left; reflexivity); auto with share.
    apply (value_in_obj ((q, 2) :: U1) q 2); [left; reflexivity | auto]. }
  Intros.
  sep_apply (push_res_cell' gv ((q, 2) :: U1) Ews v_value v2).
  sep_apply (modus_ponens_wand (field_at Ews tFunction (DOT _upvalueCount) (vint nuc) r *
                                data_at Ews tObj (vint 3, next_of r U1) r)
               (node gv U1 r 3 (next_of r U1))).
  sep_apply (node_grow_cons gv U1 q 2 r 3); auto.
  sep_apply (vmw_unlend gv ((q, 2) :: U1) [] [] (t + 1) (upd_Znth t (upd_Znth t stk v1) v2) r 3).
  { right. exact Hr. }
  forward_call (gv, (q, 2) :: U1, @nil Z, t + 1, upd_Znth t (upd_Znth t stk v1) v2, q, 0).
  { repeat match goal with |- _ /\ _ => split end;
      try lia; try (left; reflexivity); try constructor. }
  Intros b.
  destruct b.
  - fif_same; [bad_if | forward; entailer! | ].
    forward_call (gv, (q, 2) :: U1, [] ++ [t + 1 - 0 - 1], t + 1, upd_Znth t (upd_Znth t stk v1) v2).
    { match goal with HH : [] ++ _ = [] |- _ => simpl in HH; discriminate HH end. }
    Intros vret. destruct vret as [[[res U3] t3] stk3]. cbn [fst snd] in *.
    Intros.
    forward.
    Exists res. unfold world_post. Exists U3. entailer!.
    { apply (grows_trans U U1 U3); [assumption|].
      apply (grows_trans U1 ((q, 2) :: U1) U3); [apply grows_cons | assumption]. }
    sep_apply (world_fold_vmw gv U3 t3 stk3).
    sep_apply (data_at_data_at_ Ews tValue v2 v_value).
    sep_apply (data_at__Tsh_join tValue v_value). cancel.
  - fif_false; [ | bad_if].
    forward.
    Exists 2. unfold world_post. Exists ((q, 2) :: U1). entailer!.
    { eapply grows_trans; [eassumption|]. apply grows_cons. }
    sep_apply (world_fold_vmw gv ((q, 2) :: U1) 0 (upd_Znth t (upd_Znth t stk v1) v2)).
    sep_apply (data_at_data_at_ Ews tValue v2 v_value).
    sep_apply (data_at__Tsh_join tValue v_value). cancel.
Qed.

(* ---------- repl ---------- *)

Lemma cstringn_valid_Ews : forall s n p, cstringn Ews s n p |-- valid_pointer p.
Proof. intros. apply cstringn_valid_pointer. apply readable_nonidentity. auto. Qed.
#[local] Hint Resolve cstringn_valid_Ews : valid_pointer.

Lemma body_repl : semax_body Vprog Gprog f_repl repl_spec.
Proof.
  start_function.
  forward_loop (EX U1 : universe, PROP (grows U U1)
      LOCAL (gvars gv; lvar _line (tarray tschar 1024) v_line)
      SEP (world gv U1; data_at_ Tsh (tarray tschar 1024) v_line))
    break: (EX U1 : universe, PROP (grows U U1)
      LOCAL (gvars gv; lvar _line (tarray tschar 1024) v_line)
      SEP (world gv U1; data_at_ Tsh (tarray tschar 1024) v_line)).
  - Exists U. entailer!. apply grows_refl.
  - Intros U1.
    unfold world at 1, vmw, stdio. Intros t stk.
    forward.
    sep_apply (lits_focus gv _ _ lit_102).
    forward_call (Ers, gv ___stringlit_102, bytes_of [62;32], gv ___stdout_FILE, false, gv).
    { simpl. entailer!. unfold std_stream; auto. }
    sep_apply (modus_ponens_wand (cstring Ers (bytes_of [62;32]) (gv ___stringlit_102)) (lits gv)).
    forward.
    rewrite data_at__Tsh_split.
    forward_call (v_line, 1024, gv ___stdin_FILE, false, gv).
    { simpl. entailer!. unfold std_stream; auto. }
    Intros r.
    destruct (eq_dec r nullval) as [Hr | Hr].
    + subst r. fif_false; [ | bad_if].
      forward.
      sep_apply (lits_focus gv _ _ lit_7).
      forward_call (Ers, gv ___stringlit_7, bytes_of [10], gv ___stdout_FILE, false, gv).
      { simpl. entailer!. unfold std_stream; auto. }
      sep_apply (modus_ponens_wand (cstring Ers (bytes_of [10]) (gv ___stringlit_7)) (lits gv)).
      forward.
      sep_apply (data_at__Tsh_join (tarray tschar 1024) v_line).
      sep_apply (stdio_fold gv).
      sep_apply (world_fold gv U1 t stk).
      Exists U1. entailer!.
    + Intros s. subst r.
      fif_same.
      { contradiction. }
      { forward. entailer!. }
      assert_PROP (Zlength s + 1 <= 1024) by entailer!.
      sep_apply (stdio_fold gv).
      sep_apply (world_fold gv U1 t stk).
      forward_call (gv, U1, Ews, s, 1024, v_line).
      unfold world_post. Intros U2.
      sep_apply (cstringn_data_at__ Ews s 1024 v_line).
      sep_apply (data_at__Tsh_join (tarray tschar 1024) v_line).
      Exists U2. entailer!. eapply grows_trans; eassumption.
  - Intros U1. forward. unfold world_post. Exists U1. entailer!.
Qed.

(* ---------- runFile ---------- *)

Lemma body_runFile : semax_body Vprog Gprog f_runFile runFile_spec.
Proof.
  start_function.
  forward_call (gv, U, p, sh, s).
  Intros vret. destruct vret as [[r bs] cap]. cbn [fst snd] in *.
  forward_call (gv, U, Ews, bs, cap, r).
  { unfold MAXCAP in *. rep_lia. }
  Intros res.
  unfold world_post. Intros U1.
  unfold world at 1, vmw. Intros t stk.
  assert_PROP (isptr r) by entailer!.
  forward_call (tarray tschar cap, r, gv).
  { rewrite if_false by (destruct r; try contradiction; discriminate).
    sep_apply (cstringn_data_at__ Ews bs cap r). cancel. }
  sep_apply (world_fold gv U1 t stk).
  fif_same.
  { forward_call 65. entailer!. }
  { forward. entailer!. }
  fif_same.
  { forward_call 70. entailer!. }
  { forward. entailer!. }
  forward.
  unfold world_post. Exists U1. entailer!.
Qed.

(* ---------- readFile ---------- *)

(* the bytes before the first zero *)
Fixpoint cut0 (l : list byte) : list byte :=
  match l with
  | [] => []
  | b :: l' => if Byte.eq_dec b Byte.zero then [] else b :: cut0 l'
  end.

Lemma cut0_spec : forall l, ~ In Byte.zero (cut0 l) /\
  (cut0 l = l \/ exists r, l = cut0 l ++ Byte.zero :: r).
Proof.
  induction l as [|b l [IH1 IH2]]; simpl.
  - split; auto.
  - destruct (Byte.eq_dec b Byte.zero).
    + subst. split; [auto|]. right. exists l. reflexivity.
    + split.
      * intros [E|E]; [congruence|tauto].
      * destruct IH2 as [E|[r E]]; [left; congruence | right; exists r; simpl; f_equal; exact E].
Qed.

Lemma cut0_len : forall l, Zlength (cut0 l) <= Zlength l.
Proof.
  induction l as [|b l IH]; simpl; [lia|].
  destruct (Byte.eq_dec b Byte.zero); rewrite ?Zlength_cons, ?Zlength_nil; list_solve.
Qed.

Lemma cstringn_cut : forall sh bs cap p, Zlength bs < cap ->
  data_at sh (tarray tschar cap)
    (map Vbyte (bs ++ [Byte.zero]) ++ Zrepeat Vundef (cap - (Zlength bs + 1))) p
  |-- cstringn sh (cut0 bs) cap p.
Proof.
  intros sh bs cap p Hc. destruct (cut0_spec bs) as [Hn [E | [r E]]].
  - unfold cstringn. rewrite E. entailer!; rewrite <- E; auto.
  - unfold cstringn. apply andp_right; [apply prop_right; auto|].
    set (c := cut0 bs) in *. clearbody c. subst bs.
    replace (map Vbyte ((c ++ Byte.zero :: r) ++ [Byte.zero]) ++
             Zrepeat Vundef (cap - (Zlength (c ++ Byte.zero :: r) + 1)))
      with (map Vbyte (c ++ [Byte.zero]) ++
            (map Vbyte (r ++ [Byte.zero]) ++
             Zrepeat Vundef (cap - (Zlength (c ++ Byte.zero :: r) + 1)))).
    2: { rewrite app_assoc. f_equal. rewrite <- map_app. f_equal.
         rewrite <- !app_assoc. reflexivity. }
    rewrite (split2_data_at_Tarray_app (Zlength c + 1) cap sh tschar
               (map Vbyte (c ++ [Byte.zero]))
               (map Vbyte (r ++ [Byte.zero]) ++
                Zrepeat Vundef (cap - (Zlength (c ++ Byte.zero :: r) + 1)))) by list_solve.
    rewrite (split2_data_at_Tarray_app (Zlength c + 1) cap sh tschar
               (map Vbyte (c ++ [Byte.zero]))
               (Zrepeat Vundef (cap - (Zlength c + 1)))) by list_solve.
    cancel.
Qed.

Lemma fc0_sub : forall cap i p, field_compatible (tarray tschar cap) [] p -> 0 <= i <= cap ->
  field_compatible0 (tarray tschar cap) (SUB i) p.
Proof.
  intros cap i p (A & B & C & D & E) Hi. repeat split; auto; simpl; lia.
Qed.

Lemma fa0_sub : forall cap i p, field_compatible (tarray tschar cap) [] p -> 0 <= i <= cap ->
  field_address0 (tarray tschar cap) (SUB i) p = offset_val i p.
Proof.
  intros. rewrite field_address0_offset by (apply fc0_sub; auto). simpl. f_equal. lia.
Qed.

Lemma buf_split : forall cap (bs : list byte) p, Zlength bs < cap ->
  field_compatible (tarray tschar cap) [] p ->
  data_at Ews (tarray tschar cap) (map Vbyte bs ++ Zrepeat Vundef (cap - Zlength bs)) p =
  data_at Ews (tarray tschar (Zlength bs)) (map Vbyte bs) p *
  data_at Ews (tarray tschar (cap - 1 - Zlength bs)) (Zrepeat Vundef (cap - 1 - Zlength bs))
    (offset_val (Zlength bs) p) *
  data_at Ews (tarray tschar (cap - (cap - 1))) [Vundef]
    (offset_val (cap - 1) p).
Proof.
  intros.
  rewrite <- (fa0_sub cap (Zlength bs) p) by list_solve.
  rewrite <- (fa0_sub cap (cap - 1) p) by list_solve.
  rewrite (split3_data_at_Tarray_tschar Ews cap (Zlength bs) (cap - 1)) by list_solve.
  replace (sublist 0 (Zlength bs) (map Vbyte bs ++ Zrepeat Vundef (cap - Zlength bs)))
    with (map Vbyte bs) by list_solve.
  replace (sublist (Zlength bs) (cap - 1) (map Vbyte bs ++ Zrepeat Vundef (cap - Zlength bs)))
    with (Zrepeat Vundef (cap - 1 - Zlength bs)) by list_solve.
  replace (sublist (cap - 1) cap (map Vbyte bs ++ Zrepeat Vundef (cap - Zlength bs)))
    with [Vundef] by list_solve.
  reflexivity.
Qed.

Lemma buf_join : forall cap (bs bytes : list byte) k p,
  Zlength bytes = k -> 0 <= k <= cap - 1 - Zlength bs -> 0 <= Zlength bs ->
  field_compatible (tarray tschar cap) [] p ->
  data_at Ews (tarray tschar (Zlength bs)) (map Vbyte bs) p *
  data_at Ews (tarray tschar (1 * (cap - 1 - Zlength bs)))
    (map Vbyte bytes ++ Zrepeat Vundef (1 * (cap - 1 - Zlength bs - k)))
    (offset_val (Zlength bs) p) *
  data_at Ews (tarray tschar (cap - (cap - 1))) [Vundef]
    (offset_val (cap - 1) p)
  |-- data_at Ews (tarray tschar cap)
        (map Vbyte (bs ++ bytes) ++ Zrepeat Vundef (cap - Zlength (bs ++ bytes))) p.
Proof.
  intros.
  rewrite <- (fa0_sub cap (Zlength bs) p) by list_solve.
  rewrite <- (fa0_sub cap (cap - 1) p) by list_solve.
  rewrite (split3_data_at_Tarray_tschar Ews cap (Zlength bs) (cap - 1)) by list_solve.
  rewrite !Z.mul_1_l.
  replace (sublist 0 (Zlength bs) (map Vbyte (bs ++ bytes) ++ Zrepeat Vundef (cap - Zlength (bs ++ bytes))))
    with (map Vbyte bs) by list_solve.
  replace (sublist (Zlength bs) (cap - 1) (map Vbyte (bs ++ bytes) ++ Zrepeat Vundef (cap - Zlength (bs ++ bytes))))
    with (map Vbyte bytes ++ Zrepeat Vundef (cap - 1 - Zlength bs - k)) by list_solve.
  replace (sublist (cap - 1) cap (map Vbyte (bs ++ bytes) ++ Zrepeat Vundef (cap - Zlength (bs ++ bytes))))
    with [Vundef] by list_solve.
  cancel.
Qed.

Lemma piece_ : forall n p,
  data_at Ews (tarray tschar n) (Zrepeat Vundef n) p |-- data_at_ Ews (tarray tschar (1 * n)) p.
Proof. intros. rewrite Z.mul_1_l, data_at__tarray. apply derives_refl. Qed.

Lemma body_readFile : semax_body Vprog Gprog f_readFile readFile_spec.
Proof.
  start_function.
  unfold world, vmw. Intros t stk.
  sep_apply (lits_focus gv _ _ lit_104).
  forward_call (sh, Ers, p, gv ___stringlit_104, s, bytes_of [114;98]).
  { cancel. }
  Intros f.
  sep_apply (modus_ponens_wand (cstring Ers (bytes_of [114;98]) (gv ___stringlit_104)) (lits gv)).
  destruct (eq_dec f nullval) as [Hf|Hf].
  { subst f. fif_false.
    - sep_apply (world_fold gv U t stk).
      forward_call (gv, U, gv ___stringlit_105,
        bytes_of [67;111;117;108;100;32;110;111;116;32;111;112;101;110;32;102;105;108;101;32;34],
        p, sh, s).
      { first [apply is_lit_105 | split; [apply is_lit_105 | auto]]. }
      all: try (Intros; contradiction).
    - bad_if. }
  assert_PROP (isptr f) as Hpf by entailer!.
  fif_same.
  { destruct f; try contradiction; bad_if. }
  { forward. entailer!. }
  forward. forward.
  forward_call (existT (fun t : type => list (reptype t)) tschar [], nullval, 0, 1024, gv).
  { simpl. entailer!. }
  { repeat match goal with |- _ /\ _ => split end;
      try lia; try (simpl; rep_lia); try (intros; split; auto). }
  Intros q.
  rewrite (if_true (nullval = nullval)) by auto.
  destruct (eq_dec q nullval) as [Hq|Hq].
  { subst q. fif_false.
    - sep_apply (world_fold gv U t stk).
      forward_call (gv, U, gv ___stringlit_106,
        bytes_of [78;111;116;32;101;110;111;117;103;104;32;109;101;109;111;114;121;32;116;111;32;114;101;97;100;32;34],
        p, sh, s).
      { first [apply is_lit_106 | split; [apply is_lit_106 | auto]]. }
      all: try (Intros; contradiction).
    - bad_if. }
  assert_PROP (isptr q) as Hpq by entailer!.
  fif_same.
  { destruct q; try contradiction; bad_if. }
  { forward. entailer!. }
  forward_loop (EX cap : Z, EX bs : list byte, EX buf : val,
     PROP (Zlength bs < cap <= MAXCAP)
     LOCAL (temp _file f; temp _capacity (Vlong (Int64.repr cap));
            temp _size (Vlong (Int64.repr (Zlength bs))); temp _buffer buf; gvars gv; temp _path p)
     SEP (cidle gv; vm_state gv U [] [] t stk; lits gv; stdio gv; mem_mgr gv; cstring sh s p;
          FILE_handle f; malloc_token Ews (tarray tschar cap) buf;
          data_at Ews (tarray tschar cap) (map Vbyte bs ++ Zrepeat Vundef (cap - Zlength bs)) buf))
  break: (EX cap : Z, EX bs : list byte, EX buf : val,
     PROP (Zlength bs < cap - 1; cap <= MAXCAP)
     LOCAL (temp _file f; temp _size (Vlong (Int64.repr (Zlength bs))); temp _buffer buf;
            gvars gv; temp _path p)
     SEP (cidle gv; vm_state gv U [] [] t stk; lits gv; stdio gv; mem_mgr gv; cstring sh s p;
          FILE_handle f; malloc_token Ews (tarray tschar cap) buf;
          data_at Ews (tarray tschar cap) (map Vbyte bs ++ Zrepeat Vundef (cap - Zlength bs)) buf)).
  { Exists 1024 (@nil byte) q. entailer!. unfold MAXCAP; rewrite Zlength_nil; lia. }
  { Intros cap bs buf.
    forward.
    assert_PROP (field_compatible (tarray tschar cap) [] buf) as Hfc by entailer!.
    assert (0 <= Zlength bs) by apply Zlength_nonneg.
    rewrite (buf_split cap bs buf) by first [lia | exact Hfc].
    sep_apply (piece_ (cap - 1 - Zlength bs) (offset_val (Zlength bs) buf)).
    forward_call (offset_val (Zlength bs) buf, 1,
                  cap - 1 - Zlength bs, f, true, gv).
    all: try (unfold MAXCAP in *; rep_lia).
    Intros vret. destruct vret as [k bytes]. cbn [fst snd] in *.
    forward.
    unfold MAXCAP in H.
    rewrite ?sub64_repr.
    fif_with (k = cap - 1 - Zlength bs).
    - assert (k < cap - 1 - Zlength bs).
      { rewrite ?sub64_repr in H3. rewrite !Int64.unsigned_repr in H3 by rep_lia. lia. }
      forward.
      Exists cap (bs ++ bytes) buf.
      rewrite (ptrofs_to_int64_repr (eq_refl _)), add64_repr.
      sep_apply (buf_join cap bs bytes k buf ltac:(lia) ltac:(lia) ltac:(lia) Hfc).
      rewrite Zlength_app. unfold MAXCAP. entailer!. do 2 f_equal; lia.
    - assert (k = cap - 1 - Zlength bs).
      { rewrite ?sub64_repr in H3. rewrite !Int64.unsigned_repr in H3 by rep_lia. lia. }
      forward. entailer!.
    - Intros.
      rewrite (ptrofs_to_int64_repr (eq_refl _)), add64_repr.
      sep_apply (buf_join cap bs bytes k buf ltac:(lia) ltac:(lia) ltac:(lia) Hfc).
      assert (Zlength (bs ++ bytes) = cap - 1) by (rewrite Zlength_app; lia).
      replace (Zlength bs + k) with (Zlength (bs ++ bytes)) by lia.
      forward.
      forward_if (EX g : val,
        PROP ()
        LOCAL (temp _grown g; temp _size (Vlong (Int64.repr (Zlength (bs ++ bytes))));
               temp _file f; temp _capacity (Vlong (Int64.repr cap));
               temp _buffer buf; gvars gv; temp _path p)
        SEP (cidle gv; vm_state gv U [] [] t stk; lits gv; stdio gv; mem_mgr gv; cstring sh s p;
             FILE_handle f;
             if eq_dec g nullval
             then malloc_token Ews (tarray tschar cap) buf *
                  data_at Ews (tarray tschar cap)
                    (map Vbyte (bs ++ bytes) ++ Zrepeat Vundef (cap - Zlength (bs ++ bytes))) buf
             else !! (2 * cap <= MAXCAP) && (malloc_token Ews (tarray tschar (2 * cap)) g *
                  data_at Ews (tarray tschar (2 * cap))
                    (map Vbyte (bs ++ bytes) ++ Zrepeat Vundef (2 * cap - Zlength (bs ++ bytes))) g))).
      + assert (cap <= 536870912).
        { replace (Int.signed (Int.shl (Int.repr 1) (Int.repr 29))) with 536870912 in H5 by reflexivity.
          unfold Int64.ltu in H5. rewrite !Int64.unsigned_repr in H5 by rep_lia.
          destruct (zlt 536870912 cap); [discriminate | lia]. }
        assert_PROP (isptr buf) as Hbuf by entailer!.
        forward_call (existT (fun ty : type => list (reptype ty)) tschar
                        (map Vbyte (bs ++ bytes) ++ Zrepeat Vundef (cap - Zlength (bs ++ bytes))),
                      buf, cap, (2 * cap)%Z, gv).
        { entailer!. destruct buf; try contradiction. simpl.
          rewrite (Z.mul_comm cap 2). reflexivity. }
        { rewrite if_false by (destruct buf; try contradiction; discriminate).
          cbn [projT1 projT2]. cancel. }
        { simpl. rep_lia. }
        Intros g.
        try forward.
        Exists g.
        rewrite (if_false (buf = nullval)) by (destruct buf; try contradiction; discriminate).
        cbn [projT1 projT2].
        destruct (eq_dec g nullval).
        * entailer!.
        * replace (default_val tschar) with Vundef by reflexivity.
          rewrite Z.min_l by lia.
          entailer!.
          { unfold MAXCAP; lia. }
          apply derives_refl'. f_equal.
          replace (default_val tschar) with Vundef by reflexivity. list_solve.
      + forward. Exists nullval. entailer!. rewrite if_true by auto. cancel.
      + Intros g. destruct (eq_dec g nullval) as [Hg|Hg].
        * subst g. fif_false.
          -- assert_PROP (isptr buf) as Hbuf by entailer!.
             forward_call (tarray tschar cap, buf, gv).
             { rewrite if_false by (destruct buf; try contradiction; discriminate).
               sep_apply (data_at_data_at_ Ews (tarray tschar cap)). cancel. }
             sep_apply (world_fold gv U t stk).
             forward_call (gv, U, gv ___stringlit_106,
               bytes_of [78;111;116;32;101;110;111;117;103;104;32;109;101;109;111;114;121;32;116;111;32;114;101;97;100;32;34],
               p, sh, s).
             { first [apply is_lit_106 | split; [apply is_lit_106 | auto]]. }
             all: try (Intros; contradiction).
          -- bad_if.
        * Intros. assert_PROP (isptr g) as Hpg by entailer!.
          fif_same.
          { destruct g; try contradiction; bad_if. }
          { forward. entailer!. }
          forward. forward.
          Exists (2 * cap)%Z (bs ++ bytes) g.
          rewrite mul64_repr.
          entailer!. rewrite Z.mul_comm. reflexivity. }
  Intros cap bs buf.
  pose proof (Zlength_nonneg bs).
  forward.
  forward_call f.
  forward.
  sep_apply (world_fold gv U t stk).
  Exists buf (cut0 bs) cap.
  pose proof (cut0_len bs).
  entailer!.
  apply derives_trans with (data_at Ews (tarray tschar cap)
    (map Vbyte (bs ++ [Byte.zero]) ++ Zrepeat Vundef (cap - (Zlength bs + 1))) buf).
  { apply derives_refl'. f_equal.
    replace (vint 0) with (Vbyte Byte.zero) by reflexivity. list_solve. }
  apply cstringn_cut. lia.
Qed.

(* ---------- not proved ---------- *)

(* run: OP_GET_UPVALUE on a closed upvalue calls push(upvalue->location),
   where location = &upvalue->closed lies inside the upvalue's node in the
   object list.  push_spec accepts only a caller-owned cell (src None, which
   needs the node lent out) or a stack slot, and with frames active (js <> [])
   trace_ok forbids lent objects.  So push_spec must be changed first. *)
Lemma body_run : semax_body Vprog Gprog f_run run_spec.
Proof. Admitted.

(* clox_main: the frozen post asks for data_at_ of __stdin_FILE,
   __stdout_FILE and __stderr_FILE (extern globals, 1 byte each), which the
   pre does not give (globvar2pred of an extern with no init is emp). *)
Lemma body_clox_main : semax_body Vprog Gprog f_clox_main clox_main_spec.
Proof. Admitted.
