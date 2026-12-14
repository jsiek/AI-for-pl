(* Proofs of one group of a split run (ariadne/split.py). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp.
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
  ni_pre.
  forward_call (gv, U1, [r], @nil Z, t, stk, v_value, Ews, v1, @None Z,
                @None (val * Z), [r], false).
  { repeat match goal with |- _ /\ _ => split end; try (let Hn := fresh in intro Hn; discriminate Hn); try apply push_src_cell; try apply push_frame_same;
      try (left; reflexivity); auto with share.
    apply (value_in_obj U1 r 3); auto. }
  Intros. ni_post.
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
  ni_pre.
  forward_call (gv, (q, 2) :: U1, [r], @nil Z, t, upd_Znth t stk v1, v_value, Ews, v2, @None Z,
                @None (val * Z), [r], false).
  { repeat match goal with |- _ /\ _ => split end; try (let Hn := fresh in intro Hn; discriminate Hn); try apply push_src_cell; try apply push_frame_same;
      try (left; reflexivity); auto with share.
    apply (value_in_obj ((q, 2) :: U1) q 2); [left; reflexivity | auto]. }
  Intros. ni_post.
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

(* ---------- errorTrace ---------- *)

Lemma et_node3 : forall gv U f nx,
  node gv U f 3 nx |-- EX nm : val, EX bs : list Z, EX ls : list Z, EX cap : Z, EX lines : val,
   EX cv : reptype tChunk,
   !! (Zlength ls = Zlength bs /\ Zlength bs <= cap <= Int.max_signed /\
       Forall (fun l => Int.min_signed <= l <= Int.max_signed) ls /\ null_or U 6 nm /\
       fst cv = vint (Zlength bs) /\ fst (snd (snd (snd cv))) = lines) &&
   (field_at Ews tFunction (DOT _chunk) cv f *
    field_at Ews tFunction (DOT _name) nm f *
    (if zeq cap 0 then emp
     else data_at Ews (tarray tint cap) (map (fun b => vint b) ls ++ Zrepeat Vundef (cap - Zlength ls)) lines) *
    (field_at Ews tFunction (DOT _chunk) cv f *
     field_at Ews tFunction (DOT _name) nm f *
     (if zeq cap 0 then emp
      else data_at Ews (tarray tint cap) (map (fun b => vint b) ls ++ Zrepeat Vundef (cap - Zlength ls)) lines)
     -* node gv U f 3 nx)).
Proof.
  intros. unfold node at 1. cbn [obj_body].
  Intros ar uc nm bs ls cap code lines vals vcap varr. unfold fun_body at 1, chunk_heap at 1. Intros.
  Exists nm bs ls cap lines (chunk_val bs ls cap code lines vals vcap varr).
  apply andp_right; [apply prop_right; repeat split; auto; lia |].
  destruct (zeq cap 0) as [E0|E0].
  - Intros. rewrite sepcon_emp.
    cancel.
    rewrite <- wand_sepcon_adjoint. unfold node. cbn [obj_body].
    Exists ar uc nm bs ls cap code lines vals vcap varr. unfold fun_body, chunk_heap.
    rewrite if_true by auto. entailer!.
  - cancel.
    rewrite <- wand_sepcon_adjoint. unfold node. cbn [obj_body].
    Exists ar uc nm bs ls cap code lines vals vcap varr. unfold fun_body, chunk_heap.
    rewrite if_false by auto. entailer!.
Qed.

Lemma et_node6 : forall gv U n nx,
  node gv U n 6 nx |-- EX s : list byte, EX cp : val,
    field_at Ews tString (DOT _chars) cp n * cstring Ews s cp *
    (field_at Ews tString (DOT _chars) cp n * cstring Ews s cp -* node gv U n 6 nx).
Proof.
  intros. unfold node at 1. cbn [obj_body]. Intros s cp h.
  Exists s cp. unfold cstring. entailer!.
  rewrite <- wand_sepcon_adjoint. unfold node. cbn [obj_body].
  Exists s cp h. Intros. entailer!.
Qed.

Lemma et_frames : forall gv (frs : list (reptype tFrame)) i,
  0 <= i < 64 -> Zlength frs = 64 ->
  field_at Ews tVM (DOT _frames) frs (gv _vm) |--
  data_at Ews tFrame (Znth i frs) (field_address tVM [ArraySubsc i; StructField _frames] (gv _vm)) *
  (data_at Ews tFrame (Znth i frs) (field_address tVM [ArraySubsc i; StructField _frames] (gv _vm)) -*
   field_at Ews tVM (DOT _frames) frs (gv _vm)).
Proof.
  intros. rewrite (field_at_data_at Ews tVM (DOT _frames)). simpl nested_field_type.
  assert_PROP (field_compatible (tarray tFrame 64) [] (field_address tVM (DOT _frames) (gv _vm))) as FCa
    by entailer!.
  rewrite (focus_elem Ews tFrame 64 i frs) by auto.
  replace (field_address tVM [ArraySubsc i; StructField _frames] (gv _vm))
    with (field_address (tarray tFrame 64) [ArraySubsc i] (field_address tVM (DOT _frames) (gv _vm))).
  2:{ change ([ArraySubsc i; StructField _frames]) with ([ArraySubsc i] ++ [StructField _frames]).
      rewrite field_address_app. reflexivity. }
  cancel. rewrite <- wand_sepcon_adjoint. cancel.
Qed.

Lemma et_unlend : forall gv U LL q k, U_ok U -> In (q, k) U -> ~ In q LL ->
  node gv U q k (next_of q U) * objlist_l gv U (q :: LL) U |-- objlist_l gv U LL U.
Proof. intros. rewrite (vh_lend gv U LL q k) by auto. auto. Qed.

Lemma et_reset : forall gv U L stk (frs : list (reptype tFrame)) (gl st : reptype tTable) ini,
  Zlength frs = 64 -> Zlength stk = 16384 -> Forall (value_in U) stk -> In (ini, 6) U ->
  U_ok U -> lent_ok U L ->
  field_at Ews tVM (DOT _stackTop) (field_address tVM (DOT _stack) (gv _vm)) (gv _vm) *
  field_at Ews tVM (DOT _frameCount) (vint 0) (gv _vm) *
  field_at Ews tVM (DOT _openUpvalues) nullval (gv _vm) *
  field_at Ews tVM (DOT _frames) frs (gv _vm) *
  spacer Ews 1540 1544 (gv _vm) * stack_at gv stk *
  field_at Ews tVM (DOT _globals) gl (gv _vm) * field_at Ews tVM (DOT _strings) st (gv _vm) *
  field_at Ews tVM (DOT _initString) ini (gv _vm) *
  field_at Ews tVM (DOT _objects) (head_ptr U) (gv _vm) *
  table_at U gl * table_at U st * objlist_l gv U L U
  |-- vm_state gv U L [] 0 stk.
Proof.
  intros.
  assert_PROP (isptr (field_address tVM (DOT _stack) (gv _vm))) as Hp.
  { unfold stack_at. entailer!. }
  assert (E0 : stack_slot gv 0 = field_address tVM (DOT _stack) (gv _vm)).
  { unfold stack_slot. rewrite Z.mul_0_r. apply isptr_offset_val_zero. auto. }
  rewrite <- E0.
  eapply derives_trans; [| apply (vh_vm_fold gv U L [] 0 stk frs gl st ini [])].
  - unfold open_chain, head_ptr. simpl map. rewrite app_nil_r, Zlength_nil. entailer!.
  - refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))).
    all: first [assumption | (rewrite Zlength_nil; lia) | lia
               | (intros ? ?; rewrite Zlength_nil in *; lia) | (intros ? ? ?; rewrite Zlength_nil in *; lia)
               | constructor | (rewrite Forall_forall; intros; simpl; tauto)].
Qed.

Local Ltac et_mp := match goal with |- context [SEPx ?R] =>
  match R with context [(?P -* ?Q) :: _] => sep_apply (modus_ponens_wand P Q) end end.

Lemma body_errorTrace : semax_body Vprog Gprog f_errorTrace errorTrace_spec.
Proof.
  start_function.
  unfold vmw, stdio. Intros. repeat flatten_sepcon_in_SEP.
  forward.
  lits_get gv (gv ___stringlit_7) (bytes_of [10]).
  forward_call (Ers, gv ___stringlit_7, bytes_of [10], gv ___stderr_FILE, false, gv).
  { fputs_side. }
  lits_put gv (gv ___stringlit_7) (bytes_of [10]).
  unfold vm_state. Intros frs gl st ini os. repeat flatten_sepcon_in_SEP.
  vm_unf. repeat flatten_sepcon_in_SEP.
  forward. forward.
  match goal with H : trace_ok _ _ |- _ => rename H into Htr end.
  sep_apply (vh_vm_fold gv U L js t stk frs gl st ini os
    (conj H0 (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
      (conj H8 (conj H9 (conj H10 H11)))))))))))).
  forward_loop (EX i : Z, PROP (-1 <= i < Zlength js)
      LOCAL (temp _i (vint i); gvars gv)
      SEP (vm_state gv U L js t stk; lits gv; data_at Ers FILEp (gv ___stdin_FILE) (gv _stdin);
           data_at Ers FILEp (gv ___stdout_FILE) (gv _stdout);
           data_at Ers FILEp (gv ___stderr_FILE) (gv _stderr); mem_mgr gv))
    break: (PROP () LOCAL (gvars gv)
      SEP (vm_state gv U L js t stk; lits gv; data_at Ers FILEp (gv ___stdin_FILE) (gv _stdin);
           data_at Ers FILEp (gv ___stdout_FILE) (gv _stdout);
           data_at Ers FILEp (gv ___stderr_FILE) (gv _stderr); mem_mgr gv)).
  { Exists (Zlength js - 1). entailer!. }
  { Intros i.
    forward_if.
    2:{ forward. entailer!. }
    assert (HL : L = []) by (destruct Htr as [ E | E ]; subst; auto; rewrite Zlength_nil in *; lia).
    subst L.
    clear dependent frs. clear dependent gl. clear dependent st. clear dependent os.
    unfold vm_state. Intros frs gl st ini' os. repeat flatten_sepcon_in_SEP.
    match goal with H : forall a, 0 <= a < Zlength js -> frame_in _ _ _ _ |- _ => rename H into Hfi end.
    match goal with H : Zlength frs = 64 |- _ => rename H into Hfrs end.
    assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
    { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
    assert (HU : U_ok U) by assumption.
    vm_unf. repeat flatten_sepcon_in_SEP.
    assert_PROP (field_compatible tVM [ArraySubsc i; StructField _frames] (gv _vm)) as FCf.
    { entailer!. all: try (rewrite field_compatible_cons; simpl; split; try lia; auto). }
    assert (Hvm : isptr (gv _vm)) by (destruct FCf; auto).
    forward.
    match goal with |- context [temp _frame ?x] =>
      replace x with (field_address tVM [ArraySubsc i; StructField _frames] (gv _vm)) end.
    2:{ symmetry. unfold sem_binary_operation', eval_field. simpl. rewrite vh_add_pf by (try apply isptr_offset_val'; auto; rep_lia).
        rewrite field_address_offset by auto. rewrite !offset_offset_val. f_equal; simpl; lia. }
    sep_apply (et_frames gv frs i ltac:(lia) Hfrs).
    pose proof (Hfi i ltac:(lia)) as Hf0.
    destruct (Znth i frs) as [cl [ip sl]] eqn:Efr.
    destruct Hf0 as [Hcl [[k [Ek Hk]] Hsl]]. subst ip.
    remember (field_address tVM [ArraySubsc i; StructField _frames] (gv _vm)) as fr eqn:Efrv.
    assert_PROP (field_compatible tFrame [] fr) as FCe. { entailer!. }
    assert (O0 : offset_val 0 fr = field_address tFrame (DOT _closure) fr)
      by (rewrite field_address_offset by auto with field_compatible; reflexivity).
    assert (O8 : offset_val 8 fr = field_address tFrame (DOT _ip) fr)
      by (rewrite field_address_offset by auto with field_compatible; reflexivity).
    assert (Hcl' : ~ In cl ([] ++ map fst os)).
    { eapply vh_not_lent with (k := 2); eauto; try lia; auto. }
    rewrite (vh_lend gv U ([] ++ map fst os) cl 2) by auto.
    sep_apply (vh_node2_fun gv U cl (next_of cl U)). Intros f.
    assert (Hfp : isptr f) by (eapply vh_U_ptr; eauto).
    forward. forward. forward. forward.
    assert (Hf : ~ In f (cl :: [] ++ map fst os)).
    { intros [E|E]; [ exact (vh_kind_ne U f 3 cl 2 HU H0 Hcl ltac:(lia) (eq_sym E)) |].
      revert E. eapply vh_not_lent with (k := 3); eauto; try lia; auto. }
    rewrite (vh_lend gv U (cl :: [] ++ map fst os) f 3) by auto.
    sep_apply (et_node3 gv U f (next_of f U)). Intros nm bs ls cap lines cv.
    match goal with H : fst _ = vint (Zlength bs) |- _ => rename H into Hc1 end.
    match goal with H : fst (snd (snd (snd _))) = lines |- _ => rename H into Hc4 end.
    match goal with H : Forall (fun l => _ <= l <= _) ls |- _ => rename H into Hlr end.
    match goal with H : Zlength ls = Zlength bs |- _ => rename H into Hls end.
    destruct cv as [c1 [c2 [c3 [c4 c5]]]]. simpl in Hc1, Hc4. subst c1 c4.
    forward.
    lits_get gv (gv ___stringlit_1) (bytes_of [91;108;105;110;101;32]).
    forward_call (Ers, gv ___stringlit_1, bytes_of [91;108;105;110;101;32], gv ___stderr_FILE, false, gv).
    { fputs_side. }
    lits_put gv (gv ___stringlit_1) (bytes_of [91;108;105;110;101;32]).
    set (B := ((0 <=? k - 1) && (k - 1 <? Zlength bs))%bool).
    match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
      forward_if (PROPx P (LOCALx (temp _t'1 (Val.of_bool B) :: Q) (SEPx R))) end.
    { forward. forward. entailer!.
      unfold B. destruct (Z.leb_spec 0 (k - 1)); [|lia]. simpl.
      pose proof (Zlength_nonneg bs).
      unfold Int.lt. destruct (zlt _ _) as [Z1|Z1];
        rewrite ?Int.signed_repr in Z1 by rep_lia;
        destruct (Z.ltb_spec (k - 1) (Zlength bs)); try reflexivity; lia. }
    { forward. entailer!.
      unfold B. destruct (Z.leb_spec 0 (k - 1)); [lia|]. reflexivity. }
    match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
      forward_if (PROPx P (LOCALx (temp _t'2 (vint (if B then Znth (k - 1) ls else 0)) :: Q) (SEPx R))) end.
    { destruct B eqn:EB; [| bad].
      unfold B in EB. apply andb_true_iff in EB. destruct EB as [EB1 EB2].
      apply Z.leb_le in EB1. apply Z.ltb_lt in EB2.
      rewrite if_false by lia. Intros.
      forward. forward.
      { entailer!. rewrite app_Znth1 by (rewrite Zlength_map; lia). rewrite Znth_map by lia. auto. }
      rewrite app_Znth1 by (rewrite Zlength_map; lia). rewrite Znth_map by lia.
      forward. entailer!. rewrite if_false by lia. auto. }
    { destruct B eqn:EB; [bad |]. forward. entailer!. }
    forward.
    forward_call (gv, gv ___stderr_FILE, if B then Znth (k - 1) ls else 0).
    { split; [unfold std_stream; auto |].
      destruct B eqn:EB; [| rep_lia].
      unfold B in EB. apply andb_true_iff in EB. destruct EB as [EB1 EB2].
      apply Z.leb_le in EB1. apply Z.ltb_lt in EB2.
      apply (proj1 (Forall_Znth _ _) Hlr); lia. }
    forward.
    lits_get gv (gv ___stringlit_81) (bytes_of [93;32;105;110;32]).
    forward_call (Ers, gv ___stringlit_81, bytes_of [93;32;105;110;32], gv ___stderr_FILE, false, gv).
    { fputs_side. }
    lits_put gv (gv ___stringlit_81) (bytes_of [93;32;105;110;32]).
    assert (Hnmp : nm = nullval \/ (isptr nm /\ In (nm, 6) U)).
    { match goal with Hn : null_or U 6 nm |- _ => destruct Hn as [E|E] end;
        [left; auto | right; split; auto; eapply vh_U_ptr; eauto]. }
    forward.
    { entailer!. destruct Hnmp as [->|[Hp _]]; [simpl; auto | destruct nm; try contradiction; simpl; auto]. }
    assert (Hnl : nm <> nullval -> ~ In nm (f :: cl :: [] ++ map fst os)).
    { intros Hn0. destruct Hnmp as [->|[Hp Hn6]]; [congruence |].
      intros [E|[E|E]].
      - exact (vh_kind_ne U nm 6 f 3 HU Hn6 H0 ltac:(lia) (eq_sym E)).
      - exact (vh_kind_ne U nm 6 cl 2 HU Hn6 Hcl ltac:(lia) (eq_sym E)).
      - revert E. eapply vh_not_lent with (k := 6); eauto; try lia; auto. }
    match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
      forward_if (PROPx P (LOCALx Q (SEPx R))) end.
    { destruct Hnmp as [->|[Hp Hn6]].
      - apply denote_tc_test_eq_split; auto with valid_pointer.
      - assert (Hn0 : nm <> nullval) by (intro E; subst; contradiction).
        sep_apply (objlist_l_valid gv U (f :: cl :: [] ++ map fst os) U nm 6 Hn6 (Hnl Hn0) (proj1 HU)).
        apply denote_tc_test_eq_split; auto with valid_pointer. }
    { forward.
      lits_get gv (gv ___stringlit_83) (bytes_of [115;99;114;105;112;116;10]).
      forward_call (Ers, gv ___stringlit_83, bytes_of [115;99;114;105;112;116;10], gv ___stderr_FILE, false, gv).
      { fputs_side. }
      lits_put gv (gv ___stringlit_83) (bytes_of [115;99;114;105;112;116;10]).
      entailer!. }
    { destruct Hnmp as [->|[Hp Hn6]]; [bad |].
      assert (Hn0 : nm <> nullval) by (intro E; subst; contradiction).
      specialize (Hnl Hn0).
      rewrite (vh_lend gv U (f :: cl :: map fst os) nm 6) by auto.
      sep_apply (et_node6 gv U nm (next_of nm U)). Intros s cp.
      forward. forward.
      forward.
      forward_call (Ews, cp, s, gv ___stderr_FILE, false, gv).
      { fputs_side. }
      forward.
      lits_get gv (gv ___stringlit_82) (bytes_of [40;41;10]).
      forward_call (Ers, gv ___stringlit_82, bytes_of [40;41;10], gv ___stderr_FILE, false, gv).
      { fputs_side. }
      lits_put gv (gv ___stringlit_82) (bytes_of [40;41;10]).
      et_mp.
      sep_apply (et_unlend gv U (f :: cl :: map fst os) nm 6 HU Hn6 Hnl).
      entailer!. }
    et_mp. sep_apply (et_unlend gv U (cl :: map fst os) f 3 HU H0 Hf).
    et_mp. sep_apply (et_unlend gv U (map fst os) cl 2 HU Hcl Hcl').
    et_mp. subst fr.
    change (map fst os) with ([] ++ map fst os).
    sep_apply (vh_vm_fold gv U [] js t stk frs gl st ini' os
      (conj Hfrs (conj H1 (conj Hfi (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
        (conj H11 (conj HU (conj H10 H13)))))))))))).
    forward.
    Exists (i - 1). entailer!.
    unfold vm_state. apply derives_refl. }
  clear dependent frs. clear dependent gl. clear dependent st. clear dependent os.
  unfold vm_state. Intros frs gl st ini' os. repeat flatten_sepcon_in_SEP.
  match goal with H : Forall (fun q => ~ In q (map fst os)) L |- _ => rename H into HosL end.
  assert (HU : U_ok U) by assumption.
  vm_unf. repeat flatten_sepcon_in_SEP.
  forward_call gv.
  sep_apply (vh_close_all gv U L os (head_ptr os) HU HosL).
  sep_apply (et_reset gv U L stk frs gl st ini'); auto.
  unfold vmw, stdio. entailer!.
Qed.

(* ---------- concatenate ---------- *)

Definition sview (sh : share) (o : val) (s : list byte) (c : val) : mpred :=
  field_at sh tString (DOT _length) (vint (Zlength s)) o *
  field_at sh tString (DOT _chars) c o *
  data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) c.

Definition lsh' := fst (slice.cleave Ews).
Definition rsh' := snd (slice.cleave Ews).

Lemma lr_join : sepalg.join lsh' rsh' Ews.
Proof. apply slice.cleave_join. Qed.
Lemma lsh'_readable : readable_share lsh'.
Proof. apply slice.cleave_readable1. auto. Qed.
Lemma rsh'_readable : readable_share rsh'.
Proof. apply slice.cleave_readable2. auto. Qed.

Lemma sview_split : forall o s c, sview Ews o s c = sview lsh' o s c * sview rsh' o s c.
Proof.
  intros. unfold sview.
  rewrite <- (field_at_share_join lsh' rsh' Ews tString (DOT _length)) by apply lr_join.
  rewrite <- (field_at_share_join lsh' rsh' Ews tString (DOT _chars)) by apply lr_join.
  rewrite <- (data_at_share_join lsh' rsh' Ews) by apply lr_join.
  apply pred_ext; cancel.
Qed.

Lemma node6_view : forall gv U o nx,
  node gv U o 6 nx |-- EX s : list byte, EX c : val,
    !! (~ In Byte.zero s /\ Zlength s < Int.max_signed) &&
    (sview Ews o s c * (sview Ews o s c -* node gv U o 6 nx)).
Proof.
  intros. unfold node at 1. cbn [obj_body]. Intros s c h.
  Exists s c. unfold sview. entailer!.
  rewrite <- wand_sepcon_adjoint. unfold node. cbn [obj_body].
  Exists s c h. entailer!.
Qed.

(* views of the two strings, which may be one object (then shared half
   and half) *)
Lemma str2 : forall gv U LL oa ob, U_ok U -> In (oa, 6) U -> In (ob, 6) U ->
  ~ In oa LL -> ~ In ob LL ->
  objlist_l gv U LL U |-- EX sha : share, EX shb : share, EX sa : list byte, EX ca : val,
    EX sb : list byte, EX cb : val,
    !! (readable_share sha /\ readable_share shb /\ ~ In Byte.zero sa /\ ~ In Byte.zero sb /\
        Zlength sa < Int.max_signed /\ Zlength sb < Int.max_signed) &&
    (sview sha oa sa ca * sview shb ob sb cb *
     (sview sha oa sa ca * sview shb ob sb cb -* objlist_l gv U LL U)).
Proof.
  intros gv U LL oa ob HU Ha Hb HLa HLb.
  destruct (Val.eq oa ob) as [E|E].
  - subst ob.
    rewrite (vh_lend gv U LL oa 6) by auto.
    sep_apply (node6_view gv U oa (next_of oa U)). Intros s c.
    Exists lsh' rsh' s c s c.
    rewrite (sview_split oa s c).
    apply andp_right.
    { apply prop_right. split; [apply lsh'_readable | split; [apply rsh'_readable | tauto]]. }
    cancel.
    rewrite <- wand_sepcon_adjoint.
    rewrite <- (sview_split oa s c).
    sep_apply (modus_ponens_wand (sview Ews oa s c) (node gv U oa 6 (next_of oa U))).
    cancel.
  - rewrite (vh_lend gv U LL oa 6) by auto.
    rewrite (vh_lend gv U (oa :: LL) ob 6) by first [solve [auto] | (intros [X|X]; [congruence | contradiction])].
    sep_apply (node6_view gv U oa (next_of oa U)). Intros sa ca.
    sep_apply (node6_view gv U ob (next_of ob U)). Intros sb cb.
    Exists Ews Ews sa ca sb cb.
    apply andp_right; [apply prop_right; repeat split; auto |].
    cancel.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (sview Ews oa sa ca) (node gv U oa 6 (next_of oa U))).
    sep_apply (modus_ponens_wand (sview Ews ob sb cb) (node gv U ob 6 (next_of ob U))).
    cancel.
Qed.

Lemma cs_src : forall sh s c,
  data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) c =
  data_at sh (tarray tschar (Zlength s)) (map Vbyte s) c *
  data_at sh (tarray tschar 1) [Vbyte Byte.zero]
    (field_address0 (tarray tschar (Zlength s + 1)) (SUB (Zlength s)) c).
Proof.
  intros. rewrite map_app.
  rewrite (split2_data_at_Tarray_app (Zlength s) (Zlength s + 1)) by (rewrite ?Zlength_map; list_solve).
  replace (Zlength s + 1 - Zlength s) with 1 by lia. reflexivity.
Qed.

Lemma cc_fa : forall n i q, 0 <= i <= n -> field_compatible (tarray tschar n) [] q ->
  field_address0 (Tarray tschar n noattr) (SUB i) q = offset_val i q.
Proof.
  intros. rewrite field_address0_offset.
  - simpl nested_field_offset. f_equal. simpl. lia.
  - apply field_compatible0_cons. split; [simpl; lia | first [exact H0 | apply field_compatible_field_compatible0; auto]].
Qed.

Lemma cc_dst : forall la lb q, 0 <= la -> 0 <= lb ->
  data_at Ews (tarray tschar (la + lb + 1)) (Zrepeat Vundef (la + lb + 1)) q |--
  data_at_ Ews (tarray tschar la) q * data_at_ Ews (tarray tschar lb) (offset_val la q) *
  data_at_ Ews (tarray tschar 1) (offset_val (la + lb) q).
Proof.
  intros.
  assert_PROP (field_compatible (tarray tschar (la + lb + 1)) [] q) as FC by entailer!.
  rewrite (split3_data_at_Tarray_tschar Ews (la + lb + 1) la (la + lb)) by (try lia; list_solve).
  rewrite !cc_fa by (auto; lia).
  rewrite !data_at__tarray.
  replace (la + lb - la) with lb by lia. replace (la + lb + 1 - (la + lb)) with 1 by lia.
  replace (sublist 0 la (Zrepeat Vundef (la + lb + 1))) with (Zrepeat (default_val tschar) la) by list_solve.
  replace (sublist la (la + lb) (Zrepeat Vundef (la + lb + 1))) with (Zrepeat (default_val tschar) lb) by list_solve.
  replace (sublist (la + lb) (la + lb + 1) (Zrepeat Vundef (la + lb + 1))) with (Zrepeat (default_val tschar) 1) by list_solve.
  cancel.
Qed.

Lemma cc_join : forall la lb q sa sb, Zlength sa = la -> Zlength sb = lb ->
  field_compatible (tarray tschar (la + lb + 1)) [] q ->
  data_at Ews (tarray tschar la) (map Vbyte sa) q *
  data_at Ews (tarray tschar lb) (map Vbyte sb) (offset_val la q) *
  data_at_ Ews (tarray tschar 1) (offset_val (la + lb) q) |--
  data_at Ews (tarray tschar (la + lb + 1)) (map Vbyte sa ++ map Vbyte sb ++ [Vundef]) q.
Proof.
  intros. pose proof (Zlength_nonneg sa). pose proof (Zlength_nonneg sb).
  rewrite (split3_data_at_Tarray_tschar Ews (la + lb + 1) la (la + lb)) by (try lia; list_solve).
  rewrite !cc_fa by (auto; lia).
  rewrite !data_at__tarray.
  replace (la + lb - la) with lb by lia. replace (la + lb + 1 - (la + lb)) with 1 by lia.
  replace (sublist 0 la (map Vbyte sa ++ map Vbyte sb ++ [Vundef])) with (map Vbyte sa) by list_solve.
  replace (sublist la (la + lb) (map Vbyte sa ++ map Vbyte sb ++ [Vundef])) with (map Vbyte sb) by list_solve.
  replace (sublist (la + lb) (la + lb + 1) (map Vbyte sa ++ map Vbyte sb ++ [Vundef])) with (Zrepeat (default_val tschar) 1) by list_solve.
  cancel.
Qed.

Local Ltac cc_mp := match goal with |- context [SEPx ?R] =>
  match R with context [(?P -* ?Q) :: _] => sep_apply (modus_ponens_wand P Q) end end.

Lemma body_concatenate : semax_body Vprog Gprog f_concatenate concatenate_spec.
Proof.
  start_function.
  unfold vmw, vm_state. Intros frs gl st ini os. repeat flatten_sepcon_in_SEP.
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos.
  { sep_apply (vh_open_kinds gv U os (head_ptr os)). entailer!. }
  assert_PROP (field_compatible tVM (DOT _stack) (gv _vm)) as FCs.
  { entailer!. }
  assert (HU : U_ok U) by auto.
  assert (Hst : forall j, isptr (stack_slot gv j)).
  { intro j. unfold stack_slot. apply isptr_offset_val'. apply field_address_isptr; auto. }
  vm_unf. repeat flatten_sepcon_in_SEP.
  match goal with H : obj_val U 6 (Znth (t - 1) stk) |- _ => destruct H as [b1 [n1 [ob [E1 Hb]]]] end.
  match goal with H : obj_val U 6 (Znth (t - 2) stk) |- _ => destruct H as [b2 [n2 [oa [E2 Ha]]]] end.
  assert (Hl : Zlength stk = 16384) by auto.
  forward_call (gv, 0, stack_slot gv t).
  replace (offset_val (- (1 + 0) * sizeof tValue) (stack_slot gv t)) with (stack_slot gv (t - 1))
    by (unfold stack_slot; rewrite offset_offset_val; f_equal; simpl; lia).
  sep_apply (vh_stack_focus gv stk (t - 1) ltac:(lia) Hl). repeat flatten_sepcon_in_SEP.
  assert (Hobp : isptr ob) by (eapply vh_U_ptr; eauto).
  assert (Hoap : isptr oa) by (eapply vh_U_ptr; eauto).
  assert (Ek1 : snd (snd (snd (Znth (t - 1) stk))) = ob) by (rewrite E1; reflexivity).
  assert (Et1 : fst (Znth (t - 1) stk) = vint 3) by (rewrite E1; reflexivity).
  forward.
  sep_apply (vh_stack_unfocus gv stk (t - 1) (Znth (t - 1) stk)).
  rewrite upd_Znth_triv by (auto; lia).
  match goal with |- context [temp _t'15 ?x] => replace x with ob by (rewrite E1; reflexivity) end.
  forward.
  forward_call (gv, 1, stack_slot gv t).
  replace (offset_val (- (1 + 1) * sizeof tValue) (stack_slot gv t)) with (stack_slot gv (t - 2))
    by (unfold stack_slot; rewrite offset_offset_val; f_equal; simpl; lia).
  sep_apply (vh_stack_focus gv stk (t - 2) ltac:(lia) Hl). repeat flatten_sepcon_in_SEP.
  assert (Ek2 : snd (snd (snd (Znth (t - 2) stk))) = oa) by (rewrite E2; reflexivity).
  assert (Et2 : fst (Znth (t - 2) stk) = vint 3) by (rewrite E2; reflexivity).
  forward.
  sep_apply (vh_stack_unfocus gv stk (t - 2) (Znth (t - 2) stk)).
  rewrite upd_Znth_triv by (auto; lia).
  match goal with |- context [temp _t'14 ?x] => replace x with oa by (rewrite E2; reflexivity) end.
  forward.
  clear Ek1 Ek2 Et1 Et2.
  match goal with H : Forall (fun j => j <= t - 2) js |- _ => rename H into Hjt end.
  match goal with H : Forall (fun j => 0 <= j <= t) js |- _ => rename H into Hj0 end.
  assert (Hjs2 : Forall (fun j => 0 <= j <= t - 2) js).
  { rewrite Forall_forall in *. intros j Hj. specialize (Hjt j Hj). specialize (Hj0 j Hj). lia. }
  assert (Hna : ~ In oa ([] ++ map fst os)) by (eapply vh_not_lent with (k := 6); eauto; try lia; auto).
  assert (Hnb : ~ In ob ([] ++ map fst os)) by (eapply vh_not_lent with (k := 6); eauto; try lia; auto).
  sep_apply (str2 gv U ([] ++ map fst os) oa ob HU Ha Hb Hna Hnb).
  Intros sha shb sa ca sb cb.
  unfold sview. Intros.
  forward. forward.
  forward_if.
  { cc_mp.
    sep_apply (vh_vm_fold gv U [] js t stk frs gl st ini os
      (conj H3 (conj H4 (conj H5 (conj H6 (conj Hj0 (conj H8 (conj H9 (conj H10
        (conj H11 (conj H12 (conj H13 H14)))))))))))).
    forward_call (gv, U, @nil val, js, t, stk, gv ___stringlit_93,
      bytes_of [83;116;114;105;110;103;32;116;111;111;32;108;111;110;103;46]).
    { unfold vmw. entailer!. all: try (exists ___stringlit_93; split; [simpl; tauto | auto]). }
    { split; [exists ___stringlit_93; split; [simpl; tauto | auto] | right; reflexivity]. }
    forward.
    Exists false U stk. entailer!. exists []. reflexivity. }
  forward. forward. forward.
  destruct H15 as [Hla Hlb].
  pose proof (Zlength_nonneg sa). pose proof (Zlength_nonneg sb).
  forward_call (existT (fun t => list (reptype t)) tschar (@nil val), nullval, 0,
                Zlength sa + Zlength sb + 1, 0, gv).
  { entailer!. }
  { simpl. rep_lia. }
  Intros q.
  match goal with Hq : context [zeq (Zlength sa + Zlength sb + 1) 0] |- _ => rewrite if_false in Hq by lia end.
  rewrite if_false by lia.
  cbn [projT1 projT2].
  rewrite Z.min_l by lia.
  replace (sublist 0 0 [] ++ Zrepeat (default_val tschar) (Zlength sa + Zlength sb + 1 - 0))
    with (Zrepeat Vundef (Zlength sa + Zlength sb + 1)) by (rewrite Z.sub_0_r; reflexivity).
  assert_PROP (field_compatible (tarray tschar (Zlength sa + Zlength sb + 1)) [] q) as FCq by entailer!.
  sep_apply (cc_dst (Zlength sa) (Zlength sb) q ltac:(lia) ltac:(lia)).
  rewrite (cs_src sha sa ca). rewrite (cs_src shb sb cb).
  Intros.
  forward. forward.
  forward_call (Ews, sha, q, ca, Zlength sa, sa).
  forward. forward. forward.
  forward_call (Ews, shb, offset_val (Zlength sa) q, cb, Zlength sb, sb).
  sep_apply (cc_join (Zlength sa) (Zlength sb) q sa sb eq_refl eq_refl FCq).
  forward.
  replace (upd_Znth (Zlength sa + Zlength sb) (map Vbyte sa ++ map Vbyte sb ++ [Vundef]) (vint 0))
    with (map Vbyte ((sa ++ sb) ++ [Byte.zero]))
    by (change (vint 0) with (Vbyte Byte.zero); rewrite !map_app; list_solve).
  replace (Zlength sa + Zlength sb + 1) with (Zlength (sa ++ sb) + 1) by (rewrite Zlength_app; lia).
  cc_mp.
  sep_apply (vh_vm_fold gv U [] js t stk frs gl st ini os
    (conj H3 (conj H4 (conj H5 (conj H6 (conj Hj0 (conj H8 (conj H9 (conj H10
      (conj H11 (conj H12 (conj H13 H14)))))))))))).
  forward_call (gv, U, @nil val, js, t, stk, q, sa ++ sb).
  { entailer!. rewrite Zlength_app. reflexivity. }
  { unfold vmw. cancel. }
  { split; [rewrite in_app_iff; tauto | split; [rewrite Zlength_app; rep_lia | right; reflexivity]]. }
  Intros vret. destruct vret as [[U' r] stk']. simpl fst in *. simpl snd in *.
  assert_PROP (U_ok U' /\ Zlength stk' = 16384) as HU'.
  { sep_apply (vh_vmw_U gv U' [] js t stk'). entailer!. }
  destruct HU' as [HU' Hl'].
  sep_apply (vmw_top gv U' [] js t stk' (t - 2) ltac:(lia) Hjs2). Intros.
  forward_call (gv, stack_slot gv t).
  replace (offset_val (- sizeof tValue) (stack_slot gv t)) with (stack_slot gv (t - 1))
    by (unfold stack_slot; rewrite offset_offset_val; f_equal; simpl; lia).
  pose proof (Hst (t - 1)) as Hst1.
  forward_call (gv, stack_slot gv (t - 1)).
  replace (offset_val (- sizeof tValue) (stack_slot gv (t - 1))) with (stack_slot gv (t - 2))
    by (unfold stack_slot; rewrite offset_offset_val; f_equal; simpl; lia).
  cc_mp.
  assert (Hr : isptr r) by (eapply vh_U_ptr; eauto).
  rewrite data_at__Tsh_split. Intros.
  forward_call (v_value, 3, false, Float.of_int (Int.repr 0), r).
  set (V := (vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), r)))).
  sep_apply (push_res_cell gv U' Ews v_value V).
  ni_pre.
  forward_call (gv, U', @nil val, js, t - 2, stk', v_value, Ews, V, @None Z, @None (val * Z), @nil val, false).
  { refine (conj (value_in_obj U' r 6 H20 Hr) (conj _ (conj _ _))).
    - right; reflexivity.
    - apply push_src_cell.
    - apply push_frame_same. }
  Intros. ni_post.
  sep_apply (push_res_cell' gv U' Ews v_value V).
  sep_apply (data_at_data_at_ Ews tValue V v_value).
  sep_apply (data_at__Tsh_join tValue v_value).
  forward.
  Exists true U' (upd_Znth (t - 2) stk' V).
  replace (t - 2 + 1) with (t - 1) by lia.
  entailer!.
Qed.

(* ---------- not proved ---------- *)

(* run: not proved (the interpreter loop, about 37 opcode cases).  The
   earlier blocker, push of a closed upvalue's closed field, is lifted by
   the owner-approved push_src (2026-12-11); no spec change is known to be
   needed, the proof was not reached within this run's budget. *)
Lemma body_run : semax_body Vprog Gprog f_run run_spec.
Proof. Admitted.

(* ---------- clox_main ---------- *)

Require Import Stdlib.Sorting.Mergesort Stdlib.Structures.Orders.

(* folds *)

Lemma fold_filter {A} (f : A -> mpred) (p : A -> bool) (l : list A) :
  fold_right sepcon emp (map f l) =
  fold_right sepcon emp (map f (filter p l)) *
  fold_right sepcon emp (map f (filter (fun x => negb (p x)) l)).
Proof.
  induction l as [|a l IH]; simpl; [rewrite sepcon_emp; auto|].
  destruct (p a); simpl; rewrite IH; apply pred_ext; cancel.
Qed.

Lemma fold_perm {A} (f : A -> mpred) (l1 l2 : list A) :
  Permutation l1 l2 -> fold_right sepcon emp (map f l1) = fold_right sepcon emp (map f l2).
Proof.
  induction 1; simpl; auto.
  - rewrite IHPermutation; auto.
  - apply pred_ext; cancel.
  - congruence.
Qed.

(* string literals *)

Definition xs_of (v : globvar type) : list int :=
  map (fun d => match d with Init_int8 i => i | _ => Int.zero end) (gvar_init v).

Definition lit_bytes (v : globvar type) : list byte :=
  map init_data2byte (sublist 0 (Zlength (gvar_init v) - 1) (gvar_init v)).

Definition lit_cond (v : globvar type) : Prop :=
  gvar_init v = map Init_int8 (xs_of v) /\ gvar_volatile v = false /\ gvar_readonly v = true /\
  forallb (fun a => Int.unsigned a <=? Byte.max_unsigned) (xs_of v) = true /\
  map Vint (xs_of v) = map Vubyte (lit_bytes v ++ [Byte.zero]) /\
  0 < Zlength (gvar_init v) < Ptrofs.modulus /\
  Znth (Zlength (gvar_init v) - 1) (gvar_init v) = Init_int8 Int.zero /\
  forallb ok_initbyte (sublist 0 (Zlength (gvar_init v) - 1) (gvar_init v)) = true /\
  gvar_info v = tarray tschar (Zlength (gvar_init v)).

Lemma lit_fwd1 : forall gv i v, headptr (gv i) -> lit_cond v ->
  globvar2pred gv (i, v) |-- cstring Ers (lit_bytes v) (gv i).
Proof.
  intros gv i v H (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  eapply derives_trans; [apply (globvar2pred_cstring gv i v H H6 H7 H2 H8 H9)|].
  rewrite H3. apply derives_refl.
Qed.

Lemma tuchar_back : forall sh gv xs b i,
  Forall (fun a => Int.unsigned a <= Byte.max_unsigned) xs ->
  data_at sh (tarray tuchar (Zlength xs)) (map Vint xs) (Vptr b i) |--
  init_data_list2pred gv (map Init_int8 xs) sh (Vptr b i).
Proof.
  intros sh gv xs. induction xs as [|a xs IH]; intros b i HF.
  - simpl. rewrite data_at_zero_array_eq by (try reflexivity; auto). entailer!.
  - inversion HF as [|? ? Ha HF']; subst.
    assert_PROP (field_compatible (tarray tuchar (Zlength (a :: xs))) [] (Vptr b i)) as FC by entailer!.
    simpl map. simpl init_data_list2pred.
    rewrite (split2_data_at_Tarray_app 1 (Zlength (a :: xs)) sh tuchar [Vint a] (map Vint xs))
      by (rewrite ?Zlength_cons, ?Zlength_map; list_solve).
    apply sepcon_derives.
    + rewrite (data_at_singleton_array_eq sh tuchar (Vint a)) by reflexivity.
      unfold init_data2pred.
      rewrite zero_ext_inrange by (simpl; rep_lia).
      assert_PROP (field_compatible tuchar [] (Vptr b i)) as FC1 by entailer!.
      rewrite (mapsto_data_at' sh tuchar (Vint a) (Vint a)) by (auto; apply JMeq_refl).
      apply derives_refl.
    + rewrite Zlength_cons. replace (Z.succ (Zlength xs) - 1) with (Zlength xs) by lia.
      rewrite field_address0_offset.
      2:{ destruct FC as (A & B & C & D & E). rewrite Zlength_cons in *.
          pose proof (Zlength_nonneg xs).
          repeat split; auto; simpl; lia. }
      simpl offset_val. simpl. replace (0 + 1 * 1) with 1 by lia.
      apply IH; auto.
Qed.

Lemma lit_bwd1 : forall gv i v, isptr (gv i) -> lit_cond v ->
  cstring Ers (lit_bytes v) (gv i) |-- globvar2pred gv (i, v).
Proof.
  intros gv i v Hp (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  unfold globvar2pred. simpl fst; simpl snd. rewrite H2, H3. simpl readonly2share.
  rewrite H1.
  unfold cstring. Intros.
  rewrite data_at_tarray_tschar_tuchar. rewrite <- H5.
  assert (Zlength (lit_bytes v) + 1 = Zlength (xs_of v)).
  { apply (f_equal (@Zlength val)) in H5. rewrite !Zlength_map, Zlength_app in H5.
    rewrite Zlength_cons, Zlength_nil in H5. lia. }
  rewrite H0.
  destruct (gv i); try contradiction.
  apply tuchar_back.
  rewrite forallb_forall in H4. apply Forall_forall. intros x Hx. specialize (H4 x Hx).
  apply Z.leb_le in H4. auto.
Qed.

(* the parse rules *)

Notation ParseFnT := (Tfunction (tbool :: nil) tvoid cc_default).

Definition pinit (o : option ident) : init_data :=
  match o with None => Init_int64 (Int64.repr 0) | Some f => Init_addrof f (Ptrofs.repr 0) end.
Definition pval (gv : globals) (o : option ident) : val :=
  match o with None => nullval | Some f => gv f end.
Definition rule_init (r : option ident * (option ident * Z)) : list init_data :=
  [pinit (fst r); pinit (fst (snd r)); Init_int32 (Int.repr (snd (snd r))); Init_space 4].
Definition rule_val (gv : globals) (r : option ident * (option ident * Z)) : reptype tRule :=
  (pval gv (fst r), (pval gv (fst (snd r)), vint (snd (snd r)))).
Definition rule_hp (gv : globals) (r : option ident * (option ident * Z)) : Prop :=
  (forall f, fst r = Some f -> headptr (gv f)) /\ (forall f, fst (snd r) = Some f -> headptr (gv f)).

Lemma init_app : forall gv l1 l2 sh a,
  init_data_list2pred gv (l1 ++ l2) sh a =
  init_data_list2pred gv l1 sh a * init_data_list2pred gv l2 sh (offset_val (init_data_list_size l1) a).
Proof.
  intros gv l1. induction l1 as [|d l1 IH]; intros l2 sh a; simpl.
  - rewrite emp_sepcon. destruct a; auto; simpl.
    all: try (unfold init_data_list2pred; destruct l2; auto).
    rewrite Ptrofs.add_zero. auto.
  - rewrite IH, offset_offset_val, sepcon_assoc. reflexivity.
Qed.

Lemma ptr_mapsto_change : forall sh p v,
  mapsto sh (Tpointer Tvoid noattr) p v = mapsto sh (tptr ParseFnT) p v.
Proof. intros. unfold mapsto, tc_val'. simpl. reflexivity. Qed.

Lemma ptr_mapsto_file : forall sh p v,
  mapsto sh (Tpointer Tvoid noattr) p v = mapsto sh FILEp p v.
Proof. intros. unfold mapsto, tc_val'. simpl. reflexivity. Qed.

Lemma pinit_mapsto : forall gv o a, (forall f, o = Some f -> headptr (gv f)) ->
  init_data2pred gv (pinit o) Ews a = mapsto Ews (tptr ParseFnT) a (pval gv o).
Proof.
  intros gv [f|] a H.
  - simpl. destruct (H f eq_refl) as [b E]. rewrite E. rewrite Ptrofs.add_zero.
    apply ptr_mapsto_change.
  - change (pval gv None) with nullval.
    change (init_data2pred gv (pinit None) Ews a) with
      (mapsto Ews (Tlong Unsigned noattr) a (Vlong (Int64.repr 0))).
    transitivity (mapsto Ews size_t a nullval); [reflexivity |].
    symmetry. apply mapsto_size_t_tptr_nullval.
Qed.

Lemma rule1 : forall gv r a, rule_hp gv r -> field_compatible tRule [] a ->
  init_data_list2pred gv (rule_init r) Ews a |-- data_at Ews tRule (rule_val gv r) a.
Proof.
  intros gv [p [i pr]] a [Hp Hi] FC. simpl in Hp, Hi.
  unfold rule_init, rule_val. simpl fst; simpl snd.
  unfold_data_at (data_at _ _ _ a).
  rewrite <- (mapsto_field_at Ews tRule (DOT _prefix) (pval gv p) _ a)
    by (auto with field_compatible; try reflexivity; apply JMeq_refl).
  rewrite <- (mapsto_field_at Ews tRule (DOT _infix) (pval gv i) _ a)
    by (auto with field_compatible; try reflexivity; apply JMeq_refl).
  rewrite <- (mapsto_field_at Ews tRule (DOT _precedence) (vint pr) _ a)
    by (auto with field_compatible; try reflexivity; apply JMeq_refl).
  simpl nested_field_type.
  rewrite !field_address_offset by auto with field_compatible.
  simpl nested_field_offset.
  unfold init_data_list2pred.
  rewrite !pinit_mapsto by auto.
  destruct p, i; simpl init_data_size; unfold init_data2pred;
  rewrite ?offset_offset_val; simpl Z.add;
  rewrite isptr_offset_val_zero by auto with field_compatible;
  rewrite ?mapsto_tuint_tint;
  rewrite sepcon_emp; cancel;
  unfold spacer; simpl; unfold at_offset;
  apply mapsto_zeros_memory_block; auto.
Qed.

Definition RS : list (option ident * (option ident * Z)) :=
  [(Some _grouping, (Some _call_, 9));
   (None, (None, 0)); (None, (None, 0)); (None, (None, 0)); (None, (None, 0));
   (None, (Some _dot, 9));
   (Some _unary, (Some _binary, 6));
   (None, (Some _binary, 6));
   (None, (None, 0));
   (None, (Some _binary, 7));
   (None, (Some _binary, 7));
   (Some _unary, (None, 0));
   (None, (Some _binary, 4));
   (None, (None, 0));
   (None, (Some _binary, 4));
   (None, (Some _binary, 5)); (None, (Some _binary, 5)); (None, (Some _binary, 5)); (None, (Some _binary, 5));
   (Some _variable, (None, 0));
   (Some _string, (None, 0));
   (Some _number, (None, 0));
   (None, (Some _and_, 3));
   (None, (None, 0)); (None, (None, 0));
   (Some _literal, (None, 0));
   (None, (None, 0)); (None, (None, 0)); (None, (None, 0));
   (Some _literal, (None, 0));
   (None, (Some _or_, 2));
   (None, (None, 0)); (None, (None, 0));
   (Some _super_, (None, 0));
   (Some _this_, (None, 0));
   (Some _literal, (None, 0));
   (None, (None, 0)); (None, (None, 0)); (None, (None, 0)); (None, (None, 0))].

Lemma RS_init : gvar_init v_rules = flat_map rule_init RS.
Proof. reflexivity. Qed.

Lemma RS_val : forall gv, rules_init gv = map (rule_val gv) RS.
Proof. intros. reflexivity. Qed.

Lemma rules_fwd_gen : forall gv (rs : list (option ident * (option ident * Z))) p,
  Forall (rule_hp gv) rs ->
  field_compatible (tarray tRule (Zlength rs)) [] p ->
  init_data_list2pred gv (flat_map rule_init rs) Ews p |--
  data_at Ews (tarray tRule (Zlength rs)) (map (rule_val gv) rs) p.
Proof.
  intros gv rs. induction rs as [|r rs IH]; intros p HF FC.
  - simpl. rewrite data_at_zero_array_eq by (try reflexivity; auto). entailer!.
  - inversion HF as [|? ? Hr HF']; subst.
    pose proof (Zlength_nonneg rs) as Hn.
    rewrite Zlength_cons in FC |- *.
    change (flat_map rule_init (r :: rs)) with (rule_init r ++ flat_map rule_init rs).
    rewrite init_app.
    replace (init_data_list_size (rule_init r)) with 24
      by (destruct r as [[?|] [[?|] ?]]; reflexivity).
    change (map (rule_val gv) (r :: rs)) with ([rule_val gv r] ++ map (rule_val gv) rs).
    rewrite (split2_data_at_Tarray_app 1 (Z.succ (Zlength rs)) Ews tRule [rule_val gv r] (map (rule_val gv) rs))
      by (rewrite ?Zlength_cons, ?Zlength_map; list_solve).
    destruct (proj1 (field_compatible_Tarray_split tRule 1 (Z.succ (Zlength rs)) p ltac:(lia)) FC)
      as [FC1 FC2].
    apply sepcon_derives.
    + rewrite (data_at_singleton_array_eq Ews tRule (rule_val gv r)) by reflexivity.
      apply rule1; auto.
      destruct FC1 as (A & B & C & D & E).
      split; [auto|]. split; [reflexivity|]. split.
      { red. red in C. destruct p; try contradiction. simpl in C |- *. lia. }
      split; [| simpl; auto].
      red. red in D. destruct p; try contradiction.
      apply align_compatible_rec_Tarray_inv with (i := 0) in D; [|lia].
      rewrite Z.mul_0_r, Z.add_0_r in D. exact D.
    + replace (Z.succ (Zlength rs) - 1) with (Zlength rs) in FC2 |- * by lia.
      rewrite field_address0_offset in FC2 |- *.
      2,3: destruct FC as (A & B & C & D & E); repeat split; auto; simpl; lia.
      simpl nested_field_offset in FC2 |- *. replace (0 + 24 * 1) with 24 in FC2 |- * by lia.
      apply IH; auto.
Qed.

Lemma rules_fwd : forall gv, Forall (rule_hp gv) RS ->
  field_compatible (tarray tRule 40) [] (gv _rules) ->
  globvar2pred gv (_rules, v_rules) |-- data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules).
Proof.
  intros. unfold globvar2pred. simpl fst; simpl snd.
  change (gvar_volatile v_rules) with false. cbv iota.
  change (gvar_readonly v_rules) with false. simpl readonly2share.
  rewrite RS_init, RS_val.
  change 40 with (Zlength RS) in H0 |- *.
  apply rules_fwd_gen; auto.
Qed.

(* zero values *)

Lemma zv_value : zero_val tValue = (Vint Int.zero, (Vint Int.zero, (Vfloat Float.zero, nullval))).
Proof.
  rewrite zero_val_eq. apply JMeq_eq. eapply JMeq_trans; [apply fold_reptype_JMeq|].
  apply eq_JMeq. unfold struct_zero_val. simpl.
  change tbool with (Tint IBool Unsigned noattr). change tdouble with (Tfloat F64 noattr).
  rewrite zero_val_tint, zero_val_Tint, zero_val_Tfloat64, zero_val_tptr. reflexivity.
Qed.

Lemma zv_vm : fst (snd (snd (zero_val tVM))) = Zrepeat (zero_val tValue) 16384.
Proof.
  assert (E : zero_val tVM = struct_zero_val (co_members (get_co __839))).
  { rewrite zero_val_eq. apply JMeq_eq. eapply JMeq_trans; [apply fold_reptype_JMeq | apply JMeq_refl]. }
  rewrite E. unfold struct_zero_val. simpl.
  rewrite zero_val_tarray. reflexivity.
Qed.

Lemma zv_token : zero_val tToken = (Vint Int.zero, (nullval, (Vint Int.zero, Vint Int.zero))).
Proof.
  rewrite zero_val_eq. apply JMeq_eq. eapply JMeq_trans; [apply fold_reptype_JMeq|].
  apply eq_JMeq. unfold struct_zero_val. simpl.
  rewrite ?zero_val_tint, ?zero_val_tptr, ?zero_val_Tint. reflexivity.
Qed.

Lemma zv_parser : zero_val tParser = (zero_val tToken, (zero_val tToken, (Vint Int.zero, Vint Int.zero))).
Proof.
  rewrite zero_val_eq. apply JMeq_eq. eapply JMeq_trans; [apply fold_reptype_JMeq|].
  apply eq_JMeq. unfold struct_zero_val. simpl.
  change tbool with (Tint IBool Unsigned noattr).
  rewrite ?zero_val_Tint. reflexivity.
Qed.

Lemma zv_value_in : value_in [] (zero_val tValue).
Proof.
  rewrite zv_value. unfold value_in.
  split; [exists 0; split; [reflexivity | lia]|].
  split; [simpl; left; reflexivity|].
  split; [simpl; auto|].
  split; [simpl; auto|].
  intros E. apply (f_equal (fun v => match v with Vint i => Int.unsigned i | _ => 0 end)) in E.
  vm_compute in E. discriminate.
Qed.

Lemma zv_parser_ok : match zero_val tParser with (cur, (prev, (he, pm))) =>
  tok_typed cur /\ tok_typed prev /\ tc_val tbool he /\ tc_val tbool pm end.
Proof.
  rewrite zv_parser, zv_token. unfold tok_typed. simpl.
  repeat split; auto; left; reflexivity.
Qed.

(* the globals *)

Lemma hp_fc : forall t p, headptr p -> complete_legal_cosu_type t = true ->
  is_aligned cenv_cs ha_env_cs la_env_cs t 0 = true -> sizeof t < Ptrofs.modulus ->
  field_compatible t [] p.
Proof.
  intros. apply headptr_field_compatible; auto. apply I.
  apply la_env_cs_sound; auto.
Qed.

Lemma hp_of : forall gv l i, Forall (fun i => headptr (gv i)) l -> existsb (Pos.eqb i) l = true ->
  headptr (gv i).
Proof.
  intros. rewrite Forall_forall in H. apply existsb_exists in H0.
  destruct H0 as [x [Hx E]]. apply Pos.eqb_eq in E. subst. auto.
Qed.

Local Ltac hpx := match goal with Hh : Forall _ ?L |- headptr (?g ?x) =>
  exact (hp_of g L x Hh ltac:(vm_compute; reflexivity)) end.

Definition PV := prog_vars' global_definitions.
Lemma PV_eq : prog_vars prog = PV.
Proof. unfold prog_vars, prog. rewrite prog_defs_Clight_mkprogram. reflexivity. Qed.

Definition is_lit_id (i : ident) : bool := existsb (fun e => Pos.eqb (fst e) i) lit_table.
Definition LITV := filter (fun p => is_lit_id (fst p)) PV.
Definition RESTV := filter (fun p => negb (is_lit_id (fst p))) PV.
Definition HP_ids : list ident := map fst PV ++
  [_grouping; _call_; _dot; _unary; _binary; _variable; _string; _number; _and_;
   _literal; _or_; _super_; _this_].

Lemma LITV_def : LITV = filter (fun p => is_lit_id (fst p)) PV.
Proof. unfold LITV. reflexivity. Qed.
Lemma HP_ids_def : HP_ids = map fst PV ++
  [_grouping; _call_; _dot; _unary; _binary; _variable; _string; _number; _and_;
   _literal; _or_; _super_; _this_].
Proof. unfold HP_ids. reflexivity. Qed.

Lemma glob_split : forall gv, globvars2pred gv (prog_vars prog) =
  fold_right sepcon emp (map (globvar2pred gv) LITV) *
  fold_right sepcon emp (map (globvar2pred gv) RESTV).
Proof. intros. rewrite PV_eq. unfold globvars2pred, LITV, RESTV. apply fold_filter. Qed.

Lemma any_split : forall gv, globvars_any gv (prog_vars prog) =
  fold_right sepcon emp (map (globvar_any gv) LITV) *
  fold_right sepcon emp (map (globvar_any gv) RESTV).
Proof. intros. rewrite PV_eq. unfold globvars_any, LITV, RESTV. apply fold_filter. Qed.

Lemma RESTV_eq : RESTV = [(_parser, v_parser); (_current, v_current); (_currentClass, v_currentClass);
  (_rules, v_rules); (_scanner, v_scanner); (_vm, v_vm); (___stdin_FILE, v___stdin_FILE);
  (___stdout_FILE, v___stdout_FILE); (___stderr_FILE, v___stderr_FILE); (_stdin, v_stdin);
  (_stdout, v_stdout); (_stderr, v_stderr)].
Proof. vm_compute. reflexivity. Qed.

(* a boolean check of the literals (vm_compute on the Prop form blows up) *)
Definition is_i8 (d : init_data) : bool := match d with Init_int8 _ => true | _ => false end.
Definition zl_eqb (a b : list Z) : bool := if list_eq_dec Z.eq_dec a b then true else false.
Definition lit_condb (v : globvar type) : bool :=
  forallb is_i8 (gvar_init v) && negb (gvar_volatile v) && gvar_readonly v &&
  forallb (fun a => Int.unsigned a <=? Byte.max_unsigned) (xs_of v) &&
  zl_eqb (map Int.unsigned (xs_of v)) (map Byte.unsigned (lit_bytes v ++ [Byte.zero])) &&
  (0 <? Zlength (gvar_init v)) && (Zlength (gvar_init v) <? Ptrofs.modulus) &&
  match Znth (Zlength (gvar_init v) - 1) (gvar_init v) with
  | Init_int8 i => Int.eq i Int.zero | _ => false end &&
  forallb ok_initbyte (sublist 0 (Zlength (gvar_init v) - 1) (gvar_init v)) &&
  eqb_type (gvar_info v) (tarray tschar (Zlength (gvar_init v))).

Lemma i8_map : forall l, forallb is_i8 l = true ->
  l = map Init_int8 (map (fun d => match d with Init_int8 i => i | _ => Int.zero end) l).
Proof.
  induction l as [|d l IH]; simpl; intros H; auto.
  apply andb_prop in H. destruct H as [H1 H2].
  destruct d; try discriminate. simpl. f_equal. auto.
Qed.

Lemma vint_map : forall xs bs, map Int.unsigned xs = map Byte.unsigned bs -> map Vint xs = map Vubyte bs.
Proof.
  induction xs as [|x xs IH]; intros [|b bs] H; simpl in H; try discriminate; auto.
  inversion H. simpl. f_equal; auto.
  unfold Vubyte. f_equal. rewrite <- H1. symmetry. apply Int.repr_unsigned.
Qed.

Lemma lit_condb_ok : forall v, lit_condb v = true -> lit_cond v.
Proof.
  intros v H. unfold lit_condb in H.
  repeat match type of H with
  | andb _ _ = true => apply andb_prop in H; destruct H as [H ?]
  end.
  rename H into A1.
  unfold lit_cond.
  repeat match goal with Hx : (_ <? _) = true |- _ => apply Z.ltb_lt in Hx end.
  split; [apply i8_map; auto|].
  split; [destruct (gvar_volatile v); simpl in *; congruence|].
  split; [auto|]. split; [auto|].
  split.
  { apply vint_map. match goal with Hx : zl_eqb _ _ = true |- _ =>
      unfold zl_eqb in Hx; destruct (list_eq_dec _ _ _); [auto | discriminate] end. }
  split; [lia|].
  split.
  { match goal with Hx : match Znth ?n ?l with _ => _ end = true |- _ =>
      destruct (Znth n l); try discriminate; apply Int.same_if_eq in Hx; subst; reflexivity end. }
  split; [auto|].
  match goal with Hx : eqb_type _ _ = true |- _ => apply eqb_type_true in Hx; auto end.
Qed.

Lemma LITV_cond : Forall (fun p => lit_cond (snd p)) LITV.
Proof.
  assert (H : forallb (fun p => lit_condb (snd p)) LITV = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. rewrite Forall_forall. intros. apply lit_condb_ok. auto.
Qed.

Lemma LITV_hp : forall gv, Forall (fun i => headptr (gv i)) HP_ids ->
  forall p, In p LITV -> headptr (gv (fst p)).
Proof.
  intros gv H p Hp. rewrite HP_ids_def in H. rewrite LITV_def in Hp. rewrite Forall_forall in H.
  apply filter_In in Hp. destruct Hp as [Hq _].
  apply H. apply in_or_app. left. apply in_map. exact Hq.
Qed.

(* lit_table is a permutation of the literal globals: sort both by key *)
Module KeyOrd <: Orders.TotalLeBool.
  Definition t := (ident * list byte)%type.
  Definition leb (a b : t) : bool := Pos.leb (fst a) (fst b).
  Theorem leb_total : forall a b, leb a b = true \/ leb b a = true.
  Proof.
    intros [a x] [b y]. unfold leb; simpl.
    destruct (Pos.leb a b) eqn:E; [left; reflexivity | right].
    apply Pos.leb_le. apply Pos.leb_gt in E. apply Pos.lt_le_incl. auto.
  Qed.
End KeyOrd.
Module KS := Sort KeyOrd.

Definition keyz (l : list (ident * list byte)) : list (positive * list Z) :=
  map (fun e => (fst e, map Byte.unsigned (snd e))) l.

Lemma bytes_inj : forall x y, map Byte.unsigned x = map Byte.unsigned y -> x = y.
Proof.
  induction x as [|a x IH]; intros [|b y] H; simpl in H; try discriminate; auto.
  inversion H. f_equal; auto.
  rewrite <- (Byte.repr_unsigned a), <- (Byte.repr_unsigned b). congruence.
Qed.

Lemma keyz_inj : forall a b, keyz a = keyz b -> a = b.
Proof.
  induction a as [|[i x] a IH]; intros [|[j y] b] H; simpl in H; try discriminate; auto.
  inversion H. f_equal; auto. f_equal; auto. apply bytes_inj; auto.
Qed.

Definition pz_dec (x y : positive * list Z) : {x = y} + {x <> y}.
Proof. decide equality; first [apply (list_eq_dec Z.eq_dec) | apply Pos.eq_dec]. Defined.

Definition kz_eqb (a b : list (positive * list Z)) : bool :=
  if list_eq_dec pz_dec a b then true else false.

Lemma kz_check : forall a b, kz_eqb (keyz a) (keyz b) = true -> keyz a = keyz b.
Proof. intros. unfold kz_eqb in H. destruct (list_eq_dec _ _ _); [auto | discriminate]. Qed.

Lemma lit_perm : Permutation lit_table (map (fun p => (fst p, lit_bytes (snd p))) LITV).
Proof.
  apply Permutation_trans with (KS.sort lit_table); [apply KS.Permuted_sort |].
  assert (E : KS.sort (map (fun p => (fst p, lit_bytes (snd p))) LITV) = KS.sort lit_table).
  { apply keyz_inj. apply kz_check. vm_compute; reflexivity. }
  rewrite <- E.
  apply Permutation_sym. apply KS.Permuted_sort.
Qed.

Lemma lits_eq : forall gv, lits gv = fold_right sepcon emp
  (map (fun e => cstring Ers (snd e) (gv (fst e))) (map (fun p => (fst p, lit_bytes (snd p))) LITV)).
Proof. intros. Local Transparent lits. unfold lits. apply fold_perm. apply lit_perm. Qed.
Local Opaque lits.

Lemma lits_fwd_gen : forall gv l, Forall (fun p => lit_cond (snd p)) l ->
  (forall p, In p l -> headptr (gv (fst p))) ->
  fold_right sepcon emp (map (globvar2pred gv) l) |--
  fold_right sepcon emp (map (fun e => cstring Ers (snd e) (gv (fst e)))
    (map (fun p => (fst p, lit_bytes (snd p))) l)).
Proof.
  intros gv l. induction l as [|[i v] l IH]; intros HF HH.
  - simpl. apply derives_refl.
  - inversion HF; subst. simpl. apply sepcon_derives.
    + apply lit_fwd1; auto. apply (HH (i, v)); left; auto.
    + apply IH; auto. intros; apply HH; right; auto.
Qed.

Lemma lits_bwd_gen : forall gv l, Forall (fun p => lit_cond (snd p)) l ->
  (forall p, In p l -> headptr (gv (fst p))) ->
  fold_right sepcon emp (map (fun e => cstring Ers (snd e) (gv (fst e)))
    (map (fun p => (fst p, lit_bytes (snd p))) l)) |--
  fold_right sepcon emp (map (globvar_any gv) l).
Proof.
  intros gv l. induction l as [|[i v] l IH]; intros HF HH.
  - simpl. apply derives_refl.
  - inversion HF as [|? ? Hc HF']; subst. simpl. apply sepcon_derives.
    + simpl in Hc. pose proof Hc as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      unfold globvar_any. simpl fst; simpl snd.
      destruct (gvar_init v) eqn:E.
      { rewrite Zlength_nil in H6. lia. }
      rewrite ?H3. apply lit_bwd1; auto.
      apply headptr_isptr. apply (HH (i, v)); left; auto.
    + apply IH; auto. intros; apply HH; right; auto.
Qed.

Lemma space_fwd : forall gv i v t, gvar_info v = t -> gvar_init v = [Init_space (sizeof t)] ->
  gvar_volatile v = false -> gvar_readonly v = false -> headptr (gv i) ->
  complete_legal_cosu_type t = true -> is_aligned cenv_cs ha_env_cs la_env_cs t 0 = true ->
  sizeof t < Ptrofs.modulus -> fully_nonvolatile (rank_type cenv_cs t) t = true ->
  globvar2pred gv (i, v) |-- data_at Ews t (zero_val t) (gv i).
Proof.
  intros. unfold globvar2pred. cbn [fst snd]. rewrite H1, H0, H2.
  simpl init_data_list2pred. rewrite sepcon_emp. simpl readonly2share.
  unfold init_data2pred.
  apply mapsto_zero_data_at_zero; auto. apply hp_fc; auto.
Qed.

Lemma null_fwd : forall gv i v t, gvar_init v = [Init_int64 (Int64.repr 0)] ->
  gvar_volatile v = false -> gvar_readonly v = false -> headptr (gv i) ->
  globvar2pred gv (i, v) |-- data_at Ews (tptr t) nullval (gv i).
Proof.
  intros. unfold globvar2pred. cbn [fst snd]. rewrite H0, H, H1.
  simpl init_data_list2pred. rewrite sepcon_emp. simpl readonly2share.
  change (init_data2pred gv (Init_int64 (Int64.repr 0)) Ews (gv i)) with
    (mapsto Ews (Tlong Unsigned noattr) (gv i) (Vlong (Int64.repr 0))).
  change (mapsto Ews (Tlong Unsigned noattr) (gv i) (Vlong (Int64.repr 0))) with
    (mapsto Ews size_t (gv i) nullval).
  rewrite <- (mapsto_size_t_tptr_nullval Ews (gv i) t).
  unfold tptr. rewrite (mapsto_data_at'' Ews (Tpointer t noattr) nullval nullval (gv i)); auto; try apply JMeq_refl.
Qed.

Lemma file_eq : forall gv i f v, gvar_init v = [Init_addrof f (Ptrofs.repr 0)] ->
  gvar_volatile v = false -> gvar_readonly v = true -> headptr (gv i) -> headptr (gv f) ->
  globvar2pred gv (i, v) = data_at Ers FILEp (gv f) (gv i).
Proof.
  intros. unfold globvar2pred. cbn [fst snd]. rewrite H0, H, H1.
  simpl init_data_list2pred. rewrite sepcon_emp. simpl readonly2share.
  destruct H3 as [b E]. unfold init_data2pred. rewrite E. rewrite Ptrofs.add_zero.
  rewrite ptr_mapsto_file.
  apply (mapsto_data_at'' Ers FILEp (Vptr b (Ptrofs.repr 0)) (Vptr b Ptrofs.zero) (gv i)); auto; try apply JMeq_refl.
Qed.

Lemma extern_emp : forall gv i v, gvar_init v = [] -> gvar_volatile v = false ->
  globvar2pred gv (i, v) = emp.
Proof. intros. unfold globvar2pred. cbn [fst snd]. rewrite H0, H. reflexivity. Qed.

Lemma RS_hp : forall gv, Forall (fun i => headptr (gv i)) HP_ids -> Forall (rule_hp gv) RS.
Proof.
  intros gv H. unfold RS.
  repeat (apply Forall_cons; [split; intros f E; simpl in E; try discriminate;
    inversion E; subst; hpx |]).
  apply Forall_nil.
Qed.

(* the globals at the start: the literals, the streams, the idle compiler
   state, and a zeroed VM *)
Lemma glob_fwd : forall gv, Forall (fun i => headptr (gv i)) HP_ids ->
  globvars2pred gv (prog_vars prog) |--
  lits gv * stdio gv * cidle gv * data_at Ews tVM (zero_val tVM) (gv _vm).
Proof.
  intros gv H.
  rewrite glob_split. rewrite lits_eq.
  sep_apply (lits_fwd_gen gv LITV LITV_cond (LITV_hp gv H)).
  rewrite RESTV_eq. cbn [map fold_right].
  rewrite (extern_emp gv ___stdin_FILE v___stdin_FILE) by reflexivity.
  rewrite (extern_emp gv ___stdout_FILE v___stdout_FILE) by reflexivity.
  rewrite (extern_emp gv ___stderr_FILE v___stderr_FILE) by reflexivity.
  rewrite (file_eq gv _stdin ___stdin_FILE v_stdin) by first [reflexivity | hpx].
  rewrite (file_eq gv _stdout ___stdout_FILE v_stdout) by first [reflexivity | hpx].
  rewrite (file_eq gv _stderr ___stderr_FILE v_stderr) by first [reflexivity | hpx].
  sep_apply (space_fwd gv _parser v_parser tParser); try first [reflexivity | hpx].
  sep_apply (space_fwd gv _scanner v_scanner tScanner); try first [reflexivity | hpx].
  sep_apply (space_fwd gv _vm v_vm tVM); try first [reflexivity | hpx].
  sep_apply (null_fwd gv _current v_current tCompiler); try first [reflexivity | hpx].
  sep_apply (null_fwd gv _currentClass v_currentClass tClassCompiler); try first [reflexivity | hpx].
  sep_apply (rules_fwd gv (RS_hp gv H)).
  { apply hp_fc; try reflexivity. hpx. }
  unfold stdio, cidle.
  Exists (zero_val tParser).
  sep_apply (data_at_data_at_ Ews tScanner (zero_val tScanner) (gv _scanner)).
  pose proof zv_parser_ok.
  entailer!.
Qed.

(* and back, at the end *)
Lemma glob_bwd : forall gv (v : reptype tVM), Forall (fun i => headptr (gv i)) HP_ids ->
  lits gv * stdio gv * cidle gv * data_at Ews tVM v (gv _vm) |--
  globvars_any gv (prog_vars prog).
Proof.
  intros gv v H.
  rewrite any_split. rewrite lits_eq.
  sep_apply (lits_bwd_gen gv LITV LITV_cond (LITV_hp gv H)).
  rewrite RESTV_eq. cbn [map fold_right].
  change (globvar_any gv (_parser, v_parser)) with (data_at_ Ews tParser (gv _parser)).
  change (globvar_any gv (_current, v_current)) with (data_at_ Ews (tptr tCompiler) (gv _current)).
  change (globvar_any gv (_currentClass, v_currentClass)) with (data_at_ Ews (tptr tClassCompiler) (gv _currentClass)).
  change (globvar_any gv (_rules, v_rules)) with (data_at_ Ews (tarray tRule 40) (gv _rules)).
  change (globvar_any gv (_scanner, v_scanner)) with (data_at_ Ews tScanner (gv _scanner)).
  change (globvar_any gv (_vm, v_vm)) with (data_at_ Ews tVM (gv _vm)).
  change (globvar_any gv (___stdin_FILE, v___stdin_FILE)) with emp.
  change (globvar_any gv (___stdout_FILE, v___stdout_FILE)) with emp.
  change (globvar_any gv (___stderr_FILE, v___stderr_FILE)) with emp.
  change (globvar_any gv (_stdin, v_stdin)) with (globvar2pred gv (_stdin, v_stdin)).
  change (globvar_any gv (_stdout, v_stdout)) with (globvar2pred gv (_stdout, v_stdout)).
  change (globvar_any gv (_stderr, v_stderr)) with (globvar2pred gv (_stderr, v_stderr)).
  rewrite (file_eq gv _stdin ___stdin_FILE v_stdin) by first [reflexivity | hpx].
  rewrite (file_eq gv _stdout ___stdout_FILE v_stdout) by first [reflexivity | hpx].
  rewrite (file_eq gv _stderr ___stderr_FILE v_stderr) by first [reflexivity | hpx].
  unfold stdio, cidle. Intros ps.
  sep_apply (data_at_data_at_ Ews tParser ps (gv _parser)).
  sep_apply (data_at_data_at_ Ews (tptr tCompiler) nullval (gv _current)).
  sep_apply (data_at_data_at_ Ews (tptr tClassCompiler) nullval (gv _currentClass)).
  sep_apply (data_at_data_at_ Ews (tarray tRule 40) (rules_init gv) (gv _rules)).
  sep_apply (data_at_data_at_ Ews tVM v (gv _vm)).
  cancel.
Qed.

Lemma args2 : forall args ptrs, Zlength args = 2 -> Zlength ptrs = 2 ->
  args_pred args ptrs = cstring Ews (Znth 0 args) (Znth 0 ptrs) * cstring Ews (Znth 1 args) (Znth 1 ptrs).
Proof.
  intros args ptrs Ha Hp.
  destruct args as [|a0 [|a1 [|a2 args]]]; try (rewrite Zlength_correct in Ha; simpl length in Ha; lia).
  destruct ptrs as [|p0 [|p1 [|p2 ptrs]]]; try (rewrite Zlength_correct in Hp; simpl length in Hp; lia).
  simpl. rewrite sepcon_emp. reflexivity.
Qed.

Lemma hp_all : forall Delta rho gv l, tc_environ Delta rho -> gvars_denote gv rho ->
  forallb (fun i => match Maps.PTree.get i (glob_types Delta) with Some _ => true | None => false end) l = true ->
  Forall (fun i => headptr (gv i)) l.
Proof.
  intros. rewrite Forall_forall. intros i Hi. rewrite forallb_forall in H1.
  specialize (H1 i Hi). destruct (Maps.PTree.get i (glob_types Delta)) eqn:E; try discriminate.
  eapply gvars_denote_HP; eauto.
Qed.

Lemma body_clox_main : semax_body Vprog Gprog f_clox_main clox_main_spec.
Proof.
  start_function.
  assert_PROP (Forall (fun i => headptr (gv i)) HP_ids) as HHP.
  { go_lowerx. apply prop_right. eapply hp_all; [eassumption | eassumption | vm_compute; reflexivity]. }
  sep_apply (glob_fwd gv HHP).
  repeat flatten_sepcon_in_SEP.
  forward_call (gv, zero_val tVM).
  { match goal with |- Zlength ?x = _ /\ _ =>
      replace x with (Zrepeat (zero_val tValue) 16384) by (symmetry; apply zv_vm) end.
    split.
    - rewrite Zlength_Zrepeat; lia.
    - unfold Zrepeat. apply Forall_repeat. apply zv_value_in. }
  Intros vret. destruct vret as [U stk]. simpl fst; simpl snd.
  forward_if (PROP () LOCAL (gvars gv; temp _argc (vint argc); temp _argv argv)
    SEP (EX U' : universe, EX t' : Z, EX stk' : list (reptype tValue), vmw gv U' [] [] t' stk';
         cidle gv;
         data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
         args_pred args ptrs)).
  - forward_call (gv, U).
    { unfold world. Exists 0 stk. unfold vmw. cancel. }
    unfold world_post, world. Intros U' t' stk'.
    entailer!. Exists U' t' stk'. cancel.
  - forward_if (PROP () LOCAL (gvars gv; temp _argc (vint argc); temp _argv argv)
      SEP (EX U' : universe, EX t' : Z, EX stk' : list (reptype tValue), vmw gv U' [] [] t' stk';
           cidle gv;
           data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
           args_pred args ptrs)).
    + rewrite (args2 args ptrs) by lia.
      Intros.
      assert_PROP (isptr (Znth 1 ptrs)) as Hp1 by entailer!.
      forward.
      { entailer!. rewrite app_Znth1 by lia. auto. }
      rewrite app_Znth1 by lia.
      forward_call (gv, U, Znth 1 ptrs, Ews, Znth 1 args).
      { unfold world. Exists 0 stk. cancel. }
      unfold world_post, world. Intros U' t' stk'.
      entailer!. Exists U' t' stk'. rewrite (args2 args ptrs) by lia. cancel.
    + unfold vmw, stdio. Intros. repeat flatten_sepcon_in_SEP.
      forward.
      lits_get gv (gv ___stringlit_107)
        (bytes_of [85;115;97;103;101;58;32;99;108;111;120;32;91;112;97;116;104;93;10]).
      forward_call (Ers, gv ___stringlit_107,
        bytes_of [85;115;97;103;101;58;32;99;108;111;120;32;91;112;97;116;104;93;10],
        gv ___stderr_FILE, false, gv).
      { fputs_side. }
      forward_call 64.
      all: try contradiction.
  - Intros U' t' stk'.
    forward_call (gv, U', @nil Z, t', stk').
    Intros v.
    forward.
    Exists (Int.repr 0).
    entailer!.
    sep_apply (glob_bwd gv v HHP).
    cancel.
Qed.
