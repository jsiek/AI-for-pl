(* body_run, OP_CLOSURE *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
Require Import Clox.run_up Clox.run_name Clox.run_c31a.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Ltac rq := unfold run_Q, run_R; cbn [l_value l_instruction l_constant l_slot l_slot__1 l_name l_name__1
  l_name__2 l_upvalue l_upvalue__1 l_name__3 l_name__4 l_name__5 l_offset l_offset__1 l_offset__2
  l_argCount l_method__1 l_argCount__1 l_method__2 l_argCount__2 l_constant__1 l_isLocal l_index
  l_name__6 l_name__7 app].

Ltac fw :=
  try (match goal with |- semax _ _ ?S _ => is_var S; subst S; unfold abbreviate end);
  forward;
  try solve [entailer!; simpl; rewrite ?Int.unsigned_repr by rep_lia; rep_lia].

(* the NEED(index + 1) branch that contradicts the known comparison *)
Ltac need_contra gv t1 js1 b2 Hfc :=
  exfalso;
  match goal with H : context [sem_sub_pp tValue (stack_slot gv (t1 + 1)) (stack_slot gv (jtop js1))] |- _ =>
    rewrite ?add_repr in H;
    rewrite (stack_slot_sub gv (t1 + 1) (jtop js1) Hfc) in H by lia;
    simpl in H; try unfold Int64.lt in H;
    let E1 := fresh "E1" in let E2 := fresh "E2" in let E3 := fresh "E3" in
    assert (E1 : Int.signed (Int.repr (b2 + 1)) = b2 + 1) by (apply Int.signed_repr; rep_lia);
    rewrite E1 in H;
    assert (E2 : Int64.signed (Int64.repr (b2 + 1)) = b2 + 1) by (apply Int64.signed_repr; rep_lia);
    assert (E3 : Int64.signed (Int64.repr (t1 + 1 - jtop js1)) = t1 + 1 - jtop js1)
      by (apply Int64.signed_repr; rep_lia);
    rewrite E2, E3 in H;
    let Hz := fresh "Hz" in
    destruct (zlt (t1 + 1 - jtop js1) (b2 + 1)) as [Hz|Hz] in H;
    first [ lia
          | (vm_compute in H; first [discriminate | contradiction | inv H]) ]
  end.

Ltac lt_contra :=
  exfalso;
  first [ lia
        | (rewrite !Int.signed_repr in * by rep_lia; lia)
        | (rewrite !Int.unsigned_repr in * by rep_lia; lia)
        | (match goal with H : context [Int.lt ?a ?b] |- _ =>
             unfold Int.lt in H; rewrite ?Int.signed_repr in H by rep_lia;
             let Hz := fresh "Hz" in
             destruct (zlt _ _) as [Hz|Hz] in H;
             first [ lia | (vm_compute in H; first [discriminate | contradiction | inv H]) ] end)
        | (match goal with H : context [Int.ltu ?a ?b] |- _ =>
             unfold Int.ltu in H; rewrite ?Int.unsigned_repr in H by rep_lia;
             let Hz := fresh "Hz" in
             destruct (zlt _ _) as [Hz|Hz] in H;
             first [ lia | (vm_compute in H; first [discriminate | contradiction | inv H]) ] end) ].

(* move the names of an opened frame out of the way *)
Ltac stash :=
  try (let x := fresh "cl_" in rename cl into x);
  try (let x := fresh "pos_" in rename pos into x);
  try (let x := fresh "fcl_" in rename fcl into x);
  try (let x := fresh "ncl_" in rename ncl into x);
  try (let x := fresh "upscl_" in rename upscl into x);
  try (let x := fresh "uscl_" in rename uscl into x);
  try (let x := fresh "bs_" in rename bs into x);
  try (let x := fresh "cap_" in rename cap into x);
  try (let x := fresh "code_" in rename code into x);
  try (let x := fresh "vals_" in rename vals into x);
  try (let x := fresh "vcap_" in rename vcap into x);
  try (let x := fresh "varr_" in rename varr into x);
  try (let x := fresh "Hcl_" in rename Hcl into x);
  try (let x := fresh "Hpos_" in rename Hpos into x);
  try (let x := fresh "Hst_" in rename Hst into x);
  try (let x := fresh "Hjtop_" in rename Hjtop into x);
  try (let x := fresh "Hjfa_" in rename Hjfa into x);
  try (let x := fresh "Hcpl_" in rename Hcpl into x);
  try (let x := fresh "Hceq_" in rename Hceq into x);
  try (let x := fresh "Hbs_" in rename Hbs into x);
  try (let x := fresh "Hbr_" in rename Hbr into x);
  try (let x := fresh "Hfcl_" in rename Hfcl into x);
  try (let x := fresh "Hncl_" in rename Hncl into x);
  try (let x := fresh "Hlucl_" in rename Hlucl into x);
  try (let x := fresh "Hnucl_" in rename Hnucl into x);
  try (let x := fresh "Hzcl_" in rename Hzcl into x).

(* a byte read through the frame, the closure c lent: fail (runtime error) *)
Ltac rbc_fail gv U js t stk c f2 n ups us vb v_value cl pos fcl ncl upscl uscl bs cap code vals vcap varr :=
  try apply -> seq_assoc;
  eapply semax_dw with (Q := FF); [| apply semax_ff];
  sep_apply (derives_refl' _ _ (open_fc gv js cl pos t fcl ncl upscl uscl bs cap code vals vcap varr));
  forward_call (fptr gv js, vb, cl, fcl, code, pos, cap, bs, Ews, Tsh);
  [ first [solve [cancel] | unfold code_ok; repeat split; auto with share; try rep_lia] .. | ];
  match goal with E : (pos <? Zlength bs) = false |- _ => rewrite E end;
  sep_apply (derives_refl' _ _ (eq_sym (open_fc gv js cl pos t fcl ncl upscl uscl bs cap code vals vcap varr)));
  sep_apply (close_c gv U js t stk c f2 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr pos ltac:(rep_lia));
  sep_apply (vmw_c_unlend gv U js t stk c f2 n ups us ltac:(assumption));
  forward_if;
  [ rt_err gv U js t stk (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ].

Ltac rbc_ok gv U js t stk c f2 n ups us vb cl pos fcl ncl upscl uscl bs cap code vals vcap varr :=
  match goal with E : (pos <? Zlength bs) = true |- _ =>
  try apply -> seq_assoc;
  eapply semax_dw;
  [ sep_apply (derives_refl' _ _ (open_fc gv js cl pos t fcl ncl upscl uscl bs cap code vals vcap varr));
    forward_call (fptr gv js, vb, cl, fcl, code, pos, cap, bs, Ews, Tsh);
    [ first [solve [cancel] | unfold code_ok; repeat split; auto with share; try rep_lia] .. | ];
    rewrite E;
    sep_apply (derives_refl' _ _ (eq_sym (open_fc gv js cl (pos + 1) t fcl ncl upscl uscl bs cap code vals vcap varr)));
    sep_apply (close_c gv U js t stk c f2 n ups us cl fcl ncl upscl uscl bs cap code vals vcap varr (pos + 1)
                 ltac:(apply Z.ltb_lt in E; rep_lia));
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]
  | ] end.

Ltac open_cc gv U js t stk c f2 n ups us Hne Hc cl pos fcl ncl upscl uscl bs cap code vals vcap varr Hof :=
  sep_apply (open_c gv U js t stk c f2 n ups us Hne Hc);
  Intros cl pos fcl ncl upscl uscl; Intros bs cap code vals vcap varr;
  match goal with H : open_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Hof end.

Lemma case_31 : run_case 31.
Proof.
  case_start.
  apply -> seq_assoc.
  (* READ_CONSTANT, the constant's header *)
  sep_apply (vw_name gv U1 js1 t1 stk1 Hne).
  match goal with H : U_ok U1 |- _ => clear H end.
  Intros cl pos f bs cap code; Intros vals varr ty bv fv ov k.
  match goal with H : U_ok U1 |- _ => rename H into HU1 end.
  match goal with H : code_ok pos bs cap |- _ => rename H into Hco end.
  match goal with H : andb _ _ = true -> _ |- _ => rename H into Hval end.
  sep_apply (nm_consts_out f vals varr).
  destruct (andb (pos <? Zlength bs) (Znth pos bs <? Zlength vals)) eqn:Erc.
  2: { eapply semax_dw with (Q := FF); [| apply semax_ff].
       forward_call (fptr gv js1, v_constant__1, cl, f, code, pos, cap, bs, Ews, Tsh, Zlength vals, varr);
       [ first [solve [cancel] | rs_side] .. | ].
       try rewrite Erc.
       sep_apply (nm_consts_in f vals varr).
       assert (Hp1 : 0 <= (if pos <? Zlength bs then pos + 1 else pos) <= Int.max_signed)
         by (destruct Hco as (? & ? & ?); destruct (pos <? Zlength bs) eqn:EE; [apply Z.ltb_lt in EE|]; rep_lia).
       sep_apply (nm_close gv U1 js1 t1 stk1 cl f bs cap code vals varr pos ty bv fv ov k _ Hp1).
       forward_if; [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ]. }
  assert (Eb : (pos <? Zlength bs) = true) by (apply andb_prop in Erc; tauto).
  eapply semax_dw.
  { forward_call (fptr gv js1, v_constant__1, cl, f, code, pos, cap, bs, Ews, Tsh, Zlength vals, varr);
    [ first [solve [cancel] | rs_side] .. | ].
    try rewrite Erc; try rewrite Eb.
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]. }
  sep_apply (nm_cell_unfold bs pos vals varr ty bv fv ov k (next_of ov U1) Erc).
  repeat flatten_sepcon_in_SEP.
  destruct (Hval eq_refl) as [Hvc Hovk].
  assert (Hp1 : 0 <= pos + 1 <= Int.max_signed)
    by (destruct Hco as (? & ? & ?); apply Z.ltb_lt in Eb; rep_lia).
  destruct (andb (zeq ty 3) (zeq k 3)) eqn:Eo.
  2: { try apply -> seq_assoc.
       eapply semax_dw with (Q := FF); [| apply semax_ff].
       forward.
       forward_call (Ews, Ews, offset_val (sizeof tValue * Znth pos bs) varr, ty, bv, fv, ov, k, next_of ov U1, 3);
       [ try solve [cancel]; try solve [repeat split; auto with share; rep_lia] .. | ].
       try rewrite Eo.
       sep_apply (nm_cell_fold bs pos vals varr ty bv fv ov k (next_of ov U1) Erc).
       sep_apply (nm_consts_in f vals varr).
       sep_apply (nm_close gv U1 js1 t1 stk1 cl f bs cap code vals varr pos ty bv fv ov k (pos + 1) Hp1).
       forward_if; [ rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value | bad_br ]. }
  apply andb_prop in Eo. destruct Eo as [E3 E3'].
  apply proj_sumbool_true in E3. apply proj_sumbool_true in E3'. subst ty k.
  assert (Hov : In (ov, 3) U1) by (apply Hovk; reflexivity).
  try apply -> seq_assoc.
  eapply semax_dw.
  { forward.
    forward_call (Ews, Ews, offset_val (sizeof tValue * Znth pos bs) varr, 3, bv, fv, ov, 3, next_of ov U1, 3);
    [ try solve [cancel]; try solve [repeat split; auto with share; rep_lia] .. | ].
    try replace (andb (zeq 3 3) (zeq 3 3)) with true by reflexivity.
    forward_if; [ bad_br | forward; apply ENTAIL_refl ]. }
  forward. forward.
  assert_PROP (isptr ov) as Pov by (rewrite if_true by auto; entailer!).
  forward.
  sep_apply (nm_cell_fold bs pos vals varr 3 bv fv ov 3 (next_of ov U1) Erc).
  sep_apply (nm_consts_in f vals varr).
  sep_apply (nm_close gv U1 js1 t1 stk1 cl f bs cap code vals varr pos 3 bv fv ov 3 (pos + 1) Hp1).
  (* newClosure(function) *)
  sep_apply (vmw_lend gv U1 [] js1 t1 stk1 ov 3 Hov ltac:(lia) ltac:(lia) ltac:(simpl; tauto)).
  sep_apply (fn_uc gv U1 ov (next_of ov U1)). Intros uc.
  sep_apply (lent1 ov (vint 3, next_of ov U1)).
  forward_call (gv, U1, [ov], js1, t1, stk1, ov, Ews, uc, [(ov, (vint 3, next_of ov U1))]);
  [ try solve [cancel]; try solve [repeat split; auto with share; try lia; simpl; apply incl_refl] .. | ].
  Intros c. unfold new_post. Intros.
  sep_apply (lent1' ov (vint 3, next_of ov U1)).
  sep_apply (modus_ponens_wand
    (field_at Ews tFunction (DOT _upvalueCount) (vint uc) ov * data_at Ews tObj (vint 3, next_of ov U1) ov)
    (node gv U1 ov 3 (next_of ov U1))).
  set (U2 := (c, 2) :: U1).
  assert (Hg2 : grows U1 U2) by apply grows_cons.
  assert (Hnx : next_of ov U2 = next_of ov U1).
  { unfold U2. simpl. destruct (Val.eq ov c) as [E|E]; [|reflexivity].
    subst. exfalso. match goal with H : ~ In c (map fst U1) |- _ => apply H end.
    apply (in_map fst) in Hov. exact Hov. }
  sep_apply (node_mono gv U1 U2 ov 3 (next_of ov U1) (grows_incl _ _ Hg2)).
  rewrite <- Hnx.
  sep_apply (vmw_unlend gv U2 [] js1 t1 stk1 ov 3 ltac:(right; exact Hov)).
  try forward.
  forward_call (v_value, 3, false, Float.of_int (Int.repr 0), c).
  all: try solve [entailer!].
  set (vv := ((vint 3, (Val.of_bool false, (Vfloat (Float.of_int (Int.repr 0)), c))) : @reptype CompSpecs tValue)).
  assert (Hvq : value_in U2 vv) by (apply value_in_obj with 2; [left; reflexivity | auto]).
  assert (HU2 : U_ok U2) by (apply U_ok_cons'; auto; lia).
  assert (Hvals2 : Forall (value_in U2) stk1) by (apply Forall_vin_cons'; auto).
  push_value gv U2 js1 t1 stk1 v_value vv.
  forward.
  set (stk2 := upd_Znth t1 stk1 vv).
  assert (Hvals3 : Forall (value_in U2) stk2) by (apply Forall_upd_Znth; auto).
  assert (Hc2 : In (c, 2) U2) by (left; reflexivity).
  assert (HgU2 : grows U U2) by (eapply grows_trans; eauto).
  sep_apply (vmw_lend gv U2 [] js1 (t1 + 1) stk2 c 2 Hc2 ltac:(lia) ltac:(lia) ltac:(simpl; tauto)).
  sep_apply (node2_cnode gv U2 c). Intros f2 n ups us.
  assert_PROP (0 <= n <= 256) as Hn0256 by (unfold cnode, cprops; entailer!).
  to_blank_all.
  (* the loop over the upvalues *)
  forward_loop
    (EX i : Z, EX U' : universe, EX us' : list val,
     PROPx [0 <= i <= n; grows U2 U']
     (LOCALx (temp _i (vint i) :: temp _closure c ::
             run_Q gv (mkLV v_value v_instruction v_constant v_slot v_slot__1 v_name v_name__1
               v_name__2 v_upvalue v_upvalue__1 v_name__3 v_name__4 v_name__5 v_offset v_offset__1
               v_offset__2 v_argCount v_method__1 v_argCount__1 v_method__2 v_argCount__2
               v_constant__1 v_isLocal v_index v_name__6 v_name__7) js1)
     (SEPx (vmw gv U' [c] js1 (t1 + 1) stk2 :: cnode U' c f2 n ups us' ::
            run_R (mkLV v_value v_instruction v_constant v_slot v_slot__1 v_name v_name__1
               v_name__2 v_upvalue v_upvalue__1 v_name__3 v_name__4 v_name__5 v_offset v_offset__1
               v_offset__2 v_argCount v_method__1 v_argCount__1 v_method__2 v_argCount__2
               v_constant__1 v_isLocal v_index v_name__6 v_name__7) ++
            data_at_ Tsh tuchar v_instruction :: data_at_ Ews tValue v_value ::
            data_at_ (Share.comp Ews) tValue v_value :: nil))))%assert
  continue:
    (EX i : Z, EX U' : universe, EX us' : list val,
     PROPx [0 <= i < n; grows U2 U']
     (LOCALx (temp _i (vint i) :: temp _closure c ::
             run_Q gv (mkLV v_value v_instruction v_constant v_slot v_slot__1 v_name v_name__1
               v_name__2 v_upvalue v_upvalue__1 v_name__3 v_name__4 v_name__5 v_offset v_offset__1
               v_offset__2 v_argCount v_method__1 v_argCount__1 v_method__2 v_argCount__2
               v_constant__1 v_isLocal v_index v_name__6 v_name__7) js1)
     (SEPx (vmw gv U' [c] js1 (t1 + 1) stk2 :: cnode U' c f2 n ups us' ::
            run_R (mkLV v_value v_instruction v_constant v_slot v_slot__1 v_name v_name__1
               v_name__2 v_upvalue v_upvalue__1 v_name__3 v_name__4 v_name__5 v_offset v_offset__1
               v_offset__2 v_argCount v_method__1 v_argCount__1 v_method__2 v_argCount__2
               v_constant__1 v_isLocal v_index v_name__6 v_name__7) ++
            data_at_ Tsh tuchar v_instruction :: data_at_ Ews tValue v_value ::
            data_at_ (Share.comp Ews) tValue v_value :: nil))))%assert
  break:
    (EX U' : universe, EX us' : list val,
     PROPx [grows U2 U']
     (LOCALx (run_Q gv (mkLV v_value v_instruction v_constant v_slot v_slot__1 v_name v_name__1
               v_name__2 v_upvalue v_upvalue__1 v_name__3 v_name__4 v_name__5 v_offset v_offset__1
               v_offset__2 v_argCount v_method__1 v_argCount__1 v_method__2 v_argCount__2
               v_constant__1 v_isLocal v_index v_name__6 v_name__7) js1)
     (SEPx (vmw gv U' [c] js1 (t1 + 1) stk2 :: cnode U' c f2 n ups us' ::
            run_R (mkLV v_value v_instruction v_constant v_slot v_slot__1 v_name v_name__1
               v_name__2 v_upvalue v_upvalue__1 v_name__3 v_name__4 v_name__5 v_offset v_offset__1
               v_offset__2 v_argCount v_method__1 v_argCount__1 v_method__2 v_argCount__2
               v_constant__1 v_isLocal v_index v_name__6 v_name__7) ++
            data_at_ Tsh tuchar v_instruction :: data_at_ Ews tValue v_value ::
            data_at_ (Share.comp Ews) tValue v_value :: nil))))%assert.
  { Exists 0 U2 us. rq. entailer!.
    all: try lia.
    all: try (match goal with H : cprops _ _ _ _ _ |- _ => destruct H as (? & ? & ? & ? & ?) end; lia).
    all: try apply grows_refl. }
  2: { Intros i U' us'. rq. forward. Exists (i + 1) U' us'. rq. entailer!. all: try lia. }
  2: { Intros U' us'. rq.
       assert (Hc' : In (c, 2) U') by (eapply grows_incl; eauto).
       sep_apply (vmw_c_unlend gv U' js1 (t1 + 1) stk2 c f2 n ups us' Hc').
       forward.
       assert (HgU' : grows U U') by (eapply grows_trans; eauto).
       fin_inv U' js1 (t1 + 1) stk2. }
  (* the loop body *)
  Intros i U' us'. rq. stash.
  assert (Hc' : In (c, 2) U') by (eapply grows_incl; eauto).
  assert (HgU' : grows U U') by (eapply grows_trans; eauto).
  assert_PROP (Forall (value_in U') stk2 /\ U_ok U' /\ Zlength stk2 = 16384 /\ 0 <= t1 + 1 <= 16384 /\
               Forall (fun j => 0 <= j <= t1 + 1) js1) as Hvm'
    by (sep_apply (vmw_vals gv U' [c] js1 (t1 + 1) stk2); entailer!).
  destruct Hvm' as (Hvals' & HU' & Hstk' & Ht' & Hjt').
  sep_apply (cnode_cnt U' c f2 n ups us'). Intros.
  match goal with H : cprops U' f2 n ups us' |- _ => pose proof H as (Hf2 & Hn & Hlus & Hnus & Hz) end.
  forward.
  match goal with |- context [field_at Ews tClosure (DOT _upvalueCount) (vint n) c -* ?Q] =>
    sep_apply (modus_ponens_wand (field_at Ews tClosure (DOT _upvalueCount) (vint n) c) Q) end.
  forward_if.
  2: { forward. Exists U' us'. rq. entailer!. }
  assert (Hn0 : n <> 0) by lia.
  (* READ_BYTE(isLocal) *)
  open_cc gv U' js1 (t1 + 1) stk2 c f2 n ups us' Hne Hc' cl pos fcl ncl upscl uscl bs cap code vals vcap varr Hof.
  destruct Hof as (Hcl & Hpos & Hst & Hjtop & Hjfa & Hcpl & Hceq & Hbs & Hbr).
  destruct (pos <? Zlength bs) eqn:Eb1.
  2: { rbc_fail gv U' js1 (t1 + 1) stk2 c f2 n ups us' v_isLocal v_value cl pos fcl ncl upscl uscl bs cap code vals vcap varr. }
  rbc_ok gv U' js1 (t1 + 1) stk2 c f2 n ups us' v_isLocal cl pos fcl ncl upscl uscl bs cap code vals vcap varr.
  assert (Hb1 := byte_range bs pos Hbr ltac:(apply Z.ltb_lt in Eb1; lia)).
  set (b1 := Znth pos bs) in *.
  stash.
  (* READ_BYTE(index) *)
  open_cc gv U' js1 (t1 + 1) stk2 c f2 n ups us' Hne Hc' cl pos2 fcl ncl upscl uscl bs2 cap code vals vcap varr Hof.
  destruct Hof as (Hcl & Hpos & Hst & Hjtop & Hjfa & Hcpl & Hceq & Hbs & Hbr).
  destruct (pos2 <? Zlength bs2) eqn:Eb2.
  2: { rbc_fail gv U' js1 (t1 + 1) stk2 c f2 n ups us' v_index v_value cl pos2 fcl ncl upscl uscl bs2 cap code vals vcap varr. }
  rbc_ok gv U' js1 (t1 + 1) stk2 c f2 n ups us' v_index cl pos2 fcl ncl upscl uscl bs2 cap code vals vcap varr.
  assert (Hb2 := byte_range bs2 pos2 Hbr ltac:(apply Z.ltb_lt in Eb2; lia)).
  set (b2 := Znth pos2 bs2) in *.
  stash.
  clearbody b1 b2.
  repeat flatten_sepcon_in_SEP.
  fw.
  forward_if.
  - (* isLocal: captureUpvalue(frame->slots + index) *)
    destruct (Z.leb (b2 + 1) (t1 + 1 - jtop js1)) eqn:Ec.
    2: { apply Z.leb_gt in Ec.
         repeat match goal with |- semax _ _ (Ssequence (Ssequence (Sloop _ _) _) _) _ => apply -> seq_assoc end.
         clear_isptr0.
         sep_apply (vw_fr0 gv U' [c] js1 (t1 + 1) stk2 Hne). Intros cl pos.
         assert_PROP (field_compatible tVM [] (gv _vm)) as Hfc.
         { unfold fr_fields; entailer!; auto with field_compatible. }
         try apply -> seq_assoc.
         eapply semax_dw with (Q := FF); [| apply semax_ff].
         unfold fr_fields; repeat flatten_sepcon_in_SEP.
         repeat (forward; try solve [fwd_side | entailer!; simpl; rewrite ?Int.unsigned_repr by rep_lia; rep_lia]).
         forward_if.
         + entailer!; repeat split; try apply stack_slot_isptr; auto; apply stack_slot_sameblock; auto.
         + sep_apply (fr_close' gv U' [c] js1 stk2 cl pos (t1 + 1)); auto.
           sep_apply (vmw_c_unlend gv U' js1 (t1 + 1) stk2 c f2 n ups us' Hc').
           rt_err gv U' js1 (t1 + 1) stk2 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
         + need_contra gv t1 js1 b2 Hfc. }
    apply Z.leb_le in Ec.
    repeat match goal with |- semax _ _ (Ssequence (Ssequence (Sloop _ _) _) _) _ => apply -> seq_assoc end.
    clear_isptr0.
    sep_apply (vw_fr0 gv U' [c] js1 (t1 + 1) stk2 Hne). Intros cl pos.
    assert_PROP (field_compatible tVM [] (gv _vm)) as Hfc.
    { unfold fr_fields; entailer!; auto with field_compatible. }
    try apply -> seq_assoc.
    eapply semax_dw.
    { unfold fr_fields; repeat flatten_sepcon_in_SEP.
      repeat (forward; try solve [fwd_side | entailer!; simpl; rewrite ?Int.unsigned_repr by rep_lia; rep_lia]).
      forward_if.
      + entailer!; repeat split; try apply stack_slot_isptr; auto; apply stack_slot_sameblock; auto.
      + need_contra gv t1 js1 b2 Hfc.
      + forward. apply ENTAIL_refl. }
    unfold fr_fields; repeat flatten_sepcon_in_SEP.
    fw. fw.
    sep_apply (fr_close' gv U' [c] js1 stk2 cl pos (t1 + 1)); auto.
    sep_apply (cnode_hdr U' c f2 n ups us').
    sep_apply (lent1 c (vint 2, next_of c U')).
    assert (Hsp : isptr (stack_slot gv (jtop js1))) by (apply stack_slot_isptr; auto with field_compatible).
    forward_call (gv, U', js1, t1 + 1, stk2, jtop js1 + b2, [c], [(c, (vint 2, next_of c U'))]).
    all: try solve [exact Hsp].
    all: try solve [entailer!; cbn [firstn Datatypes.length typeof]; f_equal; rewrite vh_slot_shift;
      let Hq := fresh "Hq" in
      assert (Hq : isptr (stack_slot gv (jtop js1 + b2))) by (apply stack_slot_isptr; auto with field_compatible);
      destruct (stack_slot gv (jtop js1 + b2)); try contradiction; reflexivity].
    all: try solve [split; [lia | simpl; apply incl_refl]].
    all: try solve [repeat split; try lia; simpl; apply incl_refl].
    first [ (Intros vret; destruct vret as [U'' r]; simpl fst; simpl snd; Intros) | Intros U'' r ].
    sep_apply (lent1' c (vint 2, next_of c U')).
    sep_apply (modus_ponens_wand (data_at Ews tObj (vint 2, next_of c U') c) (cnode U' c f2 n ups us')).
    assert_PROP (U_ok U'') as HU''
      by (sep_apply (vmw_vals gv U'' [c] js1 (t1 + 1) stk2); entailer!).
    sep_apply (cnode_mono U' U'' c f2 n ups us' ltac:(assumption) HU'' ltac:(apply (in_map fst) in Hc'; exact Hc')).
    sep_apply (cnode_arr U'' c f2 n ups us' Hn0). Intros.
    fw. fw.
    assert (Hi': incl U' U'') by (apply grows_incl; auto).
    sep_apply (cnode_arr_close U'' c f2 n ups (upd_Znth i us' r)
                 ltac:(rewrite upd_Znth_Zlength; lia)
                 ltac:(apply Forall_upd_Znth; [eapply null_or_mono; eauto | right; auto])).
    Exists i U'' (upd_Znth i us' r). rq. to_blank_all. entailer!.
    eapply grows_trans; eauto.
  - (* frame->closure->upvalues[index] *)
    open_cc gv U' js1 (t1 + 1) stk2 c f2 n ups us' Hne Hc' cl pos fcl ncl upscl uscl bs cap code vals vcap varr Hof.
    destruct Hof as (Hcl & Hpos & Hst & Hjtop & Hjfa & Hcpl & Hceq & Hbs & Hbr).
    pose proof Hcpl as (Hfcl & Hncl & Hlucl & Hnucl & Hzcl).
    unfold fr_fields, cfields. repeat flatten_sepcon_in_SEP.
    destruct (b2 <? ncl) eqn:Ei.
    2: { apply Z.ltb_ge in Ei.
         try apply -> seq_assoc.
         eapply semax_dw with (Q := FF); [| apply semax_ff].
         fw. fw. fw.
         forward_if.
         + sep_apply (close_cu gv U' js1 (t1 + 1) stk2 c f2 n ups us' cl fcl ncl upscl uscl bs cap code vals vcap varr pos Hpos).
           sep_apply (vmw_c_unlend gv U' js1 (t1 + 1) stk2 c f2 n ups us' Hc').
           rt_err gv U' js1 (t1 + 1) stk2 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
         + lt_contra. }
    apply Z.ltb_lt in Ei.
    try apply -> seq_assoc.
    eapply semax_dw.
    { fw. fw. fw.
      forward_if; [ lt_contra | forward; apply ENTAIL_refl ]. }
    assert (Hncl0 : ncl <> 0) by lia.
    try rewrite (if_false (ncl = 0)) by auto.
    assert (Hnv : null_or U' 7 (Znth b2 uscl)).
    { rewrite Forall_forall in Hnucl. apply Hnucl, Znth_In. lia. }
    assert (Hpn : is_pointer_or_null (Znth b2 uscl)).
    { destruct Hnv as [E|E]; [rewrite E; simpl; auto|].
      pose proof (vh_U_ptr U' _ 7 HU' E) as Hp.
      destruct (Znth b2 uscl); try contradiction; simpl; auto. }
    destruct (Val.eq cl c) as [Ecl|Ncl].
    + subst cl. destruct (Hceq eq_refl) as (-> & -> & -> & ->).
      fw. fw. fw. fw. fw.
      sep_apply (close_cu_nz gv U' js1 (t1 + 1) stk2 c f2 n ups us' c f2 n ups us' bs cap code vals vcap varr pos Hpos Hn0).
      sep_apply (cnode_arr U' c f2 n ups us' Hn0). Intros.
      fw.
      sep_apply (cnode_arr_close U' c f2 n ups (upd_Znth i us' (Znth b2 us'))
                   ltac:(rewrite upd_Znth_Zlength; lia)
                   ltac:(apply Forall_upd_Znth; auto)).
      Exists i U' (upd_Znth i us' (Znth b2 us')). rq. to_blank_all. entailer!.
    + rewrite (cother_ne U' c f2 n ups us' cl Ncl).
      assert_PROP (is_pointer_or_null ups) as Hups.
      { sep_apply (cnode_arr U' c f2 n ups us' Hn0). Intros. entailer!. }
      sep_apply (cnode_ups U' c f2 n ups us').
      repeat flatten_sepcon_in_SEP.
      fw.
      all: try solve [entailer!; auto].
      sep_apply (modus_ponens_wand (field_at Ews tClosure (DOT _upvalues) ups c) (cnode U' c f2 n ups us')).
      rewrite <- (cother_ne U' c f2 n ups us' cl Ncl).
      fw. fw. fw. fw.
      sep_apply (close_cu_nz gv U' js1 (t1 + 1) stk2 c f2 n ups us' cl fcl ncl upscl uscl bs cap code vals vcap varr pos Hpos Hncl0).
      sep_apply (cnode_arr U' c f2 n ups us' Hn0). Intros.
      repeat flatten_sepcon_in_SEP.
      fw.
      sep_apply (cnode_arr_close U' c f2 n ups (upd_Znth i us' (Znth b2 uscl))
                   ltac:(rewrite upd_Znth_Zlength; lia)
                   ltac:(apply Forall_upd_Znth; auto)).
      Exists i U' (upd_Znth i us' (Znth b2 uscl)). rq. to_blank_all. entailer!.
Qed.
