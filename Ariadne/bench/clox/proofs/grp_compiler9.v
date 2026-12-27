(* Proofs of the compiler group: function, classDeclaration. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* ---------- helpers (as in grp_compiler4.v, fresh names) ---------- *)

Lemma fn_vmw_unlend : forall gv U L1 f js t stk ar uc nm bs ls cap code lines vals vcap varr,
  In (f, 3) U ->
  vmw gv U (L1 ++ [f]) js t stk * fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr
  |-- vmw gv U L1 js t stk.
Proof.
  intros.
  sep_apply (vmw_perm gv U (L1 ++ [f]) (f :: L1) js t stk).
  { apply Permutation_sym. apply Permutation_cons_append. }
  unfold vmw, vm_state. Intros frs gl st ini os. Exists frs gl st ini os.
  match goal with H : _ /\ _ |- _ => decompose [and] H end.
  match goal with H : lent_ok U (f :: L1) |- _ => destruct H as [Hnd1 Hlf] end.
  inv Hnd1. inv Hlf.
  match goal with H : Forall (fun q => ~ In q (map fst os)) (f :: L1) |- _ => inv H end.
  match goal with H : U_ok U |- _ => assert (Hnd := proj1 H) end.
  simpl app.
  rewrite (objlist_l_lend gv U (L1 ++ map fst os) U f 3)
    by (auto; rewrite in_app_iff; tauto).
  unfold node, fun_node. simpl obj_type. simpl obj_body.
  Exists ar uc nm bs ls cap code lines vals vcap varr.
  entailer!.
  all: repeat split; auto.
Qed.

(* a lent function handed back to the object list *)
Lemma fn_cstate_unlend : forall gv U sh s base cs ccs pv cv i f ar uc nm bs ls cap code lines vals vcap varr,
  In (f, 3) U ->
  cstate gv U sh s base cs ccs [f] pv cv i * fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr
  |-- cstate gv U sh s base cs ccs [] pv cv i.
Proof.
  intros. unfold cstate. Intros j line ps t stk. Exists j line ps t stk.
  entailer!.
  sep_apply (fn_vmw_unlend gv U (fns cs) f [] t stk ar uc nm bs ls cap code lines vals vcap varr); auto.
  rewrite app_nil_r. cancel.
Qed.

Lemma fn_chead_ok_sd : forall gv U s base i n f c d lc a ty locs ups uc bs d',
  chead_ok gv U s base i n f (c, (d, (lc, a))) ty locs lc ups d a uc bs ->
  0 <= d' <= i + 1 ->
  chead_ok gv U s base i n f (c, (d', (lc, a))) ty locs lc ups d' a uc bs.
Proof. unfold chead_ok. intros. simpl snd in *. intuition. Qed.

Lemma fn_chead_ok_ar : forall gv U s base i n f c d lc a ty locs ups uc bs a',
  chead_ok gv U s base i n f (c, (d, (lc, a))) ty locs lc ups d a uc bs ->
  a' <= i + 1 ->
  chead_ok gv U s base i n f (c, (d, (lc, a'))) ty locs lc ups d a' uc bs.
Proof. unfold chead_ok. intros. simpl snd in *. intuition. Qed.

Lemma fn_sd_focus : forall (en f ty : val) (locs : list (reptype tLocal)) (lc : val)
    (ups : list (reptype tUpv)) (sd c : val),
  data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c |--
  field_at Ews tCompiler (DOT _scopeDepth) sd c *
  (ALL sd' : val, field_at Ews tCompiler (DOT _scopeDepth) sd' c -*
     data_at Tsh tCompiler (cvalv en f ty locs lc ups sd') c).
Proof.
  intros.
  unfold_data_at (data_at _ tCompiler _ c). unfold cvalv.
  rewrite <- (field_at_share_join Ews (Share.comp Ews) Tsh tCompiler (DOT _scopeDepth) _ c)
    by (apply comp_join_top).
  cancel.
  apply allp_right; intro sd'. rewrite <- wand_sepcon_adjoint.
  unfold_data_at (data_at _ tCompiler _ c). unfold cvalv.
  sep_apply (@field_at_share_join_W CompSpecs Ews (Share.comp Ews) Tsh tCompiler (DOT _scopeDepth) sd' sd c
               (comp_join_top Ews) writable_Ews).
  cancel.
Qed.

Lemma fn_all_inst {A : Type} (P : A -> mpred) (x : A) : allp P |-- P x.
Proof. apply allp_left with x. apply derives_refl. Qed.

Lemma fn_sd_close : forall (en f ty : val) (locs : list (reptype tLocal)) (lc : val)
    (ups : list (reptype tUpv)) (c v : val),
  field_at Ews tCompiler (DOT _scopeDepth) v c *
  (ALL sd' : val, field_at Ews tCompiler (DOT _scopeDepth) sd' c -*
     data_at Tsh tCompiler (cvalv en f ty locs lc ups sd') c) |--
  data_at Tsh tCompiler (cvalv en f ty locs lc ups v) c.
Proof.
  intros. sep_apply (fn_all_inst (fun sd' : val => field_at Ews tCompiler (DOT _scopeDepth) sd' c -*
     data_at Tsh tCompiler (cvalv en f ty locs lc ups sd') c) v).
  first [apply modus_ponens_wand | rewrite sepcon_comm; apply modus_ponens_wand].
Qed.

Ltac fn_open_h := open_head; chead_facts; hinfo_eq; simpl fst in *.

Ltac fn_close_h :=
  match goal with |- context [@data_at _ Tsh tCompiler (?enc, (?f, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) ?cp] =>
  match goal with H : chead_ok ?gv ?U ?s ?base ?i ?n f ?c ty locs lc ups sd ?ar ?uc ?bs |- _ =>
  match goal with |- context [data_at Ews tParser ?ps (gv _parser)] =>
  match goal with |- context [scanner_at gv base i ?j ?line] =>
  match goal with |- context [cstring ?sh s base] =>
  match goal with |- context [compilers gv U s base i ?cs _] =>
  match goal with |- context [classes ?ccs _] =>
  match goal with |- context [vmw gv U (f :: fns cs ++ ?L) [] ?t ?stk] =>
  match goal with |- context [fun_node gv U f ar uc ?nm bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
  match goal with Hp : parser_in gv s base ?pv ?cv i j ps |- _ =>
    sep_apply (cstate_close1p gv U sh s base c f n cs ccs L pv cv i
      j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr); auto
  end end end end end end end end end end.

Ltac fn_cur_ck tac :=
  match goal with |- context [@data_at _ Tsh tCompiler (_, (_, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) _] =>
  match goal with H : chead_ok _ _ _ _ _ _ _ _ ty locs lc ups sd _ _ _ |- _ => tac H end end.


Ltac fn_use_strict := repeat match goal with
  | H : true = true -> 0 <= ?t < 38 -> _ |- _ => specialize (H eq_refl ltac:(lia))
  | H : true = true -> _ |- _ => specialize (H eq_refl)
  end.

(* the cast of a byte argument *)
Lemma fn_cast_byte : forall t a, 0 <= a <= Byte.max_unsigned -> is_int_type t = true ->
  eval_cast t tuchar (vint a) = vint a.
Proof.
  intros t a Ha Ht. destruct t as [| [] [] | | | | | | |]; try discriminate;
  unfold eval_cast, sem_cast; simpl; unfold sem_cast_i2i, cast_int_int, force_val1, force_val;
  simpl; rewrite zext_small by rep_lia; reflexivity.
Qed.

(* the end of a function with the local variables compiler and value *)
Ltac fn_frame_end :=
  go_lowerx; rewrite !sepcon_emp; apply sepcon_derives; [apply derives_refl |];
  match goal with Dl := @abbreviate tycontext _ |- _ =>
    apply sepcon_derives; [apply (var_block_lvar0 _compiler tCompiler Dl)
                          | apply (var_block_lvar0 _value tValue Dl)];
    try reflexivity; assumption end.

(* ===================== function ===================== *)

Lemma body_function : semax_body Vprog Gprog f_function function_spec.
Proof.
  start_function. subst L. cstart.
  forward_call (gv, U, sh, s, base, (c, (f, n)) :: r, ccs, @nil val, true, true, i, v_compiler, ty).
  all: try (solve [repeat split; first [lia | auto | discriminate]]).
  Intros vr. destruct vr as [U1 f1]. cbn [fst snd] in *.
  assert_PROP (0 <= i < Int.max_signed) as Hi by (sep_apply cstate_hfacts; entailer!).
  (* beginScope on the new head *)
  fn_open_h.
  fn_cur_ck ltac:(fun H => apply (fn_chead_ok_sd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (0 + 1)) in H; [| lia]).
  match goal with |- context [@data_at _ Tsh tCompiler (?en, (f1, (?ty0, (?locs, (?lc, (?ups, ?sd)))))) v_compiler] =>
    change (@data_at CompSpecs Tsh tCompiler _ v_compiler) with
      (@data_at CompSpecs Tsh tCompiler (cvalv en f1 ty0 locs lc ups sd) v_compiler);
    sep_apply (fn_sd_focus en f1 ty0 locs lc ups sd v_compiler);
    forward_call (gv, v_compiler, 0); [cancel |];
    sep_apply (fn_sd_close en f1 ty0 locs lc ups v_compiler (vint (0 + 1)))
  end.
  unfold cvalv.
  fn_close_h.
  replace (0 + 1) with 1 by lia.
  call_consume.
  fc_check 1.
  forward_if (EX U2 : universe, EX c2 : val * hinfo, EX n2 : Z, EX i2 : Z,
    PROP (grows U U2; fst c2 = v_compiler; i <= i2)
    LOCAL (gvars gv; lvar _compiler (Tstruct _Compiler noattr) v_compiler;
           lvar _value (Tstruct __661 noattr) v_value)
    SEP (cstate gv U2 sh s base ((c2, (f1, n2)) :: (c, (f, n)) :: r) ccs [] true true i2;
         data_at_ Tsh (Tstruct __661 noattr) v_value)).
  - (* the parameters: arity <= i keeps arity + 1 within the bound *)
    forward_loop (EX U2 : universe, EX lc2 : Z, EX a2 : Z, EX n2 : Z, EX i2 : Z,
      PROP (grows U U2; 0 <= a2 <= i2; i <= i2)
      LOCAL (gvars gv; lvar _compiler (Tstruct _Compiler noattr) v_compiler;
             lvar _value (Tstruct __661 noattr) v_value)
      SEP (cstate gv U2 sh s base (((v_compiler, (1, (lc2, a2))), (f1, n2)) :: (c, (f, n)) :: r) ccs [] true true i2;
           data_at_ Tsh (Tstruct __661 noattr) v_value))
    continue: (EX U2 : universe, EX lc2 : Z, EX a2 : Z, EX n2 : Z, EX i2 : Z,
      PROP (grows U U2; 0 <= a2 <= i2 + 1; i <= i2)
      LOCAL (gvars gv; lvar _compiler (Tstruct _Compiler noattr) v_compiler;
             lvar _value (Tstruct __661 noattr) v_value)
      SEP (cstate gv U2 sh s base (((v_compiler, (1, (lc2, a2))), (f1, n2)) :: (c, (f, n)) :: r) ccs [] true true i2;
           data_at_ Tsh (Tstruct __661 noattr) v_value)).
    + match goal with |- context [cstate _ ?U2 _ _ _ (((_, (_, (?lc2, ?a2))), (_, ?n2)) :: _) _ _ _ _ ?i2] =>
        Exists U2 lc2 a2 n2 i2 end.
      entailer!.
    + Intros U2 lc2 a2 n2 i2.
      assert_PROP (i2 < Int.max_signed) as Hi2 by (sep_apply cstate_hfacts; entailer!).
      fn_open_h.
      unfold fun_node, fun_body. Intros.
      forward. forward. forward. forward. forward. forward.
      forward. forward. forward.
      rewrite ?add_repr.
      match goal with |- context [chunk_heap ?bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
      match goal with |- context [field_at Ews tFunction (DOT _upvalueCount) (vint ?uc) f1] =>
      match goal with |- context [field_at Ews tFunction (DOT _name) ?nm f1] =>
        sep_apply (fun_node_fold gv U2 f1 (a2 + 1) uc nm bs ls cap code lines vals vcap varr
          ltac:(unfold fb_ok; repeat split; try tauto; lia)) end end end.
      fn_cur_ck ltac:(fun H => apply (fn_chead_ok_ar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a2 + 1)) in H; [| lia]).
      fn_close_h.
      forward_if (PROP () LOCAL (gvars gv; lvar _compiler (Tstruct _Compiler noattr) v_compiler;
             lvar _value (Tstruct __661 noattr) v_value)
        SEP (cstate gv U2 sh s base (((v_compiler, (1, (lc2, a2 + 1))), (f1, n2)) :: (c, (f, n)) :: r) ccs [] true true i2;
             data_at_ Tsh (Tstruct __661 noattr) v_value)).
      * match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
          sep_apply (cstate_ps_in gv U sh s base cs ccs L pv true i); Intros ps9;
          forward_call (gv, U, sh, s, base, cs, ccs, L, pv, i, gv ___stringlit_31, lit_of ___stringlit_31, ps9) end.
        { lit_ok. }
        Intros vr. sep_apply cstate_ps_out. entailer!.
      * forward. entailer!.
      * call_parsevar ___stringlit_32.
        match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((?cp, (?d, (?lc, ?a))), (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
        match goal with |- context [temp _constant (vint ?g)] =>
          forward_call (gv, U, sh, s, base, cp, d, lc, a, f, n, r, ccs, L, i, g) end end.
        open_cpost.
        match goal with |- context [cstate _ ?U3 _ _ _ (((_, (_, (?lc3, _))), (_, ?n3)) :: _) _ _ _ _ ?i3] =>
          Exists U3 lc3 (a2 + 1) n3 i3 end.
        entailer!. eauto using grows_trans.
    + Intros U2 lc2 a2 n2 i2.
      fc_match 4.
      forward_if.
      * case_bool. fn_use_strict. forward.
        match goal with |- context [cstate _ ?U3 _ _ _ ((_, (_, ?n3)) :: _) _ _ _ _ ?i3] =>
          Exists U3 lc2 a2 n3 i3 end.
        entailer!.
      * case_bool. forward.
        match goal with |- context [cstate _ ?U3 _ _ _ ((?c3, (_, ?n3)) :: _) _ _ _ _ ?i3] =>
          Exists U3 c3 n3 i3 end.
        entailer!.
  - forward.
    match goal with |- context [cstate _ ?U3 _ _ _ ((?c3, (_, ?n3)) :: _) _ _ _ _ ?i3] =>
      Exists U3 c3 n3 i3 end.
    entailer!.
  - Intros U2 c2 n2 i2. destruct c2 as [cp2 h2]. cbn [fst] in *. subst cp2.
    call_consume. call_consume.
    call_cvoid0.
    match goal with H : fst ?c3 = v_compiler |- _ =>
      destruct c3 as [cp3 h3]; cbn [fst] in H; subst cp3 end.
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((v_compiler, ?h), (f1, ?n)) :: ?r) ?ccs ?L true true ?i] =>
      forward_call (gv, U, sh, s, base, v_compiler, h, f1, n, r, ccs, L, i) end.
    Intros vr.
    destruct vr as [[[[[[[[[[[[[[[[ar uc1] nm1] bs1] ls1] cap1] code1] lines1] vals1] vcap1] varr1] enc] ty2] locs1] lc1] ups1] sd1].
    cbn [fst snd] in *.
    match goal with |- context [cstate _ ?U0 _ _ _ ((c, (f, n)) :: r) _ _ _ _ ?i4] =>
      rename U0 into U4; rename i4 into i5 end.
    match goal with H : forall a, 0 <= a < uc1 -> upv_in (Znth a ups1) |- _ => rename H into Hups end.
    match goal with H : In (f1, 3) U4 |- _ => rename H into Hf1in end.
    assert_PROP (isptr f1) as Hf1 by (unfold fun_node; entailer!).
    rewrite gc_tsh_split. Intros.
    forward_call (v_value, 3, false, Float.zero, f1).
    assert (Hv : value_in U4 (vint 3, (Val.of_bool false, (Vfloat Float.zero, f1)))).
    { unfold value_in. split; [exists 3; split; [reflexivity | lia]|].
      split; [simpl; auto|]. split; [simpl; auto|].
      split; [destruct f1; try contradiction; simpl; auto|]. intros _. eauto. }
    forward_call (gv, U4, sh, s, base, c, f, n, r, ccs, [f1], i5, v_value, Ews,
                  (vint 3, (Val.of_bool false, (Vfloat Float.zero, f1)))).
    Intros k.
    forward_call (gv, U4, sh, s, base, c, f, n, r, ccs, [f1], i5, 31, k).
    forward.
    (* the upvalues of the closure *)
    freeze FR := (data_at Ews tValue _ v_value) (data_at_ (Share.comp Ews) tValue v_value).
    match goal with |- context [@data_at _ Tsh tCompiler ?CV v_compiler] =>
    forward_loop (EX k1 : Z, EX n1 : Z,
        PROP (0 <= k1 <= uc1; n <= n1)
        LOCAL (temp _i (vint k1); temp _function__1 f1; gvars gv;
               lvar _compiler (Tstruct _Compiler noattr) v_compiler;
               lvar _value (Tstruct __661 noattr) v_value)
        SEP (cstate gv U4 sh s base ((c, (f, n1)) :: r) ccs [f1] true true i5;
             FRZL FR;
             fun_node gv U4 f1 ar uc1 nm1 bs1 ls1 cap1 code1 lines1 vals1 vcap1 varr1;
             @data_at CompSpecs Tsh tCompiler CV v_compiler))
      continue: (EX k1 : Z, EX n1 : Z,
        PROP (0 <= k1 < uc1; n <= n1)
        LOCAL (temp _i (vint k1); temp _function__1 f1; gvars gv;
               lvar _compiler (Tstruct _Compiler noattr) v_compiler;
               lvar _value (Tstruct __661 noattr) v_value)
        SEP (cstate gv U4 sh s base ((c, (f, n1)) :: r) ccs [f1] true true i5;
             FRZL FR;
             fun_node gv U4 f1 ar uc1 nm1 bs1 ls1 cap1 code1 lines1 vals1 vcap1 varr1;
             @data_at CompSpecs Tsh tCompiler CV v_compiler))
      break: (EX n1 : Z,
        PROP (n <= n1)
        LOCAL (gvars gv;
               lvar _compiler (Tstruct _Compiler noattr) v_compiler;
               lvar _value (Tstruct __661 noattr) v_value)
        SEP (cstate gv U4 sh s base ((c, (f, n1)) :: r) ccs [f1] true true i5;
             FRZL FR;
             fun_node gv U4 f1 ar uc1 nm1 bs1 ls1 cap1 code1 lines1 vals1 vcap1 varr1;
             @data_at CompSpecs Tsh tCompiler CV v_compiler)) end.
    + Exists 0 (n + 2). assert_PROP (0 <= uc1) by (unfold fun_node, fun_body; entailer!). entailer!.
    + Intros k1 n1.
      unfold fun_node, fun_body. Intros.
      forward.
      sep_apply (fun_node_fold gv U4 f1 ar uc1 nm1 bs1 ls1 cap1 code1 lines1 vals1 vcap1 varr1
        ltac:(unfold fb_ok; repeat split; try tauto; lia)).
      match goal with |- semax _ (PROPx ?P (LOCALx ((temp _t'9 _) :: ?Q) (SEPx ?R))) _ _ =>
        forward_if (PROPx ((k1 < uc1) :: P) (LOCALx Q (SEPx R))) end.
      { forward. entailer!. }
      { forward. Exists n1. entailer!. }
      Intros.
      assert (Hu : upv_in (Znth k1 ups1)) by (apply Hups; lia).
      destruct (Znth k1 ups1) as [uix uisl] eqn:Eu.
      destruct Hu as [Hu1 Hu2].
      forward.
      { match goal with |- context [@Znth ?A ?d k1 ups1] =>
          assert (E9 : @Znth A d k1 ups1 = (uix, uisl)) by exact Eu end.
        entailer!. rewrite E9. exact Hu2. }
      match goal with |- context [@Znth ?A ?d k1 ups1] =>
        assert (E9 : @Znth A d k1 ups1 = (uix, uisl)) by exact Eu end.
      rewrite E9. cbv beta iota. clear E9.
      match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
        forward_if (EX b : Z, PROPx ((0 <= b <= 1) :: P) (LOCALx (temp _t'6 (vint b) :: Q) (SEPx R))) end.
      { forward. Exists 1. entailer!. }
      { forward. Exists 0. entailer!. }
      Intros bb.
      forward_call (gv, U4, sh, s, base, c, f, n1, r, ccs, [f1], i5, bb).
      { entailer!. cbn [firstn Datatypes.length typeof].
        rewrite fn_cast_byte by first [reflexivity | rep_lia]. reflexivity. }
      forward.
      { match goal with |- context [@Znth ?A ?d k1 ups1] =>
          assert (E9 : @Znth A d k1 ups1 = (uix, uisl)) by exact Eu end.
        entailer!. rewrite E9. destruct uix; try contradiction. simpl. auto. }
      match goal with |- context [@Znth ?A ?d k1 ups1] =>
        assert (E9 : @Znth A d k1 ups1 = (uix, uisl)) by exact Eu end.
      rewrite E9. cbv beta iota. clear E9.
      destruct uix as [| xi | | | |]; try contradiction.
      replace (Vint xi) with (vint (Int.unsigned xi)) by (rewrite Int.repr_unsigned; auto).
      assert (Hxi : 0 <= Int.unsigned xi <= Byte.max_unsigned) by (simpl in Hu1; rep_lia).
      forward_call (gv, U4, sh, s, base, c, f, n1 + 1, r, ccs, [f1], i5, Int.unsigned xi).
      Exists k1 (n1 + 1 + 1). entailer!.
    + Intros k1 n1.
      assert_PROP (uc1 <= 256) by (unfold fun_node, fun_body; entailer!).
      forward. Exists (k1 + 1) n1. entailer!.
    + Intros n1.
      thaw FR.
      sep_apply (fn_cstate_unlend gv U4 sh s base ((c, (f, n1)) :: r) ccs true true i5 f1
        ar uc1 nm1 bs1 ls1 cap1 code1 lines1 vals1 vcap1 varr1 Hf1in).
      sep_apply (data_at_data_at_ Ews tValue).
      sep_apply (gc_tsh_join tValue v_value).
      sep_apply (data_at_data_at_ Tsh tCompiler).
      sep_apply (cstate_cpost_e' gv U U4 sh s base ((c, (f, n)) :: r) ((c, (f, n1)) :: r) ccs [] i i5).
      { eauto using grows_trans. }
      { simpl; repeat split; auto; lia. }
      { lia. }
      unfold POSTCONDITION, abbreviate. simpl RA_normal.
      unfold stackframe_of. simpl fn_vars. cbv [map fold_right]. rewrite sepcon_emp.
      fn_frame_end.
Qed.

(* ---------- the class chain, opened beside the rest of cstate ---------- *)

Definition crest (gv : globals) (U : universe) (sh : share) (s : list byte) (base : val)
    (cs : list centry) (L : list val) (i j line : Z) (ps : reptype tParser) (t : Z)
    (stk : list (reptype tValue)) : mpred :=
  data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
  data_at Ews (tptr tCompiler) (cur_ptr cs) (gv _current) *
  compilers gv U s base i cs (cur_ptr cs) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
  vmw gv U (fns cs ++ L) [] t stk.

Lemma cls_open0 : forall gv U sh s base cs ccs L pv cv i,
  cstate gv U sh s base cs ccs L pv cv i |--
  EX j : Z, EX line : Z, EX ps : reptype tParser, EX t : Z, EX stk : list (reptype tValue),
  !! (readable_share sh /\ scanner_ok s i j line /\ parser_in gv s base pv cv i j ps) &&
  (crest gv U sh s base cs L i j line ps t stk *
   data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) * classes ccs (cls_ptr ccs)).
Proof. intros. unfold cstate, crest. Intros j line ps t stk. Exists j line ps t stk. entailer!. Qed.

Lemma cls_close0 : forall gv U sh s base cs ccs L pv cv i j line ps t stk,
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  crest gv U sh s base cs L i j line ps t stk *
  data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) * classes ccs (cls_ptr ccs)
  |-- cstate gv U sh s base cs ccs L pv cv i.
Proof. intros. unfold cstate, crest. Exists j line ps t stk. entailer!. Qed.

Lemma cls_open1 : forall gv U sh s base cs cc hs ccs L pv cv i,
  cstate gv U sh s base cs ((cc, hs) :: ccs) L pv cv i |--
  EX j : Z, EX line : Z, EX ps : reptype tParser, EX t : Z, EX stk : list (reptype tValue),
  !! (readable_share sh /\ scanner_ok s i j line /\ parser_in gv s base pv cv i j ps) &&
  (crest gv U sh s base cs L i j line ps t stk *
   data_at Ews (tptr tClassCompiler) cc (gv _currentClass) *
   data_at Tsh tClassCompiler (cls_ptr ccs, Val.of_bool hs) cc * classes ccs (cls_ptr ccs)).
Proof.
  intros. unfold cstate, crest. Intros j line ps t stk. Exists j line ps t stk.
  unfold cls_ptr. simpl classes. simpl head_ptr. Intros. entailer!.
Qed.

Lemma cls_close1 : forall gv U sh s base cs cc hs ccs L pv cv i j line ps t stk hv,
  hv = Val.of_bool hs ->
  readable_share sh -> scanner_ok s i j line -> parser_in gv s base pv cv i j ps ->
  crest gv U sh s base cs L i j line ps t stk *
  data_at Ews (tptr tClassCompiler) cc (gv _currentClass) *
  data_at Tsh tClassCompiler (cls_ptr ccs, hv) cc * classes ccs (cls_ptr ccs)
  |-- cstate gv U sh s base cs ((cc, hs) :: ccs) L pv cv i.
Proof.
  intros. subst hv. unfold cstate, crest. Exists j line ps t stk.
  unfold cls_ptr. simpl classes. simpl head_ptr. entailer!.
Qed.

Ltac cls_open0_t :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv ?cv ?i] =>
    sep_apply (cls_open0 gv U sh s base cs ccs L pv cv i) end;
  let j := fresh "j" in let line := fresh "line" in let ps := fresh "ps" in
  let t := fresh "t" in let stk := fresh "stk" in Intros j line ps t stk.

Ltac cls_open1_t :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ((?cc, ?hs) :: ?ccs) ?L ?pv ?cv ?i] =>
    sep_apply (cls_open1 gv U sh s base cs cc hs ccs L pv cv i) end;
  let j := fresh "j" in let line := fresh "line" in let ps := fresh "ps" in
  let t := fresh "t" in let stk := fresh "stk" in Intros j line ps t stk.

(* ===================== classDeclaration ===================== *)

Lemma cd_tok_join : forall (tv : reptype tToken) p,
  data_at Ews tToken tv p * data_at_ (Share.comp Ews) tToken p |-- data_at Tsh tToken tv p.
Proof.
  intros. unfold data_at_.
  sep_apply (data_at_share_join_W Ews (Share.comp Ews) Tsh tToken tv (default_val tToken) p
               (comp_join_top Ews) writable_Ews).
  auto.
Qed.

Ltac cd_grows := repeat (eapply grows_trans; [eassumption |]); first [eassumption | apply grows_refl].

Ltac cd_cls_ptr :=
  match goal with |- context [classes ?ccs _] =>
    destruct ccs as [|[?c0 ?hs0] ?ccs']; unfold cls_ptr; simpl classes; simpl head_ptr;
    [entailer! | Intros; entailer!] end.

Lemma body_classDeclaration : semax_body Vprog Gprog f_classDeclaration classDeclaration_spec.
Proof.
  start_function. subst L. cstart. dhead.
  assert_PROP (0 <= d <= i + 1 /\ 1 <= lc <= 256 /\ a <= i + 1 /\ 0 <= i /\
               i < Int.max_signed /\ 0 <= n) as Hb
    by (sep_apply cstate_hfacts; entailer!).
  call_consume.
  (* className := parser.previous *)
  assert_PROP (field_compatible tParser [] (gv _parser)) as FCp.
  { unfold cstate. Intros j9 line9 ps9 t9 stk9. entailer!. }
  open_cstate.
  rewrite (gc_tsh_split tToken v_className). Intros.
  sep_apply (parser_prev_focus (cty, (cst, (clen, cln))) (pty, (pst, (plen, pln))) he pm (gv _parser)).
  forward_call (Ews, v_className, field_address tParser (DOT _previous) (gv _parser), (pty, (pst, (plen, pln)))).
  { cancel. }
  match goal with |- context [(?P -* ?Q)] => sep_apply (modus_ponens_wand P Q) end.
  sep_apply (cd_tok_join (pty, (pst, (plen, pln))) v_className).
  match goal with H : parser_in _ _ _ true _ _ _ _ |- _ =>
    assert (Hp := H); unfold parser_in in Hp; destruct Hp as [_ [_ [_ [_ [[oC [HsrcC _]] _]]]]] end.
  sep_apply (cstate_fold gv U sh s base ((cp, (d, (lc, a)), (f, n)) :: r) ccs [] true true i0 j line
     (parv (cty, (cst, (clen, cln))) (pty, (pst, (plen, pln))) he pm) t stk).
  call_idconst.
  clear_stale.
  forward_call (gv, U0, sh, s, base, cp, d, lc, a, f, n, r, ccs, @nil val, i0).
  Intros lc1.
  forward_call (gv, U0, sh, s, base, (cp, (d, (lc1, a))), f, n, r, ccs, @nil val, i0, 34, k).
  forward_call (gv, U0, sh, s, base, cp, d, lc1, a, f, n + 2, r, ccs, @nil val, i0, k).
  open_cpost.
  (* push the class compiler *)
  forward.
  cls_open0_t.
  forward.
  { cd_cls_ptr. }
  forward. forward.
  match goal with |- context [crest ?gv ?U ?sh ?s ?base ?cs ?L ?i ?j ?line ?ps ?t ?stk] =>
    sep_apply (cls_close1 gv U sh s base cs v_classCompiler false ccs L true true i j line ps t stk (Vint Int.zero)) end.
  clear_stale.
  fc_match 17.
  forward_if (EX hs : bool, EX U2 : universe, EX c2 : val * hinfo, EX n2 : Z, EX i2 : Z,
    PROP (grows U U2; fst c2 = cp; fst (snd c2) = (if hs then (d + 1)%Z else d);
          snd (snd (snd c2)) = a; n <= n2; i <= i2)
    LOCAL (lvar _token tToken v_token;
           lvar _classCompiler tClassCompiler v_classCompiler;
           lvar _className tToken v_className; gvars gv)
    SEP (cstate gv U2 sh s base ((c2, (f, n2)) :: r) ((v_classCompiler, hs) :: ccs) [] true true i2;
         data_at Tsh tToken (pty, (pst, (plen, pln))) v_className;
         data_at_ Tsh tToken v_token))%assert.
  2: { case_bool. forward.
       match goal with |- context [cstate _ ?U3 _ _ _ ((?c3, (_, ?n3)) :: _) _ _ _ _ ?i3] =>
         Exists false U3 c3 n3 i3 end.
       entailer!. cd_grows. }
  (* the superclass *)
  case_bool. fn_use_strict.
  call_consume.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, false) end.
  open_cpost.
  (* identifiersEqual(&className, &parser.previous) *)
  clear_stale.
  open_cstate.
  match goal with H : parser_in _ _ _ true _ _ _ _ |- _ =>
    assert (Hp := H); unfold parser_in in Hp; destruct Hp as [_ [_ [_ [_ [[oP [HsrcP _]] _]]]]] end.
  match goal with H : scanner_ok _ _ _ _ |- _ =>
    assert (Hsl : Zlength s < Int.max_signed) by (unfold scanner_ok in H; tauto) end.
  match goal with H : readable_share sh |- _ =>
    destruct (VST.veric.slice.split_readable_share sh H) as [sh1 [sh2 [R1 [R2 J]]]] end.
  destruct (VST.veric.slice.split_readable_share Ers readable_Ers) as [e1 [e2 [Re1 [Re2 Je]]]].
  rewrite <- (cstring_share_join sh1 sh2 sh s base J).
  unfold vmw. Intros.
  change (lits gv) with (lits_sh Ers gv).
  rewrite <- (lits_sh_join e1 e2 Ers gv Je).
  destruct (tok_chars gv sh1 e1 s base _ oC Hsl HsrcC) as [l1 [bs1 [shx1 [Hl1 [Hbs1 [Hlr1 [Hshx1 Hent1]]]]]]].
  destruct (tok_chars gv sh2 e2 s base _ oP Hsl HsrcP) as [l2 [bs2 [shx2 [Hl2 [Hbs2 [Hlr2 [Hshx2 Hent2]]]]]]].
  unfold tok_len, tok_start in *. cbn [fst snd] in *.
  sep_apply Hent1. sep_apply Hent2.
  match goal with |- context [data_at Ews tParser (?cur, (?prev, (?he, ?pm))) (gv _parser)] =>
    sep_apply (parser_prev_focus cur prev he pm (gv _parser)) end.
  subst l1 l2.
  subst plen plen0.
  assert (Rx1 : readable_share shx1) by (destruct Hshx1 as [-> | ->]; auto).
  assert (Rx2 : readable_share shx2) by (destruct Hshx2 as [-> | ->]; auto).
  match goal with |- context [data_at Ews tToken (?pty0, (?pst0, (_, ?pln0)))
                               (field_address tParser (DOT _previous) (gv _parser))] =>
    forward_call (Tsh, Ews, v_className, field_address tParser (DOT _previous) (gv _parser),
                  pty, pty0, pst, pst0, pln, pln0, bs1, bs2, shx1, shx2) end.
  { cancel. }
  repeat match goal with |- context [(?P -* ?Q)] =>
    match P with data_at _ (tarray tschar _) _ _ => sep_apply (modus_ponens_wand P Q) end end.
  match goal with |- context [(?P -* ?Q)] => sep_apply (modus_ponens_wand P Q) end.
  sep_apply (derives_refl' _ _ (lits_sh_join e1 e2 Ers gv Je)).
  sep_apply (derives_refl' _ _ (cstring_share_join sh1 sh2 sh s base J)).
  change (lits_sh Ers gv) with (lits gv).
  match goal with |- context [vm_state ?gv ?U ?L ?js ?t ?stk] =>
    sep_apply (derives_refl (vm_state gv U L js t stk * lits gv * stdio gv * mem_mgr gv));
    fold (vmw gv U L js t stk) end.
  match goal with |- context [data_at Ews tParser ?P (gv _parser)] =>
  match goal with |- context [scanner_at gv base ?i ?j ?line] =>
  match goal with |- context [vmw gv ?U (fns ?cs ++ _) [] ?t ?stk] =>
    sep_apply (cstate_fold gv U sh s base cs ((v_classCompiler, false) :: ccs) [] true true i j line P t stk)
  end end end.
  clear Hent1 Hent2.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
  forward_if (PROP () LOCAL (lvar _token tToken v_token;
      lvar _classCompiler tClassCompiler v_classCompiler;
      lvar _className tToken v_className; gvars gv)
    SEP (cstate gv U sh s base cs ccs L true true i;
         data_at Tsh tToken (pty, (pst, (vint (Zlength bs1), pln))) v_className;
         data_at_ Tsh tToken v_token)) end.
  { call_error. entailer!. }
  { forward. entailer!. }
  (* beginScope *)
  clear_stale.
  fn_open_h.
  fn_cur_ck ltac:(fun H => apply (fn_chead_ok_sd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (d + 1)) in H; [| lia]).
  match goal with |- context [@data_at _ Tsh tCompiler (?en, (?f0, (?ty0, (?locs, (?lc, (?ups, ?sd)))))) cp] =>
    change (@data_at CompSpecs Tsh tCompiler _ cp) with
      (@data_at CompSpecs Tsh tCompiler (cvalv en f0 ty0 locs lc ups sd) cp);
    sep_apply (fn_sd_focus en f0 ty0 locs lc ups sd cp);
    forward_call (gv, cp, d); [cancel | unfold scanner_ok in *; rep_lia |];
    sep_apply (fn_sd_close en f0 ty0 locs lc ups cp (vint (d + 1)))
  end.
  unfold cvalv.
  fn_close_h.
  clear_stale.
  (* the local "super" *)
  call_synth ___stringlit_25 (bytes_of [115;117;112;101;114]).
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((cp, (_, (?lc2, _))), (f, ?n2)) :: r) ?ccs ?L true true ?i] =>
  match goal with |- context [data_at Tsh tToken (vint 19, (_, (_, ?ln))) v_token] =>
    forward_call (gv, U, sh, s, base, cp, d + 1, lc2, a, f, n2, r, ccs, L, i,
      v_token, Some (vint 19, (gv ___stringlit_25, (vint 5, ln)))) end end.
  { unfold tok_arg. entailer!. apply synth_tok_src'; auto. }
  Intros lc2.
  unfold tok_arg. Intros.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((cp, (_, (lc2, _))), (f, ?n2)) :: r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cp, d + 1, lc2, a, f, n2, r, ccs, L, i, 0) end.
  open_cpost.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, v_className,
      Some (pty, (pst, (vint (Zlength bs1), pln))), false) end.
  { unfold tok_arg. entailer!. eauto. }
  unfold tok_arg. Intros.
  open_cpost.
  call_emit.
  cls_open1_t.
  forward.
  match goal with |- context [crest ?gv ?U ?sh ?s ?base ?cs ?L ?i ?j ?line ?ps ?t ?stk] =>
    sep_apply (cls_close1 gv U sh s base cs v_classCompiler true ccs L true true i j line ps t stk (Vint Int.one)) end.
  match goal with |- context [data_at Tsh tToken ?v v_token] =>
    sep_apply (data_at_data_at_ Tsh tToken v v_token) end.
  match goal with |- context [cstate _ ?U3 _ _ _ ((?c3, (_, ?n3)) :: _) _ _ _ _ ?i3] =>
    Exists true U3 c3 n3 i3 end.
  entailer!. cd_grows.
  (* namedVariable(&className, false), the methods *)
  Intros hs U5 c5 n5 i7.
  clear_stale.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, i, v_className,
      Some (pty, (pst, (plen, pln))), false) end.
  { unfold tok_arg. entailer!. eauto. }
  unfold tok_arg. Intros.
  open_cpost.
  call_consume.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
  forward_loop (PROP () LOCAL (lvar _token tToken v_token;
       lvar _classCompiler tClassCompiler v_classCompiler;
       lvar _className tToken v_className; gvars gv)
      SEP (cpost gv U sh s base cs ccs L i;
           data_at Tsh tToken (pty, (pst, (plen, pln))) v_className;
           data_at_ Tsh tToken v_token))
    break: (PROP () LOCAL (lvar _token tToken v_token;
       lvar _classCompiler tClassCompiler v_classCompiler;
       lvar _className tToken v_className; gvars gv)
      SEP (cpost gv U sh s base cs ccs L i;
           data_at Tsh tToken (pty, (pst, (plen, pln))) v_className;
           data_at_ Tsh tToken v_token)) end.
  - entailer!. apply cstate_cpost.
  - open_cpost. fc_check 3.
    match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
      forward_if (EX b2 : bool, PROPx P (LOCALx (temp _t'5 (Val.of_bool b2) :: Q) (SEPx R))) end.
    + fc_check 39. forward.
      match goal with |- context [temp _t'6 (Val.of_bool ?b)] => Exists (negb b) end.
      entailer!.
      all: match goal with b : bool |- _ => destruct b; reflexivity end.
    + forward. Exists false. entailer!.
    + Intros b2.
      match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
        forward_if (PROPx P (LOCALx Q (SEPx R))) end.
      * forward. entailer!.
      * forward. cbranch.
      * call_cvoid0. cbranch.
  - open_cpost.
    call_consume. call_emit.
    (* endScope if the class has a superclass *)
    cls_open1_t.
    forward.
    { entailer!. destruct hs; simpl; auto. }
    match goal with |- context [crest ?gv ?U ?sh ?s ?base ?cs ?L ?i ?j ?line ?ps ?t ?stk] =>
      sep_apply (cls_close1 gv U sh s base cs v_classCompiler hs ccs L true true i j line ps t stk (Val.of_bool hs)) end.
    match goal with H : fst ?c6 = fst c5 |- _ =>
      destruct c6 as [cp6 [d6 [lc6 a6]]]; cbn [fst snd] in * end.
    subst cp6 d6 a6.
    match goal with H : fst c5 = cp |- _ => rewrite H in * end.
    match goal with H : fst (snd c5) = (if hs then _ else _) |- _ => rewrite H in * end.
    match goal with H : snd (snd (snd c5)) = a |- _ => rewrite H in * end.
    match goal with |- context [cstate _ ?U6 _ _ _ ((_, (_, ?n6)) :: _) _ _ _ _ ?i6] =>
    forward_if (EX lc7 : Z, EX n7 : Z, PROP (n6 <= n7) LOCAL (lvar _token tToken v_token;
         lvar _classCompiler tClassCompiler v_classCompiler;
         lvar _className tToken v_className; gvars gv)
        SEP (cstate gv U6 sh s base (((cp, (d, (lc7, a))), (f, n7)) :: r) ((v_classCompiler, hs) :: ccs) [] true true i6;
             data_at Tsh tToken (pty, (pst, (plen, pln))) v_className;
             data_at_ Tsh tToken v_token))%assert end.
    { case_bool.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((?cp, (?d, (?lc, ?a))), (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
        forward_call (gv, U, sh, s, base, cp, d, lc, a, f, n, r, ccs, L, i) end.
      all: try lia.
      Intros vr. destruct vr as [lc8 n8]. cbn [fst snd] in *.
      replace (d + 1 - 1) with d by lia.
      Exists lc8 n8. entailer!. }
    { case_bool. forward.
      match goal with |- context [cstate _ _ _ _ _ (((_, (_, (?lc7, _))), (_, ?n7)) :: _) _ _ _ _ _] =>
        Exists lc7 n7 end.
      entailer!. }
    (* pop the class compiler *)
    Intros lc7 n7.
    cls_open1_t.
    forward. forward.
    { cd_cls_ptr. }
    forward.
    match goal with |- context [crest ?gv ?U ?sh ?s ?base ?cs ?L ?i ?j ?line ?ps ?t ?stk] =>
      sep_apply (cls_close0 gv U sh s base cs ccs L true true i j line ps t stk) end.
    sep_apply (data_at_data_at_ Tsh tClassCompiler).
    sep_apply (data_at_data_at_ Tsh tToken (pty, (pst, (plen, pln))) v_className).
    match goal with |- context [cstate _ ?U6 _ _ _ ?cs6 _ _ _ _ ?i6] =>
      sep_apply (cstate_cpost' gv U U6 sh s base ((cp, (d, (lc, a)), (f, n)) :: r) cs6 ccs [] i i6) end.
    { cd_grows. }
    { simpl; repeat split; auto; lia. }
    { lia. }
    entailer!.
Qed.
