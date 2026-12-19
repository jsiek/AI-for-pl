(* The compiler bodies proved against the owner-approved spec changes of
   2026-12-18 (the head compiler's hinfo in the chain): addLocal,
   statement, markInitialized, endScope. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma body_addLocal : semax_body Vprog Gprog f_addLocal addLocal_spec.
Proof.
  start_function.
  open_head. chead_facts. hinfo_eq. simpl fst in *.
  forward. forward.
  forward_if.
  { sep_apply (cstate_close1p gv U sh s base (c, (d, (lc, a))) f n cs ccs L true true i
      j line ps t0 stk ty locs lc ups d a uc nm bs ls cap code lines vals vcap varr); auto.
    call_error. forward. Exists lc. entailer!.
    match goal with Hx : Int.repr lc = Int.repr _ |- _ =>
      apply repr_inj_signed in Hx; [| rep_lia | rep_lia] end.
    lia. }
  assert (Hlc : lc < 256) by (assert (lc <> 256) by (intro; subst; contradiction); lia).
  assert_PROP (field_compatible tCompiler [] c /\
      field_compatible (tarray tLocal 256) [] (field_address tCompiler (DOT _locals) c) /\
      field_compatible (tarray tUpv 256) [] (field_address tCompiler (DOT _upvalues) c)) as FCs
    by (sep_apply (comp_fc (cvalv (cur_ptr cs) f (vint ty) locs (vint lc) ups (vint d)) c); entailer!).
  destruct FCs as [FCc [FCl FCu]].
  forward. forward. forward. forward. forward. forward.
  match goal with |- context [temp _local ?v] => assert_PROP (v = loc_addr c lc) as Eloc end.
  { entailer!. unfold loc_addr. rewrite arr_field_address by (auto; lia).
    rewrite field_address_offset by auto with field_compatible.
    destruct c; try contradiction. simpl. f_equal. rewrite Ptrofs.add_assoc. f_equal.
    rewrite ptrofs_add_repr. reflexivity. }
  rewrite Eloc.
  assert_PROP (isptr base) as Hb.
  { unfold cstring. Intros.
    sep_apply (data_at_local_facts sh (tarray tschar (Zlength s + 1))). Intros.
    match goal with H : field_compatible _ _ base |- _ => destruct H end.
    entailer!. }
  assert_PROP (forall id s', In (id, s') lit_table -> isptr (gv id)) as Hlits
    by (sep_apply vmw_lits_isptr; entailer!).
  match goal with H : parser_in _ _ _ true true _ _ _ |- _ =>
    sep_apply (tok_arg_open gv s base t ot ps i j H Hb Hlits) end.
  Intros sh' tv.
  match goal with |- context [data_at Tsh tCompiler (?en, (?f0, (?ty0, (?locs0, (?lc0, (?ups0, ?sd0)))))) c] =>
    sep_apply (loc_open en f0 ty0 locs0 lc0 ups0 sd0 c lc tv
                 (Vint (Int.neg (Int.repr 1))) (Vint Int.zero) ltac:(lia) ltac:(auto)) end. Intros.
  match goal with H : field_address tLocal (DOT _name) _ = _ |- _ => rename H into HNm end.
  forward_call (sh', loc_addr c lc, t, tv).
  all: try (split; [assumption | match goal with H : tok_typed _ |- _ => unfold tok_typed in H; destruct tv as [? [? [? ?]]]; exact H end]).
  1: { entailer!.
       assert (Hl : isptr (loc_addr c lc)) by (match goal with H : field_compatible tLocal _ (loc_addr c lc) |- _ => destruct H; auto end).
       assert (Ht : isptr t) by (match goal with H : field_compatible tToken _ t |- _ => destruct H; auto end).
       destruct (loc_addr c lc); try contradiction. destruct t; try contradiction.
       simpl. rewrite ?Ptrofs.add_zero. try reflexivity. }
  match goal with |- context [(data_at sh' tToken tv t -* ?Q)] =>
    sep_apply (modus_ponens_wand (data_at sh' tToken tv t) Q) end.
  Intros.
  forward. forward.
  match goal with |- context [(?P -* ?Q)] => sep_apply (modus_ponens_wand P Q) end.
  match goal with H : exists o, tok_src _ _ _ tv o |- _ => destruct H as [o0 Ho0] end.
  rewrite ?add_repr.
  unfold cvalv.
  Exists (lc + 1).
  assert (Hl1 : lc <= lc + 1) by lia. assert (Hl2 : 2 <= lc + 1) by lia.
  entailer!.
  eapply derives_trans; [| apply (cstate_close1p gv U sh s base (c, (d, (lc + 1, a))) f _ cs ccs L true true i
    j line ps t0 stk ty
    (upd_Znth lc locs (locv tv (Vint (Int.neg (Int.repr 1))) (Vint Int.zero)))
    (lc + 1) ups d a uc nm bs ls cap code lines vals vcap varr); auto].
  2: { unfold chead_ok. rewrite Zlength_upd_Znth.
       match goal with Hz : 0 <= ty <= 3 /\ _ |- _ => decompose [and] Hz end.
       repeat split; auto; try lia.
       - unfold loc_depth. rewrite upd_Znth_diff by lia. auto.
       - intros a0 Ha. destruct (zeq a0 lc) as [-> | Hne].
         + rewrite upd_Znth_same by lia. unfold local_in, locv.
           split; [exists o0; apply tok_src_text; auto | split; simpl; auto].
         + rewrite upd_Znth_diff by lia. auto with zarith. }
  cancel.
Qed.

(* ---------- a lent function back into the list ---------- *)

Lemma vmw_unlend : forall gv U L1 f js t stk ar uc nm bs ls cap code lines vals vcap varr,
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

(* ---------- the head's hinfo changed ---------- *)

Lemma chead_ok_sd : forall gv U s base i n f c d lc a ty locs ups uc bs d',
  chead_ok gv U s base i n f (c, (d, (lc, a))) ty locs lc ups d a uc bs ->
  0 <= d' <= i + 1 ->
  chead_ok gv U s base i n f (c, (d', (lc, a))) ty locs lc ups d' a uc bs.
Proof. unfold chead_ok. intros. simpl snd in *. intuition. Qed.

Lemma chead_ok_lc : forall gv U s base i n f c d lc a ty locs ups uc bs lc',
  chead_ok gv U s base i n f (c, (d, (lc, a))) ty locs lc ups d a uc bs ->
  1 <= lc' <= lc ->
  chead_ok gv U s base i n f (c, (d, (lc', a))) ty locs lc' ups d a uc bs.
Proof.
  unfold chead_ok. intros. simpl snd in *. decompose [and] H.
  repeat split; auto; try lia. intros a0 Ha0.
  match goal with Hl : forall a, 0 <= a < lc -> local_in _ _ _ _ |- _ => apply Hl; lia end.
Qed.

(* the opened head, its hinfo matched to the fields *)
Ltac open_h := open_head; chead_facts; hinfo_eq; simpl fst in *.

(* close the opened head with the chead_ok fact of its current fields *)
Ltac close_h :=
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

(* apply tac to the chead_ok fact of the opened head's current fields *)
Ltac cur_ck tac :=
  match goal with |- context [@data_at _ Tsh tCompiler (_, (_, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) _] =>
  match goal with H : chead_ok _ _ _ _ _ _ _ _ ty locs lc ups sd _ _ _ |- _ => tac H end end.

(* the depth of a local below localCount is an int; its flag a bool *)
Lemma local_depth_int : forall gv s base (l : reptype tLocal),
  local_in gv s base l -> exists x, loc_depth l = Vint x.
Proof.
  intros gv s base [nm [d cp]] [_ [Hd _]]. unfold loc_depth. simpl.
  destruct d; try contradiction. eauto.
Qed.

Lemma local_cap_bool : forall gv s base (l : reptype tLocal),
  local_in gv s base l -> snd (snd l) = Vint Int.zero \/ snd (snd l) = Vint Int.one.
Proof.
  intros gv s base [nm [d cp]] [_ [_ Hc]]. simpl.
  destruct cp; try contradiction. simpl in Hc.
  destruct (Int.eq_dec i Int.zero) as [->|E0]; auto.
  destruct (Int.eq_dec i Int.one) as [->|E1]; auto.
  exfalso. destruct Hc as [Hc | Hc]; subst; auto.
Qed.

(* ---------- beginScope on the head ---------- *)

Lemma sd_focus : forall (en f ty : val) (locs : list (reptype tLocal)) (lc : val)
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

Lemma all_inst {A : Type} (P : A -> mpred) (x : A) : allp P |-- P x.
Proof. apply allp_left with x. apply derives_refl. Qed.

Lemma sd_close : forall (en f ty : val) (locs : list (reptype tLocal)) (lc : val)
    (ups : list (reptype tUpv)) (c v : val),
  field_at Ews tCompiler (DOT _scopeDepth) v c *
  (ALL sd' : val, field_at Ews tCompiler (DOT _scopeDepth) sd' c -*
     data_at Tsh tCompiler (cvalv en f ty locs lc ups sd') c) |--
  data_at Tsh tCompiler (cvalv en f ty locs lc ups v) c.
Proof.
  intros. sep_apply (all_inst (fun sd' : val => field_at Ews tCompiler (DOT _scopeDepth) sd' c -*
     data_at Tsh tCompiler (cvalv en f ty locs lc ups sd') c) v).
  first [apply modus_ponens_wand | rewrite sepcon_comm; apply modus_ponens_wand].
Qed.

(* the head after a cpost: destruct its pair and identify it with the old *)
Ltac dhead_subst :=
  match goal with |- context [cstate _ _ _ _ _ ((?c, (_, _)) :: _) _ _ _ _ _] =>
    is_var c; let cp := fresh "cp" in let d := fresh "d" in let lc := fresh "lc" in
    let a := fresh "a" in destruct c as [cp [d [lc a]]]; cbn [fst snd] in *;
    try subst cp; try subst d; try subst a end.

(* a match that returned true consumed a token: the scanner advanced *)
Ltac use_strict := repeat match goal with
  | H : true = true -> 0 <= ?t < 38 -> _ |- _ => specialize (H eq_refl ltac:(lia))
  | H : true = true -> _ |- _ => specialize (H eq_refl)
  end.

Ltac call_endscope :=
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((?cp, (?d, (?lc, ?a))), (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cp, d, lc, a, f, n, r, ccs, L, i) end;
  [ try lia .. | let vr := fresh "vr" in let lc' := fresh "lc" in let n' := fresh "n" in
                  Intros vr; destruct vr as [lc' n']; cbn [fst snd] in *;
                  rewrite ?Z.add_simpl_r ].


(* ---------- statement ---------- *)

Lemma body_statement : semax_body Vprog Gprog f_statement statement_spec.
Proof.
  start_function. cstart. dhead.
  assert_PROP (0 <= d <= i + 1 /\ 1 <= lc <= 256 /\ a <= i + 1 /\ 0 <= i /\
               i < Int.max_signed /\ 0 <= n) as Hb
    by (sep_apply cstate_hfacts; entailer!).
  fc_match 31.
  forward_if (PROP () LOCAL (gvars gv)
    SEP (cpost gv U sh s base (((cp, (d, (lc, a))), (f, n)) :: r) ccs L i)).
  - case_bool. call_cvoid0. cbranch.
  - case_bool. fc_match 26. forward_if.
    + case_bool. use_strict.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base (((?cp, (?d, (?lc, ?a))), (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
        forward_call (gv, U, sh, s, base, cp, d, lc, a, f, n, r, ccs, L, i) end.
      all: try (split; [auto | lia]).
      open_cpost. cbranch.
    + case_bool. fc_match 28. forward_if.
      * case_bool. call_cvoid0. cbranch.
      * case_bool. fc_match 32. forward_if.
        -- case_bool. call_cvoid0. cbranch.
        -- case_bool. fc_match 37. forward_if.
           ++ case_bool. call_cvoid0. cbranch.
           ++ case_bool. fc_match 2. forward_if.
              ** case_bool. use_strict.
                 match goal with |- context [cstate _ _ _ _ _ _ _ _ true true ?ii] =>
                   assert_PROP (ii < Int.max_signed) by (sep_apply cstate_hfacts; entailer!) end.
                 open_h.
                 cur_ck ltac:(fun H => apply (chead_ok_sd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (d + 1)) in H; [| lia]).
                 change (@data_at CompSpecs Tsh tCompiler _ cp) with
                   (@data_at CompSpecs Tsh tCompiler (cvalv (cur_ptr r) f (vint ty) locs (vint lc) ups (vint d)) cp).
                 sep_apply (sd_focus (cur_ptr r) f (vint ty) locs (vint lc) ups (vint d) cp).
                 forward_call (gv, cp, d).
                 1: cancel.
                 all: try rep_lia.
                 sep_apply (sd_close (cur_ptr r) f (vint ty) locs (vint lc) ups cp (vint (d + 1))).
                 unfold cvalv.
                 close_h.
                 call_cvoid0. dhead_subst.
                 call_endscope.
                 cbranch.
              ** case_bool. call_cvoidpv. cbranch.
  - forward.
Qed.

(* ---------- markInitialized ---------- *)

Lemma local_in_upd_depth : forall gv s base (locs : list (reptype tLocal)) lc d,
  (forall a, 0 <= a < lc -> local_in gv s base (Znth a locs)) -> 1 <= lc <= Zlength locs ->
  forall a, 0 <= a < lc -> local_in gv s base (Znth a (upd_Znth (lc - 1) locs
    (fst (Znth (lc - 1) locs), (vint d, snd (snd (Znth (lc - 1) locs)))))).
Proof.
  intros gv s base locs lc d Hl Hlc a0 Ha0.
  destruct (zeq a0 (lc - 1)) as [-> | Hne].
  - rewrite upd_Znth_same by lia. specialize (Hl (lc - 1) ltac:(lia)).
    unfold local_in in *. destruct (Znth (lc - 1) locs) as [nm0 [d0 cp0]].
    simpl. destruct Hl as [? [? ?]]. split; [auto | split; [simpl; auto | auto]].
  - rewrite upd_Znth_diff by lia. auto.
Qed.

Lemma body_markInitialized : semax_body Vprog Gprog f_markInitialized markInitialized_spec.
Proof.
  start_function.
  open_h.
  forward. forward.
  forward_if.
  { forward. close_h. entailer!. }
  assert (Hd : 0 < d) by (assert (d <> 0) by (intro; subst; contradiction); lia).
  assert (Hlc : 2 <= lc) by auto.
  assert_PROP (field_compatible tCompiler [] c) as Hfc by entailer!.
  forward. forward. forward. forward. forward.
  forward.
  match goal with |- context [@data_at _ Tsh tCompiler (_, (_, (_, (?locs', _)))) _] =>
  match goal with H : chead_ok ?gv ?U ?s ?base ?i ?n ?f ?c ?ty locs ?lc ?ups ?sd ?ar ?uc ?bs |- _ =>
    assert (chead_ok gv U s base i n f c ty locs' lc ups sd ar uc bs) end end.
  { match goal with H : chead_ok _ _ _ _ _ _ _ _ _ locs _ _ _ _ _ _ |- _ =>
      unfold chead_ok in H |- *; decompose [and] H end.
    rewrite ?Zlength_upd_Znth.
    repeat split; auto; try lia.
    all: try (unfold loc_depth in *; rewrite upd_Znth_diff; [assumption | lia | lia | lia]).
    all: apply local_in_upd_depth; auto; lia. }
  close_h.
  all: try forward.
  all: try entailer!.
Qed.

(* ---------- endScope ---------- *)

Ltac canon_z :=
  match goal with |- context [@Znth ?A ?dd ?k ?ls] =>
    let z := constr:(Znth k ls) in
    change (@Znth A dd k ls) with z;
    match goal with H : fst (snd (@Znth ?A2 ?d2 ?k2 ?ls2)) = Vint _ |- _ =>
      change (@Znth A2 d2 k2 ls2) with z in H end;
    destruct (Znth k ls) as [? [? ?]]; simpl in *; subst; simpl end.

Ltac canon_loc k ls :=
  let z := constr:(Znth k ls) in
  repeat match goal with
  | |- context [@Znth ?A ?dd k ls] => progress change (@Znth A dd k ls) with z
  | H : context [@Znth ?A ?dd k ls] |- _ => progress change (@Znth A dd k ls) with z in H
  end.

Ltac cap_tc4 :=
  entailer!;
  match goal with |- context [@Znth ?A ?dd ?k ?ls] =>
    canon_loc k ls;
    destruct (Znth k ls) as [? [? ?]]; simpl in *; subst; simpl; auto end.

Ltac depth_tc4 :=
  entailer!;
  match goal with |- context [@Znth ?A ?dd ?k ?ls] =>
    let z := constr:(Znth k ls) in
    change (@Znth A dd k ls) with z;
    match goal with H : fst (snd (@Znth ?A2 ?d2 ?k2 ?ls2)) = Vint _ |- _ =>
      change (@Znth A2 d2 k2 ls2) with z in H end;
    destruct (Znth k ls) as [? [? ?]]; simpl in *; subst; simpl; auto end.

Lemma body_endScope : semax_body Vprog Gprog f_endScope endScope_spec.
Proof.
  start_function.
  assert_PROP (i < Int.max_signed) as Him by (sep_apply cstate_hfacts; entailer!).
  open_h.
  cur_ck ltac:(fun H => apply (chead_ok_sd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (d - 1)) in H; [| lia]).
  forward. forward. forward. forward.
  all: try solve [entailer!; rep_lia].
  rewrite ?sub_repr.
  close_h.
  forward_loop (EX lc1 : Z, EX n1 : Z,
      PROP (1 <= lc1 <= lc; n <= n1)
      LOCAL (gvars gv)
      SEP (cstate gv U sh s base (((c, (d - 1, (lc1, a))), (f, n1)) :: cs) ccs L true true i))
    break: (EX lc1 : Z, EX n1 : Z,
      PROP (1 <= lc1 <= lc; n <= n1)
      LOCAL (gvars gv)
      SEP (cstate gv U sh s base (((c, (d - 1, (lc1, a))), (f, n1)) :: cs) ccs L true true i)).
  { Exists lc n. entailer!. }
  { Intros lc1 n1.
    open_h.
    forward. forward.
    forward_if (EX b : bool, PROP (b = true -> 2 <= lc1)
       LOCAL (temp _t'1 (Val.of_bool b); gvars gv)
       SEP (cstate gv U sh s base (((c, (d - 1, (lc1, a))), (f, n1)) :: cs) ccs L true true i)).
    - forward. forward. forward.
      match goal with Hl : forall a, 0 <= a < lc1 -> local_in _ _ _ (Znth a ?locs) |- _ =>
        destruct (local_depth_int _ _ _ _ (Hl (lc1 - 1) ltac:(lia))) as [x Hx] end.
      unfold loc_depth in Hx.
      forward; [ try solve [depth_tc4] .. ].
      forward. forward.
      forward.
      Exists (Int.lt (Int.repr (d - 1)) x).
      close_h.
      entailer!.
      split.
      2: { canon_z. destruct (Int.lt _ _); reflexivity. }
      intros Hb. destruct (zeq lc1 1) as [E | E]; [| lia]. subst lc1.
        exfalso.
        match goal with Hz : loc_depth (Znth 0 _) = vint 0 |- _ =>
          unfold loc_depth in Hz;
          assert (Hx0 : Vint x = vint 0) by (rewrite <- Hx; exact Hz); inv Hx0 end.
        unfold Int.lt in Hb. rewrite !Int.signed_repr in Hb by rep_lia.
        destruct (zlt _ _); [lia | discriminate].
    - forward. Exists false.
      close_h.
      entailer!.
    - Intros b. destruct b.
      + forward_if; [ | dead_br].
        assert (H2l : 2 <= lc1) by auto.
        open_h.
        forward. forward. forward.
        match goal with Hl : forall a, 0 <= a < lc1 -> local_in _ _ _ (Znth a ?locs) |- _ =>
          destruct (local_cap_bool _ _ _ _ (Hl (lc1 - 1) ltac:(lia))) as [Hcp | Hcp];
          forward; [ try solve [cap_tc4] .. ];
          canon_loc (lc1 - 1) locs;
          destruct (Znth (lc1 - 1) locs) as [nmz [dpz cpz]] eqn:Ezz;
          cbv beta iota zeta in *; simpl in Hcp; subst cpz end.
        * close_h.
          forward_if (EX n2 : Z, PROP (n1 <= n2) LOCAL (gvars gv)
            SEP (cstate gv U sh s base (((c, (d - 1, (lc1, a))), (f, n2)) :: cs) ccs L true true i)).
          { dead_br. }
          { call_emit. Exists (n1 + 1). entailer!. }
          Intros n2.
          open_h.
          cur_ck ltac:(fun H => apply (chead_ok_lc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (lc1 - 1)) in H; [| lia]).
          forward. forward. forward. forward. rewrite ?sub_repr.
          close_h.
          Exists (lc1 - 1) n2. entailer!.
        * close_h.
          forward_if (EX n2 : Z, PROP (n1 <= n2) LOCAL (gvars gv)
            SEP (cstate gv U sh s base (((c, (d - 1, (lc1, a))), (f, n2)) :: cs) ccs L true true i)).
          { call_emit. Exists (n1 + 1). entailer!. }
          { dead_br. }
          Intros n2.
          open_h.
          cur_ck ltac:(fun H => apply (chead_ok_lc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (lc1 - 1)) in H; [| lia]).
          forward. forward. forward. forward. rewrite ?sub_repr.
          close_h.
          Exists (lc1 - 1) n2. entailer!.
      + forward_if; [dead_br | ].
        forward. Exists lc1 n1. entailer!. }
  Intros lc1 n1. Exists lc1 n1. entailer!.
Qed.

