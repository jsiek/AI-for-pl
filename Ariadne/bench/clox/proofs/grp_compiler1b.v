(* Proofs of the compiler group, continued from grp_compiler.v (split for
   the build's time limit): statements, declarations, variables, super,
   dot, number. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.


Lemma body_whileStatement : semax_body Vprog Gprog f_whileStatement whileStatement_spec.
Proof.
  start_function. cstart. get_n. read_count.
  unfold chunk_val; cbv beta iota zeta.
  match goal with H : Zlength ?bs = ?n |- context [temp _ (vint (Zlength ?bs))] => rewrite H end.
  call_consume. call_cvoidpv. call_consume.
  call_jump. all: side1.
  call_emit. call_cvoidpv.
  call_loop. all: side1.
  call_patch. all: side1.
  call_emit. cfinish.
Qed.

Lemma body_returnStatement : semax_body Vprog Gprog f_returnStatement returnStatement_spec.
Proof.
  start_function. cstart. read_type.
  forward_if (PROP () LOCAL (gvars gv)
    SEP (cstate gv U sh s base ((c, (f, n)) :: r) ccs L true true i)).
  - call_error. entailer!.
  - forward. entailer!.
  - fc_match 8. forward_if.
    + case_bool.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
        forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i) end.
      let n' := fresh "n" in Intros n'.
      cbranch.
    + case_bool. read_type.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
      forward_if (PROP () LOCAL (gvars gv)
        SEP (cstate gv U sh s base cs ccs L true true i)) end.
      * call_error. entailer!.
      * forward. entailer!.
      * call_cvoidpv. call_consume. call_emit. cbranch.
Qed.

Lemma body_block : semax_body Vprog Gprog f_block block_spec.
Proof.
  start_function. cstart.
  forward_loop (PROP () LOCAL (gvars gv) SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i))
    break: (PROP () LOCAL (gvars gv) SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i)).
  - entailer!. apply cstate_cpost.
  - open_cpost. fc_check 3.
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
    forward_if (EX b2 : bool, PROP () LOCAL (temp _t'2 (Val.of_bool b2); gvars gv)
       SEP (cstate gv U sh s base cs ccs L pv true i)) end.
    + fc_check 39. forward.
      match goal with |- context [temp _t'3 (Val.of_bool ?b)] => Exists (negb b) end.
      entailer!.
      all: match goal with b : bool |- _ => destruct b; reflexivity end.
    + forward. Exists false. entailer!.
    + let b2 := fresh "b" in Intros b2.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L ?pv true ?i] =>
      forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L pv true i)) end.
      * forward. entailer!.
      * forward. cbranch.
      * call_cvoidpv. cbranch.
  - open_cpost. call_consume. cfinish.
Qed.

Ltac cpost_fin := cpost_fin_any.

Lemma body_argumentList : semax_body Vprog Gprog f_argumentList argumentList_spec.
Proof.
  start_function. cstart. forward.
  fc_check 1.
  forward_if (EX k : Z, PROP (0 <= k <= Byte.max_unsigned) LOCAL (temp _argCount (vint k); gvars gv)
     SEP (cpost_e gv U sh s base ((c, (f, n)) :: r) ccs L i)).
  - forward_loop (EX k : Z, PROP (0 <= k <= Byte.max_unsigned) LOCAL (temp _argCount (vint k); gvars gv)
        SEP (cpost_e gv U sh s base ((c, (f, n)) :: r) ccs L i))
      continue: (EX k : Z, PROP (0 <= k <= Byte.max_unsigned) LOCAL (temp _argCount (vint k); gvars gv)
        SEP (cpost_e gv U sh s base ((c, (f, n)) :: r) ccs L i))
      break: (EX k : Z, PROP (0 <= k <= Byte.max_unsigned) LOCAL (temp _argCount (vint k); gvars gv)
        SEP (cpost_e gv U sh s base ((c, (f, n)) :: r) ccs L i)).
    + Exists 0. entailer!. apply cstate_cpost_e.
    + let k := fresh "k" in Intros k. open_cpost. call_cvoidpv.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
      match goal with |- context [temp _argCount (vint ?k)] =>
      forward_if (PROP () LOCAL (temp _argCount (vint k); gvars gv)
        SEP (cstate gv U sh s base cs ccs L true true i)) end end.
      * call_error. entailer!.
      * forward. entailer!.
      * forward.
        Exists (Zbits.Zzero_ext 8 (Int.unsigned (Int.repr (k + 1)))).
        entailer!. apply zext8_range. cpost_fin.
    + let k := fresh "k" in Intros k. open_cpost. fc_match 4.
      forward_if.
      * case_bool. forward. Exists k. entailer!. cpost_fin.
      * case_bool. forward. Exists k. entailer!. cpost_fin.
    + unfold POSTCONDITION, abbreviate. simpl RA_normal.
      let k := fresh "k" in Intros k.
      match goal with |- _ |-- fun a => EX x : Z, @?B x a =>
        apply derives_trans with (EX x : Z, B x);
        [ Exists k; entailer! | apply derives_refl ] end.
  - case_bool. forward. Exists 0. entailer!. apply cstate_cpost_e.
  - let k := fresh "k" in Intros k. open_cpost. call_consume.
    forward. Exists k. entailer!. cpost_fin.
Qed.

Lemma body_call_ : semax_body Vprog Gprog f_call_ call__spec.
Proof.
  start_function. cstart.
  forward_call (gv, U, sh, s, base, ((c, (f, n)) :: r), ccs, L, i).
  let a := fresh "a" in Intros a. open_cpost.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L true true ?i] =>
  match goal with |- context [temp _argCount (vint ?a)] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, i, 28, a) end end.
  cfinish.
Qed.

Lemma body_declaration : semax_body Vprog Gprog f_declaration declaration_spec.
Proof.
  start_function. cstart.
  fc_match 23.
  forward_if (PROP () LOCAL (gvars gv) SEP (cpost gv U sh s base ((c, (f, n)) :: r) ccs L i)).
  - case_bool. call_cvoid0. cbranch.
  - case_bool. fc_match 27. forward_if.
    + case_bool. call_cvoid0. cbranch.
    + case_bool. fc_match 36. forward_if.
      * case_bool. call_cvoid0. cbranch.
      * case_bool. call_cvoidpv. cbranch.
  - open_cpost. open_cstate. destruct pm; try contradiction.
    forward. close_cstate_L L.
    forward_if.
    + call_cvoid0. cfinish.
    + cfinish.
Qed.

Ltac cpost_fin2 := cpost_fin_any.

Ltac open_cur := open_cstate;
  match goal with |- context [data_at Ews tParser ((?ct, _), _) _] =>
    is_var ct; destruct ct; try contradiction end.
Ltac open_prev := open_cstate;
  match goal with |- context [data_at Ews tParser (_, ((?pt, _), _)) _] =>
    is_var pt; destruct pt; try contradiction end.

Lemma body_synchronize : semax_body Vprog Gprog f_synchronize synchronize_spec.
Proof.
  start_function.
  open_cstate. forward.
  match goal with H : parser_in ?gv ?s ?base ?pv ?cv ?i ?j _ |- context [data_at Ews tParser ?ps (?gv _parser)] =>
    assert (parser_in gv s base pv cv i j ps)
      by (revert H; unfold parser_in; simpl; intros [? [? ?]]; split; [auto | split; [left; reflexivity | auto]])
  end.
  close_cstate.
  forward_loop (EX i' : Z, PROP (i <= i') LOCAL (gvars gv)
      SEP (cstate gv U sh s base cs ccs L true true i'))
    break: (EX i' : Z, PROP (i <= i') LOCAL (gvars gv)
      SEP (cstate gv U sh s base cs ccs L true true i')).
  - Exists i. entailer!.
  - let i' := fresh "i" in Intros i'.
    open_cur. forward. close_cstate.
    match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L true true i)) end.
    + forward. entailer!.
    + forward. match goal with |- context [cstate _ _ _ _ _ _ _ _ true true ?i] => Exists i end. entailer!.
    + open_prev. forward. close_cstate.
      match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
      forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L true true i)) end.
      * forward. entailer!. cpost_fin2.
      * forward. entailer!.
      * open_cur. forward. close_cstate.
        match goal with |- context [temp _t'1 (Vint ?x)] =>
          replace (Vint x) with (vint (Int.signed x)) by (rewrite Int.repr_signed; auto) end.
        match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
        forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L true true i)) end.
        all: try (solve [repeat forward; entailer!; cpost_fin2]).
        all: try (solve [forward; entailer!]).
        call_advance.
        match goal with |- context [cstate _ _ _ _ _ _ _ _ true true ?i2] => Exists i2 end.
        entailer!.
  - let i' := fresh "i" in Intros i'. forward. entailer!. cpost_fin2.
Qed.

(* ---------- patchJump: writing into the head function's code ---------- *)

Lemma upd_code : forall a bs b k, 0 <= a < Zlength bs ->
  upd_Znth a (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef k) (Vint (Int.repr b)) =
  map (fun b => Vint (Int.repr b)) (upd_Znth a bs b) ++ Zrepeat Vundef k.
Proof.
  intros. rewrite upd_Znth_app1 by (rewrite Zlength_map; lia).
  rewrite <- upd_Znth_map. reflexivity.
Qed.

Lemma chunk_heap_unfold : forall bs ls cap code lines vals vcap varr, cap <> 0 ->
  chunk_heap bs ls cap code lines vals vcap varr =
  (!! (Zlength ls = Zlength bs /\ Zlength bs <= cap <= Int.max_signed /\
      Forall (fun b => 0 <= b <= Byte.max_unsigned) bs /\
      Forall (fun l => Int.min_signed <= l <= Int.max_signed) ls) &&
  (malloc_token Ews (tarray tuchar cap) code *
   data_at Ews (tarray tuchar cap)
     (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs)) code *
   (malloc_token Ews (tarray tint cap) lines *
    data_at Ews (tarray tint cap)
      (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap - Zlength ls)) lines *
    varray_heap vals vcap varr)))%logic.
Proof.
  intros. unfold chunk_heap. rewrite if_false by auto.
  apply pred_ext; normalize; entailer!; cancel.
Qed.

Lemma chunk_heap_upd : forall bs ls cap code lines vals vcap varr a b,
  cap <> 0 -> 0 <= a < Zlength bs -> 0 <= b <= Byte.max_unsigned ->
  Zlength ls = Zlength bs -> Zlength bs <= cap <= Int.max_signed ->
  Forall (fun b => 0 <= b <= Byte.max_unsigned) bs ->
  Forall (fun l => Int.min_signed <= l <= Int.max_signed) ls ->
  malloc_token Ews (tarray tuchar cap) code *
  data_at Ews (tarray tuchar cap)
     (upd_Znth a (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs))
        (Vint (Int.repr b))) code *
  (malloc_token Ews (tarray tint cap) lines *
   data_at Ews (tarray tint cap)
     (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap - Zlength ls)) lines *
   varray_heap vals vcap varr)
  |-- chunk_heap (upd_Znth a bs b) ls cap code lines vals vcap varr.
Proof.
  intros. rewrite chunk_heap_unfold by auto. rewrite upd_code by auto.
  rewrite upd_Znth_Zlength by lia.
  entailer!. apply Forall_upd_Znth; auto.
Qed.

Lemma chead_ok_upd : forall gv U s base i n f c ty locs lc ups sd ar uc bs a b,
  0 <= a < Zlength bs ->
  chead_ok gv U s base i n f c ty locs lc ups sd ar uc bs ->
  chead_ok gv U s base i n f c ty locs lc ups sd ar uc (upd_Znth a bs b).
Proof.
  unfold chead_ok; intros. rewrite upd_Znth_Zlength by lia. tauto.
Qed.

Lemma uns_zext8 : forall x, 0 <= Int.unsigned (Int.zero_ext 8 x) <= Byte.max_unsigned.
Proof.
  intros. rewrite Int.zero_ext_mod by (cbn; lia).
  pose proof (Z.mod_pos_bound (Int.unsigned x) (two_p 8)). change (two_p 8) with 256 in *. rep_lia.
Qed.

Lemma chunk_val_upd : forall bs a x ls cap code lines vals vcap varr, 0 <= a < Zlength bs ->
  chunk_val (upd_Znth a bs x) ls cap code lines vals vcap varr = chunk_val bs ls cap code lines vals vcap varr.
Proof. intros. unfold chunk_val. rewrite upd_Znth_Zlength by lia. reflexivity. Qed.

Ltac code_addr :=
  match goal with |- context [data_at Ews tChunk _ (field_address tFunction (DOT _chunk) ?f)] =>
  assert_PROP (offset_val 8 (field_address tFunction (DOT _chunk) f) =
               field_address tChunk (DOT _code) (field_address tFunction (DOT _chunk) f));
  [ entailer!; rewrite (field_address_offset tChunk) by auto with field_compatible; reflexivity | ]
  end.

(* store one byte of the jump operand into the head function's code *)
Ltac store_one :=
  lazymatch goal with |- context [cstate ?gv ?U ?sh ?s ?base ((?c, (?f, ?n)) :: ?r) ?ccs ?L ?pv ?cv ?i] =>
    forward_call (gv, U, sh, s, base, c, f, n, r, ccs, L, pv, cv, i) end;
  open_head; open_chunk; chead_facts;
  lazymatch goal with |- context [chunk_heap ?bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
    assert (cap <> 0) by lia;
    rewrite (chunk_heap_unfold bs ls cap code lines vals vcap varr) by auto; Intros;
    code_addr; forward;
    unfold chunk_val at 1; cbv beta iota zeta;
    forward;
    lazymatch goal with |- context [upd_Znth ?a _ (Vint ?X)] =>
      replace (Vint X) with (Vint (Int.repr (Int.unsigned X))) by (rewrite Int.repr_unsigned; auto);
      sep_apply (chunk_heap_upd bs ls cap code lines vals vcap varr a (Int.unsigned X));
      try (solve [auto | lia | apply uns_zext8 | tauto]);
      lazymatch goal with H : chead_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bs |- _ =>
        apply (chead_ok_upd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a (Int.unsigned X)) in H; [| lia] end;
      rewrite <- (chunk_val_upd bs a (Int.unsigned X) ls cap code lines vals vcap varr) by lia
    end
  end;
  close_chunk.

Lemma body_patchJump : semax_body Vprog Gprog f_patchJump patchJump_spec.
Proof.
  start_function.
  read_count.
  unfold chunk_val; cbv beta iota zeta.
  match goal with H : Zlength ?bs = ?n |- context [temp _ (vint (Zlength ?bs))] => rewrite H end.
  forward.
  forward_if (PROP () LOCAL (temp _jump (vint (n - a - 2)); temp _offset (vint a); gvars gv)
    SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i)).
  - call_error. entailer!.
  - forward. entailer!.
  - clear - H H0. store_one.
    clear - H H0. store_one.
    entailer!.
Qed.

Lemma body_variable : semax_body Vprog Gprog f_variable variable_spec.
Proof.
  start_function.
  assert_PROP (field_compatible tParser [] (gv _parser)) as FC.
  { unfold cstate. Intros j line ps t stk. entailer!. }
  forward_call (gv, U, sh, s, base, cs, ccs, L, i,
    field_address tParser (DOT _previous) (gv _parser), @None (reptype tToken), ca).
  - apply prop_right. simpl. rewrite field_address_offset by auto with field_compatible.
    destruct ca; reflexivity.
  - instantiate (Frame := []). unfold tok_arg. simpl. entailer!.
  - unfold tok_arg. entailer!.
Qed.

Lemma rules_prec : forall gv,
  Forall (fun r : val * (val * val) => exists p, snd (snd r) = vint p /\ 0 <= p <= 9) (rules_init gv).
Proof.
  intros. unfold rules_init.
  repeat (apply Forall_cons; [eexists; split; [reflexivity | lia] |]). apply Forall_nil.
Qed.

Lemma body_binary : semax_body Vprog Gprog f_binary binary_spec.
Proof.
  start_function.
  open_cstate.
  match goal with H : parser_in _ _ _ true _ _ _ _ |- _ =>
    assert (Hk := H); unfold parser_in in Hk; simpl in Hk;
    destruct Hk as [_ [_ [_ [_ [[o [Hsrc _]] _]]]]] end.
  destruct Hsrc as [[k [Hk1 Hk2]] _]. subst pty.
  forward.
  forward_call (gv, k, Ews, rules_init gv).
  forward.
  all: match goal with |- context [@Znth ?A ?d ?kk (rules_init ?g)] =>
    assert (HIn : In (@Znth A d kk (rules_init g)) (rules_init g))
      by (apply Znth_In; change (Zlength (rules_init g)) with 40; lia);
    pose proof (rules_prec g) as HF;
    forget (@Znth A d kk (rules_init g)) as rk end;
    destruct rk as [r1 [r2 r3]];
    rewrite Forall_forall in HF;
    destruct (HF _ HIn) as [p [Hp1 Hp2]]; simpl in Hp1; subst r3;
    cbv beta iota zeta.
  { entailer!. }
  close_cstate. cstart.
  match goal with |- context [cstate ?gv ?U ?sh ?s ?base ?cs ?ccs ?L true true ?i] =>
    forward_call (gv, U, sh, s, base, cs, ccs, L, true, i, p + 1) end.
  open_cpost.
  forward_if.
  all: try (solve [first [call_emit | call_emits]; cbranch]).
  all: try (solve [cbranch]).
Qed.

Lemma body_this_ : semax_body Vprog Gprog f_this_ this__spec.
Proof.
  start_function.
  unfold cstate. Intros j line ps t stk.
  forward.
  { destruct ccs as [|[c0 hs] ccs']; simpl classes; [entailer! | Intros; entailer!]. }
  forward_if (PROP () LOCAL (gvars gv) SEP (cstate gv U sh s base cs ccs L true true i)).
  - destruct ccs as [|[c0 hs] ccs']; simpl classes; [entailer! | Intros; entailer!].
  - close_cstate. call_error. forward. entailer!. cpost_fin_any.
  - close_cstate. forward. entailer!.
  - forward_call (gv, U, sh, s, base, cs, ccs, L, i, false). entailer!.
Qed.
