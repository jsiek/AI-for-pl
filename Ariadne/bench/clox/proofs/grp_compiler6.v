Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* ===================== allocating with the compiler's functions lent =====================
   copyString (and newFunction) borrow the headers of the lent functions.
   The headers live in the compiler chain (fun_node); compilers_nh is the
   chain without them, chdrs the headers. *)

Fixpoint compilers_nh (gv : globals) (U : universe) (s : list byte) (base : val) (i : Z)
    (cs : list centry) (p : val) : mpred :=
  match cs with
  | nil => !! (p = nullval) && emp
  | ((c, h), (f, n)) :: cs' =>
      EX ty : Z, EX locs : list (reptype tLocal), EX lc : Z,
      EX ups : list (reptype tUpv), EX sd : Z,
      EX ar : Z, EX uc : Z, EX nm : val, EX bs : list Z, EX ls : list Z, EX cap : Z,
      EX code : val, EX lines : val, EX vals : list (reptype tValue), EX vcap : Z,
      EX varr : val,
        !! (p = c /\ 0 <= ty <= 3 /\ 1 <= lc <= 256 /\ Zlength locs = 256 /\
            Zlength ups = 256 /\ 0 <= sd <= i + 1 /\ ar <= i + 1 /\ Zlength bs = n /\
            In (f, 3) U /\ h = (sd, (lc, ar)) /\ loc_depth (Znth 0 locs) = vint 0 /\
            (forall a, 0 <= a < lc -> local_in gv s base (Znth a locs)) /\
            (forall a, 0 <= a < uc -> upv_in (Znth a ups))) &&
        data_at Tsh tCompiler (cvalv (head_ptr (map (fun e => (fst (fst e), 0)) cs'))
          f (vint ty) locs (vint lc) ups (vint sd)) c *
        (malloc_token Ews (tarray tFunction 1) f *
         fun_body U f ar uc nm bs ls cap code lines vals vcap varr) *
        compilers_nh gv U s base i cs' (head_ptr (map (fun e => (fst (fst e), 0)) cs'))
  end.

Definition chdrs (U : universe) (cs : list centry) : list (val * reptype tObj) :=
  map (fun f => (f, (vint 3, next_of f U))) (fns cs).

Lemma lent_hdrs_cons : forall x hs,
  lent_hdrs (x :: hs) = data_at Ews tObj (snd x) (fst x) * lent_hdrs hs.
Proof. reflexivity. Qed.

Lemma map_fst_chdrs : forall U cs, map fst (chdrs U cs) = fns cs.
Proof. intros. unfold chdrs. rewrite map_map. simpl. apply map_id. Qed.

Lemma compilers_hsplit : forall gv U s base i cs p,
  compilers gv U s base i cs p = compilers_nh gv U s base i cs p * lent_hdrs (chdrs U cs).
Proof.
  intros gv U s base i cs. induction cs as [|[[c h] [f n]] cs IH]; intros p.
  - unfold chdrs, lent_hdrs. simpl. rewrite sepcon_emp. reflexivity.
  - change (chdrs U (((c, h), (f, n)) :: cs)) with ((f, (vint 3, next_of f U)) :: chdrs U cs).
    rewrite lent_hdrs_cons. cbn [compilers compilers_nh fst snd].
    rewrite IH. unfold fun_node, cvalv.
    apply pred_ext.
    + Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
      Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr. entailer!.
    + Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
      Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr. entailer!.
Qed.

Lemma compilers_nh_in : forall gv U s base i cs p,
  compilers_nh gv U s base i cs p |-- !! incl (fns cs) (map fst U).
Proof.
  intros gv U s base i cs. induction cs as [|[[c h] [f n]] cs IH]; intros p.
  - simpl. entailer!. intros x [].
  - cbn [compilers_nh]. Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
    sep_apply IH. Intros. apply prop_right.
    intros x Hx. simpl in Hx. destruct Hx as [<-|Hx]; [|auto].
    apply (in_map fst U (f, 3)). assumption.
Qed.

Lemma compilers_nh_mono : forall gv U U' s base i cs p, incl U U' ->
  compilers_nh gv U s base i cs p |-- compilers_nh gv U' s base i cs p.
Proof.
  intros gv U U' s base i cs. induction cs as [|[[c h] [f n]] cs IH]; intros p HU.
  - simpl. auto.
  - cbn [compilers_nh]. Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
    Exists ty locs lc ups sd ar uc nm. Exists bs ls cap code lines vals vcap varr.
    sep_apply (fun_body_mono U U' f ar uc nm bs ls cap code lines vals vcap varr HU).
    sep_apply (IH (head_ptr (map (fun e => (fst (fst e), 0)) cs)) HU).
    entailer!. all: try (apply HU; assumption).
Qed.

Lemma chdrs_grows : forall U U' cs, grows U U' -> NoDup (map fst U') ->
  incl (fns cs) (map fst U) -> chdrs U' cs = chdrs U cs.
Proof.
  intros. unfold chdrs. apply map_ext_in. intros x Hx.
  rewrite (next_of_grows x U U'); auto.
Qed.

Lemma compilers_regrow : forall gv U U' s base i cs p, grows U U' -> NoDup (map fst U') ->
  compilers_nh gv U s base i cs p * lent_hdrs (chdrs U cs) |-- compilers gv U' s base i cs p.
Proof.
  intros. sep_apply (compilers_nh_in gv U s base i cs p). Intros.
  rewrite <- (chdrs_grows U U' cs) by auto.
  rewrite (compilers_hsplit gv U' s base i cs p).
  sep_apply (compilers_nh_mono gv U U' s base i cs p); [apply grows_incl; auto|].
  cancel.
Qed.

Lemma vmw_ok : forall gv U L js t stk,
  vmw gv U L js t stk |-- !! (U_ok U /\ lent_ok U L).
Proof.
  intros. unfold vmw, vm_state. Intros frs gl st ini os. apply prop_right. tauto.
Qed.

Lemma U_ok_isptr : forall U q k, U_ok U -> In (q, k) U -> isptr q.
Proof.
  intros U q k [_ HF] Hin. rewrite Forall_forall in HF. apply (HF _ Hin).
Qed.

Lemma notin_dec : forall (x : byte) l,
  (if in_dec Byte.eq_dec x l then false else true) = true -> ~ In x l.
Proof. intros. destruct (in_dec Byte.eq_dec x l); [discriminate|auto]. Qed.

(* the characters copyString reads for a token's text: in the source, or a
   literal (lit = true: no memory needed) *)
Lemma tok_copy : forall gv sh s base st l o,
  readable_share sh -> ~ In Byte.zero s -> Zlength s < Int.max_signed ->
  (match o with
   | Some off => st = offset_val off base /\ 0 <= off /\ off + l <= Zlength s
   | None => lit_tok gv st l
   end) -> 0 <= l ->
  exists bs lit, Zlength bs = l /\ ~ In Byte.zero bs /\ Zlength bs < Int.max_signed /\
    (lit = true -> is_lit gv st bs) /\
    (cstring sh s base |--
     (if lit then emp else data_at sh (tarray tschar l) (map Vbyte bs) st) *
     ((if lit then emp else data_at sh (tarray tschar l) (map Vbyte bs) st) -* cstring sh s base)).
Proof.
  intros gv sh s base st l o Hsh Hz Hs Ho Hl. destruct o as [off|].
  - destruct Ho as [-> [H1 H2]]. exists (sublist off (off + l) s), false.
    split; [list_solve|]. split; [intro X; apply Hz; eapply sublist_In; eauto|].
    split; [list_solve|]. split; [discriminate|].
    apply cstring_mid; auto.
  - assert (LIT : forall id, In (id, lit_of id) lit_table -> st = gv id -> l = Zlength (lit_of id) ->
      ~ In Byte.zero (lit_of id) -> Zlength (lit_of id) < Int.max_signed ->
      exists bs lit, Zlength bs = l /\ ~ In Byte.zero bs /\ Zlength bs < Int.max_signed /\
        (lit = true -> is_lit gv st bs) /\
        (cstring sh s base |--
         (if lit then emp else data_at sh (tarray tschar l) (map Vbyte bs) st) *
         ((if lit then emp else data_at sh (tarray tschar l) (map Vbyte bs) st) -* cstring sh s base))).
    { intros id Hin -> -> Hz' Hs'. exists (lit_of id), true.
      split; [auto|]. split; [auto|]. split; [auto|].
      split; [intros _; exists id; split; auto|].
      rewrite emp_sepcon. rewrite <- wand_sepcon_adjoint. rewrite sepcon_emp. auto. }
    unfold lit_tok in Ho.
    destruct Ho as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]];
    match goal with |- context [gv ?id] =>
      apply (LIT id); [vm_compute; repeat (first [left; reflexivity | right]) | reflexivity
                      | vm_compute; reflexivity | apply notin_dec; vm_compute; reflexivity
                      | vm_compute; reflexivity] end.
Qed.

(* ===================== identifierConstant ===================== *)

(* a call's pure side condition (never the frame entailment) *)
Ltac side_ok := match goal with |- ?G =>
  tryif has_evar G then fail else
  first [ solve [split; [rep_lia | auto]] | solve [split; auto] | solve [auto]
        | solve [match goal with H : isptr ?q |- is_pointer_or_null ?q =>
                   destruct q; try contradiction; simpl; auto end] ] end.

Lemma body_identifierConstant : semax_body Vprog Gprog f_identifierConstant identifierConstant_spec.
Proof.
  start_function. subst L.
  set (cs1 := (c, (f, n)) :: cs).
  unfold cstate. Intros j line ps t0 stk.
  assert_PROP (~ In Byte.zero s /\ field_compatible (tarray tschar (Zlength s + 1)) [] base) as Hzf
    by (sep_apply cstring_facts; entailer!).
  destruct Hzf as [Hz Hfc].
  assert (Hb : isptr base) by (destruct Hfc; auto).
  assert_PROP (forall id s', In (id, s') lit_table -> isptr (gv id)) as Hlits
    by (sep_apply vmw_lits_isptr; entailer!).
  match goal with H : scanner_ok _ _ _ _ |- _ =>
    assert (Hs : Zlength s < Int.max_signed) by (unfold scanner_ok in H; tauto) end.
  sep_apply (tok_arg_open gv s base t ot ps i j); auto.
  Intros sh' tv. destruct tv as [tty [tst [tlen tln]]].
  match goal with H : exists o, tok_src _ _ _ _ o |- _ => destruct H as [o Ho] end.
  assert (Ho' := Ho). destruct Ho' as [_ [_ [l [-> [Hl Hot]]]]].
  match goal with H : tok_typed _ |- _ =>
    let Ht := fresh in assert (Ht := H); unfold tok_typed in Ht; destruct Ht as [? [? [? ?]]] end.
  forward. forward.
  destruct (tok_copy gv sh s base tst l o ltac:(auto) Hz Hs Hot Hl)
    as [bs [lit [Hbs [Hbz [Hbm [Hlit Hent]]]]]].
  subst l.
  sep_apply Hent.
  rewrite (compilers_hsplit gv U s base i cs1 (cur_ptr cs1)).
  assert_PROP (incl (fns cs1) (map fst U)) as Hinc
    by (sep_apply compilers_nh_in; entailer!).
  sep_apply (vmw_ni_false gv U (fns cs1 ++ []) [] t0 stk).
  forward_call (gv, U, fns cs1 ++ [], @nil Z, t0, stk, tst, sh, bs, lit, chdrs U cs1, false).
  { repeat split; auto;
    try (left; reflexivity); try discriminate; try lia;
    try (rewrite map_fst_chdrs, app_nil_r; apply incl_refl). }
  Intros vr. destruct vr as [[U' q] stk']. cbn [fst snd] in *.
  sep_apply (vmw_ni_false' gv U' (fns cs1 ++ []) [] t0 stk').
  match goal with |- context [(?P -* cstring sh s base)] =>
    sep_apply (modus_ponens_wand P (cstring sh s base)) end.
  match goal with |- context [(?P -* tok_arg gv s base t ot * ?Q)] =>
    sep_apply (modus_ponens_wand P (tok_arg gv s base t ot * Q)) end.
  assert_PROP (U_ok U' /\ lent_ok U' (fns cs1 ++ [])) as HU' by (sep_apply vmw_ok; entailer!).
  destruct HU' as [HU' _].
  sep_apply (compilers_regrow gv U U' s base i cs1 (cur_ptr cs1)); auto.
  { apply HU'. }
  sep_apply (cstate_fold gv U' sh s base cs1 ccs [] true true i j line ps t0 stk'); auto.
  subst cs1.
  rewrite gc_tsh_split. Intros.
  assert (Hq : isptr q) by (eapply U_ok_isptr; eauto).
  assert (Hv : value_in U' (vint 3, (Val.of_bool false, (Vfloat Float.zero, q)))).
  { unfold value_in. split; [exists 3; split; [reflexivity | lia]|].
    split; [simpl; auto|]. split; [simpl; auto|].
    split; [destruct q; try contradiction; simpl; auto|]. intros _. eauto. }
  forward_call (v_value, 3, false, Float.zero, q).
  all: try side_ok.
  forward_call (gv, U', sh, s, base, c, f, n, cs, ccs, @nil val, i, v_value, Ews,
                (vint 3, (Val.of_bool false, (Vfloat Float.zero, q)))).
  all: try side_ok.
  Intros r.
  sep_apply (data_at_data_at_ Ews tValue).
  sep_apply (gc_tsh_join tValue v_value).
  forward.
  Exists U' r. entailer!.
Qed.

(* ===================== string ===================== *)

Lemma body_string : semax_body Vprog Gprog f_string string_spec.
Proof.
  start_function. subst L.
  match goal with H : exists off l ln, _ |- _ =>
    destruct H as [off [l [ln [Hprev [Hl2 [Hoff Hoffl]]]]]] end.
  unfold cstate_ps. Intros j line t0 stk.
  destruct ps as [cur [prev [he pm]]]. cbn [fst snd] in Hprev. subst prev.
  assert_PROP (~ In Byte.zero s /\ field_compatible (tarray tschar (Zlength s + 1)) [] base) as Hzf
    by (sep_apply cstring_facts; entailer!).
  destruct Hzf as [Hz Hfc].
  assert (Hb : isptr base) by (destruct Hfc; auto).
  match goal with H : scanner_ok _ _ _ _ |- _ =>
    assert (Hs : Zlength s < Int.max_signed) by (unfold scanner_ok in H; tauto) end.
  assert (Htc : tc_val (tptr tschar) (offset_val off base))
    by (destruct base; try contradiction; simpl; auto).
  forward. forward.
  set (bs := sublist (off + 1) (off + 1 + (l - 2)) s).
  assert (Hbs : Zlength bs = l - 2) by (subst bs; list_solve).
  assert (Hbz : ~ In Byte.zero bs) by (intro X; apply Hz; eapply sublist_In; eauto).
  sep_apply (cstring_mid sh s base (off + 1) (l - 2)); try lia.
  fold bs.
  rewrite (compilers_hsplit gv U s base i cs (cur_ptr cs)).
  assert_PROP (incl (fns cs) (map fst U)) as Hinc
    by (sep_apply compilers_nh_in; entailer!).
  sep_apply (vmw_ni_false gv U (fns cs ++ []) [] t0 stk).
  replace (l - 2) with (Zlength bs) by lia.
  forward_call (gv, U, fns cs ++ [], @nil Z, t0, stk, offset_val (off + 1) base, sh, bs, false,
                chdrs U cs, false).
  { entailer!. rewrite Hbs. destruct base; try contradiction; reflexivity. }
  { repeat split; auto;
    try (left; reflexivity); try discriminate; try lia;
    try (rewrite map_fst_chdrs, app_nil_r; apply incl_refl). }
  Intros vr. destruct vr as [[U' q] stk']. cbn [fst snd] in *.
  sep_apply (vmw_ni_false' gv U' (fns cs ++ []) [] t0 stk').
  match goal with |- context [(?P -* cstring sh s base)] =>
    sep_apply (modus_ponens_wand P (cstring sh s base)) end.
  assert_PROP (U_ok U' /\ lent_ok U' (fns cs ++ [])) as HU' by (sep_apply vmw_ok; entailer!).
  destruct HU' as [HU' _].
  sep_apply (compilers_regrow gv U U' s base i cs (cur_ptr cs)); auto.
  { apply HU'. }
  sep_apply (cstate_fold gv U' sh s base cs ccs [] true true i j line
               (cur, ((vint 20, (offset_val off base, (vint l, ln))), (he, pm))) t0 stk'); auto.
  rewrite gc_tsh_split. Intros.
  assert (Hq : isptr q) by (eapply U_ok_isptr; eauto).
  assert (Hv : value_in U' (vint 3, (Val.of_bool false, (Vfloat Float.zero, q)))).
  { unfold value_in. split; [exists 3; split; [reflexivity | lia]|].
    split; [simpl; auto|]. split; [simpl; auto|].
    split; [destruct q; try contradiction; simpl; auto|]. intros _. eauto. }
  forward_call (v_value, 3, false, Float.zero, q).
  all: try side_ok.
  destruct cs as [|[c [f n]] r]; [contradiction|].
  forward_call (gv, U', sh, s, base, c, f, n, r, ccs, @nil val, i, v_value, Ews,
                (vint 3, (Val.of_bool false, (Vfloat Float.zero, q)))).
  all: try side_ok.
  sep_apply (data_at_data_at_ Ews tValue).
  sep_apply (gc_tsh_join tValue v_value).
  entailer!.
  cpost_fin_any.
Qed.
