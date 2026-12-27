Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* ---------- parsePrecedence ---------- *)

Lemma k40 : forall k, 0 <= k < 40 -> In k (map Z.of_nat (seq 0 40)).
Proof.
  intros. apply in_map_iff. exists (Z.to_nat k). split; [lia | apply in_seq; lia].
Qed.

(* the prefix rule of a token type: none, string, or a ParseFn of parsefn_spec *)
Lemma prefix_cases : forall gv k (d : Inhabitant (val * (val * val))), 0 <= k < 40 ->
  fst (Znth k (rules_init gv)) = nullval \/
  (k = 20 /\ fst (Znth k (rules_init gv)) = gv _string) \/
  (k <> 20 /\ In (fst (Znth k (rules_init gv)))
     [gv _grouping; gv _unary; gv _variable; gv _number; gv _literal; gv _super_; gv _this_]).
Proof.
  intros gv k d Hk. apply k40 in Hk. simpl in Hk.
  repeat (destruct Hk as [<- | Hk];
    [ unfold Znth, rules_init; simpl;
      solve [ left; reflexivity | right; left; split; reflexivity
            | right; right; split; [lia | repeat (first [left; reflexivity | right])]] | ]).
  contradiction.
Qed.

(* the infix rule: its precedence, and a ParseFn when the precedence is >= 1 *)
Lemma infix_cases : forall gv k (d : Inhabitant (val * (val * val))), 0 <= k < 40 ->
  exists p, snd (snd (Znth k (rules_init gv))) = vint p /\ 0 <= p <= 9 /\
    (1 <= p -> In (fst (snd (Znth k (rules_init gv))))
                  [gv _call_; gv _dot; gv _binary; gv _and_; gv _or_]).
Proof.
  intros gv k d Hk. apply k40 in Hk. simpl in Hk.
  repeat (destruct Hk as [<- | Hk];
    [ unfold Znth, rules_init; simpl; eexists; split; [reflexivity|];
      split; [lia|]; intro; solve [lia | repeat (first [left; reflexivity | right])] | ]).
  contradiction.
Qed.

Lemma tok_at_type : forall gv base i j cty cst clen cln,
  tok_at gv base i j (cty, (cst, (clen, cln))) ->
  exists k, cty = vint k /\ 0 <= k < 40 /\
    (k = 20 -> cst = offset_val i base /\ clen = vint (j - i) /\ i + 2 <= j).
Proof.
  intros. destruct H as [_ [[E _] | [k [E [Hk [_ [Hs [Hl [_ H20]]]]]]]]].
  - exists 38. split; [auto | split; [lia | intro; lia]].
  - exists k. split; [auto | split; [lia | intro; auto]].
Qed.

Lemma in_headptr : forall (p : val) l, In p l -> Forall headptr l -> headptr p.
Proof. intros p l Hi Hf. rewrite Forall_forall in Hf. auto. Qed.

Lemma headptr_pon : forall v, headptr v -> is_pointer_or_null v.
Proof. intros v [b ->]. simpl; auto. Qed.

Lemma cs_ext_e_nil : forall cs cs', cs_ext_e cs cs' -> cs <> [] -> cs' <> [].
Proof. intros. eapply cs_ext_nil; [apply cs_ext_e_ext; eassumption | assumption]. Qed.

Ltac hpf gv id := let H := fresh "HPf" in assert_PROP (headptr (gv id)) as H by prove_headptr_gv.

(* the facts lem gives about the rule of token type k just read from rules[] *)
Ltac rule_read lem k Hk HP :=
  match goal with |- context [@Znth ?A ?d k (rules_init ?g)] =>
    pose proof (lem g k d Hk) as HP;
    repeat match type of HP with context [@Znth ?A2 ?d2 k (rules_init g)] =>
      tryif constr_eq A2 A then fail else
      change (@Znth A2 d2 k (rules_init g)) with (@Znth A d k (rules_init g)) in HP end;
    repeat match type of HP with context [@Znth A ?d2 k (rules_init g)] =>
      tryif constr_eq d2 d then fail else
      change (@Znth A d2 k (rules_init g)) with (@Znth A d k (rules_init g)) in HP end
  end.

(* func_ptr' of the parsefn spec for a function pointer p of the list *)
Ltac fp_prefix p Hin :=
  match goal with |- semax ?D (PROPx ?P (LOCALx ?Q (SEPx ?R))) ?c ?Post =>
    let HFP := fresh "HFP" in
    assert (HFP : semax D (PROPx P (LOCALx Q (SEPx (func_ptr' (snd grouping_spec) p :: R)))) c Post ->
                  semax D (PROPx P (LOCALx Q (SEPx R))) c Post);
    [ let HS := fresh "HS" in let E := fresh "E" in
      intro HS; simpl in Hin;
      destruct Hin as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; subst p;
      [ make_func_ptr _grouping | make_func_ptr _unary | make_func_ptr _variable
      | make_func_ptr _number | make_func_ptr _literal | make_func_ptr _super_
      | make_func_ptr _this_ ]; exact HS
    | apply HFP; clear HFP ]
  end.

Ltac fp_infix p Hin :=
  match goal with |- semax ?D (PROPx ?P (LOCALx ?Q (SEPx ?R))) ?c ?Post =>
    let HFP := fresh "HFP" in
    assert (HFP : semax D (PROPx P (LOCALx Q (SEPx (func_ptr' (snd grouping_spec) p :: R)))) c Post ->
                  semax D (PROPx P (LOCALx Q (SEPx R))) c Post);
    [ let HS := fresh "HS" in let E := fresh "E" in
      intro HS; simpl in Hin;
      destruct Hin as [E|[E|[E|[E|[E|[]]]]]]; subst p;
      [ make_func_ptr _call_ | make_func_ptr _dot | make_func_ptr _binary
      | make_func_ptr _and_ | make_func_ptr _or_ ]; exact HS
    | apply HFP; clear HFP ]
  end.

Lemma bool2val_ob : forall b, bool2val b = Val.of_bool b.
Proof. destruct b; reflexivity. Qed.

(* the argument check of a call with canAssign *)
Ltac ca_side := apply prop_right;
  match goal with |- context [Val.of_bool ?b] => destruct b; reflexivity end.

Ltac dead_null Hh :=
  exfalso; let b := fresh "b" in let Hb := fresh "Hb" in
  destruct Hh as [b Hb];
  match goal with Hn : _ = nullval |- _ => rewrite Hb in Hn; discriminate Hn end.

(* after a parse function's call: its cpost_e opened, on to the loop (HR) *)
Ltac to_HR HR :=
  unfold cpost_e;
  let U1 := fresh "U" in let cs1 := fresh "cs" in let i2 := fresh "i" in
  Intros U1 cs1 i2;
  sep_apply func_ptr'_emp;
  repeat match goal with X := @abbreviate statement _ |- _ => subst X end;
  repeat match goal with X := @abbreviate ret_assert _ |- _ => subst X end;
  unfold abbreviate;
  eapply semax_pre;
  [ | apply (HR U1 cs1 i2); [ first [assumption | tauto] | first [assumption | tauto] | lia ] ];
  entailer!.

Lemma body_parsePrecedence : semax_body Vprog Gprog f_parsePrecedence parsePrecedence_spec.
Proof.
  start_function.
  hpf gv _grouping. hpf gv _unary. hpf gv _variable. hpf gv _number. hpf gv _literal.
  hpf gv _super_. hpf gv _this_. hpf gv _string.
  hpf gv _call_. hpf gv _dot. hpf gv _binary. hpf gv _and_. hpf gv _or_.
  assert (HPre : Forall headptr [gv _grouping; gv _unary; gv _variable; gv _number;
                                 gv _literal; gv _super_; gv _this_])
    by (repeat constructor; assumption).
  assert (HPin : Forall headptr [gv _call_; gv _dot; gv _binary; gv _and_; gv _or_])
    by (repeat constructor; assumption).
  sep_apply (cstate_ps_in gv U sh s base cs ccs L pv true i). Intros ps.
  assert_PROP (exists j line, scanner_ok s i j line /\ parser_in gv s base pv true i j ps) as HF.
  { sep_apply cstate_ps_facts. entailer!; eauto. }
  destruct HF as [j0 [line0 [Hsc0 Hpi0]]].
  destruct ps as [[cty [cst [clen cln]]] [prev [he pm]]].
  assert (Hat : tok_at gv base i j0 (cty, (cst, (clen, cln)))) by (apply Hpi0).
  apply tok_at_type in Hat. destruct Hat as [k [Ek [Hk H20]]]. subst cty.
  forward_call (gv, U, sh, s, base, cs, ccs, L, pv, true, i,
                ((vint k, (cst, (clen, cln))), (prev, (he, pm)))).
  Intros vr. destruct vr as [i1 ps1]. cbn [fst snd] in *.
  destruct ps1 as [cur1 [prev1 [he1 pm1]]]. cbn [fst snd] in *. subst prev1.
  unfold cstate_ps. Intros j1 line1 t1 stk1.
  forward.
  forward_call (gv, k, Ews, rules_init gv).
  forward.
  { rule_read prefix_cases k Hk HP.
    match goal with |- context [@Znth ?A ?d k (rules_init gv)] =>
      forget (@Znth A d k (rules_init gv)) as rk end.
    destruct rk as [p [q r]]. cbn [fst snd] in HP. cbv beta iota zeta.
    entailer!.
    destruct HP as [-> | [[_ ->] | [_ Hin]]].
    - simpl; auto.
    - apply headptr_pon; assumption.
    - apply headptr_pon; eapply in_headptr; eassumption. }
  rule_read prefix_cases k Hk HP.
  match goal with |- context [@Znth ?A ?d k (rules_init gv)] =>
    forget (@Znth A d k (rules_init gv)) as rk end.
  destruct rk as [p [q r]]. cbn [fst snd] in HP. cbv beta iota zeta.
  close_cstate_ps.
  unfold MORE_COMMANDS, abbreviate.
  match goal with |- semax ?D _ (Ssequence _ (Ssequence _ (Ssequence _ ?REST))) _ =>
  match goal with PC := @abbreviate ret_assert ?b |- _ =>
  match b with context [function_body_ret_assert tvoid ?Y] =>
    assert (HR : forall U1 cs1 i2, grows U U1 -> cs_ext_e cs cs1 -> i <= i2 ->
      semax D (PROP () LOCAL (temp _canAssign (Val.of_bool (negb (zlt 1 pr)));
                              temp _precedence (vint pr); gvars gv)
                SEP (cstate gv U1 sh s base cs1 ccs L true true i2)) REST
        (normal_ret_assert (Y * stackframe_of f_parsePrecedence))) end end end.
  { intros U1 cs1 i2 HU1 Hcs1 Hi2.
    forward_loop (EX U2 : universe, EX cs2 : list centry, EX i3 : Z,
       PROP (grows U U2; cs_ext_e cs cs2; i <= i3)
       LOCAL (temp _canAssign (Val.of_bool (negb (zlt 1 pr))); temp _precedence (vint pr);
              gvars gv)
       SEP (cstate gv U2 sh s base cs2 ccs L true true i3))
     break: (EX U2 : universe, EX cs2 : list centry, EX i3 : Z,
       PROP (grows U U2; cs_ext_e cs cs2; i <= i3)
       LOCAL (temp _canAssign (Val.of_bool (negb (zlt 1 pr))); temp _precedence (vint pr);
              gvars gv)
       SEP (cstate gv U2 sh s base cs2 ccs L true true i3)).
    { Exists U1 cs1 i2. entailer!. }
    { Intros U2 cs2 i3.
      assert (Hne2 : cs2 <> []) by (eapply cs_ext_e_nil; eassumption).
      sep_apply (cstate_ps_in gv U2 sh s base cs2 ccs L true true i3). Intros ps2.
      assert_PROP (exists j line, scanner_ok s i3 j line /\
                                  parser_in gv s base true true i3 j ps2) as HF2.
      { sep_apply cstate_ps_facts. entailer!; eauto. }
      destruct HF2 as [j2 [line2 [Hsc2 Hpi2]]].
      destruct ps2 as [[cty2 [cst2 [clen2 cln2]]] [prev2 [he2 pm2]]].
      assert (Hat2 : tok_at gv base i3 j2 (cty2, (cst2, (clen2, cln2)))) by (apply Hpi2).
      apply tok_at_type in Hat2. destruct Hat2 as [k2 [Ek2 [Hk2 _]]]. subst cty2.
      unfold cstate_ps. Intros j3 line3 t3 stk3.
      forward.
      forward_call (gv, k2, Ews, rules_init gv).
      forward.
      { rule_read infix_cases k2 Hk2 HI.
        match goal with |- context [@Znth ?A ?d k2 (rules_init gv)] =>
          destruct (@Znth A d k2 (rules_init gv)) as [p2 [q2 r2]] eqn:Erule end.
        try rewrite Erule in HI. cbn [fst snd] in HI. destruct HI as [pp [Epp _]]. subst r2.
        cbv beta iota zeta. entailer!. }
      rule_read infix_cases k2 Hk2 HI.
      match goal with |- context [@Znth ?A ?d k2 (rules_init gv)] =>
        destruct (@Znth A d k2 (rules_init gv)) as [p2 [q2 r2]] eqn:Erule end.
      try rewrite Erule in HI. cbn [fst snd] in HI. destruct HI as [pp [Epp [Hpp Hinf]]]. subst r2.
      cbv beta iota zeta.
      close_cstate_ps.
      forward_if.
      - forward_call (gv, U2, sh, s, base, cs2, ccs, L, true, true, i3,
                      ((vint k2, (cst2, (clen2, cln2))), (prev2, (he2, pm2)))).
        Intros vr. destruct vr as [i4 ps4]. cbn [fst snd] in *.
        destruct ps4 as [cur4 [prev4 [he4 pm4]]]. cbn [fst snd] in *. subst prev4.
        unfold cstate_ps. Intros j4 line4 t4 stk4.
        forward.
        forward_call (gv, k2, Ews, rules_init gv).
        assert (Hin2 : In q2 [gv _call_; gv _dot; gv _binary; gv _and_; gv _or_])
          by (apply Hinf; lia).
        assert (Hhq : headptr q2) by (eapply in_headptr; eassumption).
        forward.
        { rewrite Erule. cbv beta iota zeta. entailer!. all: apply headptr_pon; assumption. }
        rewrite Erule. cbv beta iota zeta.
        close_cstate_ps.
        sep_apply (cstate_ps_out gv U2 sh s base cs2 ccs L true true i4).
        fp_infix q2 Hin2.
        forward_call (gv, U2, sh, s, base, cs2, ccs, L, i4, negb (zlt 1 pr)).
        { ca_side. }
        unfold cpost_e. Intros U3 cs3 i5. sep_apply func_ptr'_emp.
        Exists U3 cs3 i5. entailer!.
        split; eauto using grows_trans, cs_ext_e_trans.
      - forward. Exists U2 cs2 i3. entailer!. apply cstate_ps_out. }
    { Intros U2 cs2 i3.
      forward_if (EX b : bool, EX i4 : Z, PROP (i3 <= i4)
        LOCAL (temp _t'4 (Val.of_bool b); gvars gv)
        SEP (cstate gv U2 sh s base cs2 ccs L true true i4)).
      - forward_call (gv, U2, sh, s, base, cs2, ccs, L, true, i3, 13).
        Intros vr. destruct vr as [b i4]. cbn [fst snd] in *. rewrite if_tt.
        forward. Exists b i4. entailer!.
        symmetry; apply bool2val_ob.
      - forward. Exists false i3. entailer!.
      - Intros b i4. forward_if.
        + call_error. entailer!. cpost_fin_any.
        + forward. entailer!. cpost_fin_any. } }
  destruct HP as [Ep | [[E20 Ep] | [Ek20 Hin]]].
  - subst p. sep_apply (cstate_ps_out gv U sh s base cs ccs L true true i1).
    forward_if.
    { call_error. forward. entailer!. cpost_fin_any. }
    { exfalso. congruence. }
  - subst p k. make_func_ptr _string.
    forward_if (gv _string <> nullval).
    { dead_null HPf6. }
    { forward. entailer!. }
    Intros.
    forward.
    rewrite bool2val_ob.
    match goal with |- context [cstate_ps _ _ _ _ _ _ _ _ _ _ _ ?ps] =>
      assert (Hstr : exists off l ln, fst (snd ps) = (vint 20, (offset_val off base, (vint l, ln))) /\
                       2 <= l /\ 0 <= off /\ off + l <= Zlength s) end.
    { destruct (H20 eq_refl) as [Ecst [Eclen Hlt]]. exists i, (j0 - i), cln. cbn [fst snd].
      rewrite Ecst, Eclen. unfold scanner_ok in Hsc0. split; [reflexivity | lia]. }
    match goal with |- context [cstate_ps _ _ _ _ _ _ _ _ _ _ _ ?ps] =>
      forward_call (gv, U, sh, s, base, cs, ccs, L, i1, negb (zlt 1 pr), ps) end.
    { ca_side. }
    to_HR HR.
  - assert (Hhp : headptr p) by (eapply in_headptr; eassumption).
    fp_prefix p Hin.
    forward_if (p <> nullval).
    { dead_null Hhp. }
    { forward. entailer!. }
    Intros.
    forward.
    rewrite bool2val_ob.
    sep_apply (cstate_ps_out gv U sh s base cs ccs L true true i1).
    forward_call (gv, U, sh, s, base, cs, ccs, L, i1, negb (zlt 1 pr)).
    { ca_side. }
    to_HR HR.
Qed.

