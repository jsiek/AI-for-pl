(* Ariadne's shared VST tactics: every target's run directory gets this
   file, frozen (ariadne/targets.py).  Import it with the target's
   library name (coqc -Q . LIB), e.g. for huffman
     Require Import Huffman.ariadne_tactics.
   Each tactic here was first written inside one program's proof and is
   kept here so later programs need not find it again. *)
Require Import VST.floyd.proofauto.

(* ---------- forward without the slow identifier comparison ----------

   VST's simplify_remove_localdef_temp, run by forward and forward_call
   when they assign a temporary, decides the equality of two identifiers
   with simpl, which takes exponential time when their names share a
   long prefix.  Example (huffman, 2026-12-01): `forward_call nb` in
   reverse_bits, with the temporaries _numbits and _numbytes in LOCAL,
   ran for over 20 minutes; with the version below, 0.2 s.  Turn it on
   in a proof file with
     Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
*)
Lemma rlt_ident_eq_false : forall a b (T : Type) (x y : T),
  Pos.eqb a b = false -> (if rlt_ident_eq a b then x else y) = y.
Proof.
  intros. destruct (rlt_ident_eq a b); auto. subst. rewrite Pos.eqb_refl in H. discriminate.
Qed.

Lemma rlt_ident_eq_true : forall a b (T : Type) (x y : T),
  Pos.eqb a b = true -> (if rlt_ident_eq a b then x else y) = x.
Proof.
  intros. apply Pos.eqb_eq in H. destruct (rlt_ident_eq a b); auto. contradiction.
Qed.

Ltac fast_remove_localdef_temp :=
  match goal with |- context [remove_localdef_temp ?i ?L] =>
    let u := constr:(remove_localdef_temp i L) in
    let u' := eval lazy delta [remove_localdef_temp] beta iota in u in
    let u' := eval lazy zeta in u' in
    change u with u'
  end;
  repeat first [ rewrite rlt_ident_eq_false by (vm_compute; reflexivity)
               | rewrite rlt_ident_eq_true by (vm_compute; reflexivity) ].

(* ---------- prog_correct ----------

   fast_sfc body_f: VST's semax_func_cons for an internal function f,
   without its attempts to close the body goal by unification, and with
   the tycontext_subVG fact proved once and reused.  With VST's own
   tactic, huffman's prog_correct ran out of memory (16 GB, after about
   45 minutes) at the first internal function; picol's needed the same.
   Use it once per internal function, in the order of `prog`; it also
   steps over the external functions that follow, where nothing is to
   be proved. *)
Ltac fast_sfc L :=
  repeat (eapply semax_func_cons_ext_vacuous; [reflexivity | reflexivity | LookupID | LookupB |]);
  try_prove_tycontext_subVG L;
  eapply semax_func_cons;
    [ reflexivity
    | repeat apply Forall_cons; try apply Forall_nil; try computable; reflexivity
    | unfold var_sizes_ok; repeat constructor; try (simpl; rep_lia)
    | reflexivity | LookupID | LookupB
    | eapply (@semax_body_subsumption' _ _ _ _ _ _ _ _ L);
        [ first [ apply cspecs_sub_refl
                | split3; red; apply @sub_option_get;
                  repeat (apply Forall_cons; [reflexivity | ]); apply Forall_nil ]
        | repeat (apply Forall_cons; [ reflexivity | ]); apply Forall_nil
        | apply tycontext_sub_i99; assumption ]
    | ];
  repeat (eapply semax_func_cons_ext_vacuous; [reflexivity | reflexivity | LookupID | LookupB |]);
  try apply semax_func_nil.

(* The side goal of `semax_func_cons body_g` for an external function g:
   the postcondition's return value is well typed.  ext_ret_tac opens it
   (the result r, the returned value, the PROP of the post); ext_side
   closes it when that is all there is, e.g. after
     semax_func_cons body_fclose.
   (`Transparent peq` may be needed around it.) *)
Ltac ext_ret_tac :=
  intros; repeat (rewrite exp_unfold; let p := fresh "p" in Intros p);
  rewrite <- insert_local; rewrite lower_andp;
  apply derives_extract_prop; let HH := fresh "HH" in intro HH;
  destruct HH as [HH1 HH2]; unfold_lift in HH1; unfold_lift in HH2;
  match goal with r : option val |- _ => destruct r end; try contradiction;
  unfold eval_id in HH1; simpl in HH1; subst.

Ltac ext_side :=
  solve [ext_ret_tac; simpl force_val; apply prop_right; simpl; auto].
