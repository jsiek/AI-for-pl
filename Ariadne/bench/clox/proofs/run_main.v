(* body_run: the loop, the fetch of the instruction and the dispatch (from
   the partial proof), each opcode case by its lemma case_k (run_c*.v) *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs.
Require Import Clox.run_c0 Clox.run_c1 Clox.run_c2 Clox.run_c3 Clox.run_c3b Clox.run_c3e Clox.run_c4 Clox.run_c4b Clox.run_c5 Clox.run_c6 Clox.run_c7 Clox.run_c8 Clox.run_c8b.
Require Import Clox.run_c5n Clox.run_c6u Clox.run_c7s Clox.run_c7c Clox.run_c7i Clox.run_c7p Clox.run_c7q Clox.run_c8i.
Require Import Clox.run_c31a Clox.run_c31.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Ltac pick k := lazymatch k with
  | 0%Z => constr:(case_0) | 1%Z => constr:(case_1) | 2%Z => constr:(case_2)
  | 3%Z => constr:(case_3) | 4%Z => constr:(case_4) | 5%Z => constr:(case_5)
  | 6%Z => constr:(case_6) | 7%Z => constr:(case_7) | 8%Z => constr:(case_8)
  | 9%Z => constr:(case_9) | 10%Z => constr:(case_10) | 11%Z => constr:(case_11)
  | 12%Z => constr:(case_12) | 13%Z => constr:(case_13) | 14%Z => constr:(case_14)
  | 15%Z => constr:(case_15) | 16%Z => constr:(case_16) | 17%Z => constr:(case_17)
  | 18%Z => constr:(case_18) | 19%Z => constr:(case_19) | 20%Z => constr:(case_20)
  | 21%Z => constr:(case_21) | 22%Z => constr:(case_22) | 23%Z => constr:(case_23)
  | 24%Z => constr:(case_24) | 25%Z => constr:(case_25) | 26%Z => constr:(case_26)
  | 27%Z => constr:(case_27) | 28%Z => constr:(case_28) | 29%Z => constr:(case_29)
  | 30%Z => constr:(case_30) | 31%Z => constr:(case_31) | 32%Z => constr:(case_32)
  | 33%Z => constr:(case_33) | 34%Z => constr:(case_34) | 35%Z => constr:(case_35)
  | 36%Z => constr:(case_36)
  end.

Lemma body_run : semax_body Vprog Gprog f_run run_spec.
Proof.
  start_function.
  rewrite (data_at__Tsh_split tValue v_value).
  assert (Hn1 : 1 <= Zlength js).
  { destruct js; [congruence|]. rewrite Zlength_cons. pose proof (Zlength_nonneg js). lia. }
  sep_apply (vw_fc gv U [] js t stk). Intros.
  forward. forward.
  rewrite fptr_eq by (auto; lia).
  sep_apply (modus_ponens_wand (field_at Ews tVM (DOT _frameCount) (vint (Zlength js)) (gv _vm))
               (vmw gv U [] js t stk)).
  match goal with |- semax _ (PROPx _ (LOCALx (_ :: _ :: ?Q) (SEPx (_ :: ?R)))) _ _ =>
    forward_loop (EX U1 : universe, EX js1 : list Z, EX t1 : Z, EX stk1 : list (reptype tValue),
      PROPx [grows U U1; js1 <> []] (LOCALx (temp _frame (fptr gv js1) :: Q)
        (SEPx (vmw gv U1 [] js1 t1 stk1 :: R)))) end.
  { Exists U js t stk. entailer!. exists nil. auto. }
  Intros U1 js1 t1 stk1.
  match goal with H : js1 <> [] |- _ => rename H into Hne end.
  match goal with H : grows U U1 |- _ => rename H into Hg end.
  sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl pos f.
  sep_apply (vw_fn gv U1 f (next_of f U1)). Intros bs cap code vals vcap varr.
  sep_apply (derives_refl' _ _ (fc_join gv js1 cl pos t1 f bs cap code vals vcap varr)). repeat flatten_sepcon_in_SEP.
  assert (Hjt : Forall (fun j => 0 <= j <= t1) js1).
  { eapply Forall_impl; [|eassumption]. intros a Ha; simpl in Ha; lia. }
  first [ apply -> seq_assoc | apply <- seq_assoc ].
  match goal with |- semax _ _ (Ssequence (Sloop _ Sbreak) _) _ => idtac "SHAPE OK" end.
  destruct (pos <? Zlength bs) eqn:Eb.
  2:{ eapply semax_dw with (Q := FF); [| apply semax_ff].
    forward_call (fptr gv js1, v_instruction, cl, f, code, pos, cap, bs, Ews, Tsh).
    { unfold code_ok. repeat split; auto with share; try rep_lia. }
    try rewrite Eb.
    sep_apply (derives_refl' _ _ (eq_sym (fc_join gv js1 cl pos t1 f bs cap code vals vcap varr))).
    sep_apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr) (node gv U1 f 3 (next_of f U1))).
    sep_apply (vw_restore gv U1 js1 t1 stk1 cl pos f); auto; try rep_lia.
    forward_if.
    - rt_err gv U1 js1 t1 stk1 (gv ___stringlit_94) bc_msg (lit_94 gv) v_value.
    - bad_br. }
  apply Z.ltb_lt in Eb.
  eapply semax_dw.
  { forward_call (fptr gv js1, v_instruction, cl, f, code, pos, cap, bs, Ews, Tsh).
    { unfold code_ok. repeat split; auto with share; try rep_lia. }
    try rewrite (proj2 (Z.ltb_lt _ _) Eb).
    sep_apply (derives_refl' _ _ (eq_sym (fc_join gv js1 cl (pos + 1) t1 f bs cap code vals vcap varr))).
    sep_apply (modus_ponens_wand (fn_code f bs cap code vals vcap varr) (node gv U1 f 3 (next_of f U1))).
    sep_apply (vw_restore gv U1 js1 t1 stk1 cl (pos + 1) f); auto; try rep_lia.
    forward_if.
    - bad_br.
    - forward. apply ENTAIL_refl. }
  assert (Hins : 0 <= Znth pos bs <= 255).
  { match goal with H : Forall (fun x => 0 <= x <= Byte.max_unsigned) bs |- _ =>
      rewrite Forall_forall in H; apply H; apply Znth_In; lia end. }
  forward.
  { entailer!. try (simpl; rewrite Int.unsigned_repr by rep_lia); try rep_lia. }
  match goal with P := @abbreviate ret_assert ?R |- _ =>
    match R with loop_nocontinue_ret_assert ?I _ => forward_if I end end.
  all: repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => clear H end.
  all: repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => clear H end.
  all: try match goal with E : Znth _ _ = ?k |- _ =>
    rewrite E; let lem := pick k in
    eapply (lem _ gv U (mkLV v_value v_instruction v_constant v_slot v_slot__1 v_name v_name__1
      v_name__2 v_upvalue v_upvalue__1 v_name__3 v_name__4 v_name__5 v_offset v_offset__1
      v_offset__2 v_argCount v_method__1 v_argCount__1 v_method__2 v_argCount__2
      v_constant__1 v_isLocal v_index v_name__6 v_name__7) U1 js1 t1 stk1); assumption end.
  (* default *)
first [ eapply semax_dw with (Q := FF); [| apply semax_ff] | apply semax_dw_last ].
        forward_if.
        - repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => clear H end.
          idtac "RT0".
          forward_call (gv, U1, @nil val, js1, t1, stk1, gv ___stringlit_94, bc_msg).
          { split; [apply (lit_94 gv) | right; reflexivity]. }
          sep_apply (data_at__Tsh_join tValue v_value).
          idtac "RT1".
          forward.
          idtac "RT2".
          Exists 2 U1 0 stk1. entailer!.
        - bad_br.
Qed.
