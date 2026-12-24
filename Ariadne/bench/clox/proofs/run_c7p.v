(* body_run, OP_GET_PROPERTY: the instance on top (isObjType), the name
   (readString), the instance lent out of the VM and opened to its fields
   table for tableGet; on a miss bindMethod on its class *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs Clox.run_ctac.
Require Import Clox.run_c3b Clox.run_c3e Clox.run_up Clox.run_name Clox.run_c7i.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* an instance's class field and fields table, and the wand back to the
   instance for any new fields table *)
Definition inst_wand (gv : globals) (U : universe) (o nx kl : val) : mpred :=
  ALL cnt' : Z, ALL cap' : Z, ALL es' : list (reptype tEntry), ALL e' : val,
    !! (table_in U cnt' cap' es') -->
    (field_at Ews tInstance (DOT _klass) kl o *
     data_at Ews tTable (table_val cnt' cap' e') (field_address tInstance (DOT _fields) o) *
     table_heap cap' es' e' -* node gv U o 4 nx).

Lemma node4_open : forall gv U o nx,
  node gv U o 4 nx |-- EX kl : val, EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    !! (In (kl, 1) U /\ table_in U cnt cap es) &&
    (field_at Ews tInstance (DOT _klass) kl o *
     data_at Ews tTable (table_val cnt cap e) (field_address tInstance (DOT _fields) o) *
     table_heap cap es e * inst_wand gv U o nx kl).
Proof.
  intros. unfold node at 1. cbn [obj_body]. Intros kl tv. unfold table_at at 1. Intros cnt cap es e.
  subst tv.
  Exists kl cnt cap es e.
  apply andp_right; [apply prop_right; auto |].
  rewrite (field_at_data_at Ews tInstance (DOT _fields)). simpl nested_field_type.
  cancel. unfold inst_wand.
  apply allp_right; intro cnt'. apply allp_right; intro cap'.
  apply allp_right; intro es'. apply allp_right; intro e'.
  apply imp_andp_adjoint. rewrite andp_comm. apply derives_extract_prop. intros Ht.
  rewrite <- wand_sepcon_adjoint.
  unfold node. cbn [obj_body]. Exists kl (table_val cnt' cap' e').
  unfold table_at. Exists cnt' cap' es' e'.
  rewrite (field_at_data_at Ews tInstance (DOT _fields)). simpl nested_field_type.
  entailer!.
Qed.

Lemma node4_close : forall gv U o nx kl cnt cap es e, table_in U cnt cap es ->
  field_at Ews tInstance (DOT _klass) kl o *
  data_at Ews tTable (table_val cnt cap e) (field_address tInstance (DOT _fields) o) * table_heap cap es e *
  inst_wand gv U o nx kl |-- node gv U o 4 nx.
Proof.
  intros. unfold inst_wand. eapply derives_trans.
  { apply sepcon_derives; [apply derives_refl|].
    apply allp_left with cnt. apply allp_left with cap. apply allp_left with es. apply allp_left with e.
    rewrite prop_imp by auto. apply derives_refl. }
  apply modus_ponens_wand.
Qed.

(* OP_GET_PROPERTY *)
Lemma case_12 : run_case 12.
Proof.
  case_start.
  apply -> seq_assoc.
  destruct (Z.leb 1 (t1 - jtop js1)) eqn:Ec.
  2: { apply Z.leb_gt in Ec. need_fail gv U1 js1 t1 stk1 Hne v_value. }
  apply Z.leb_le in Ec.
  assert (Hj : 0 <= jtop js1 <= t1) by (apply jtop_in; auto).
  need_ok gv U1 js1 t1 stk1 Hne.
  assert_PROP (Forall (fun j => 0 <= j <= jtop js1) js1) as Hjj.
  { sep_apply (vw_frc gv U1 js1 t1 stk1 Hne). Intros cl' pos' f'. entailer!. }
  assert (Hv0 : value_in U1 (Znth (t1 - 1) stk1)) by (rewrite Forall_forall in Hvals; apply Hvals, Znth_In; lia).
  destruct (Znth (t1 - 1) stk1) as [ty0 [b0 [n0 o0]]] eqn:E0.
  destruct Hv0 as [[z0 [-> Hz0]] [Hb0 [Hn0 [Ho0 Hk0]]]].
  destruct (kind_of U1 z0 o0 HU1 Hz0 Hk0) as [k0 [Hk0r Hk0']].
  clear Hk0.
  destruct n0 as [| | | f0 | |]; try contradiction.
  (* isObjType(peek(0), OBJ_INSTANCE) *)
  iot gv U1 js1 t1 stk1 0 (t1 - 1) E0 o0 k0 Hk0' z0 b0 f0 4.
  destruct (proj_sumbool (zeq z0 3) && proj_sumbool (zeq k0 4))%bool eqn:S0.
  2: { forward_if; [ rt_lit gv U1 js1 t1 stk1 ___stringlit_100 v_value | bad_br ]. }
  forward_if; [ bad_br | ].
  destruct (zeq z0 3) as [Ez0 | ]; [ | simpl in S0; discriminate].
  destruct (zeq k0 4) as [Ek0 | ]; [ | simpl in S0; discriminate].
  subst z0 k0.
  assert (Hi0 : In (o0, 4) U1) by (apply Hk0'; reflexivity).
  assert (Hp0 : isptr o0) by (eapply vh_U_ptr; eauto).
  (* instance = peek(0)->obj *)
  peek_tac gv U1 js1 t1 stk1 0. replace (t1 - 1 - 0) with (t1 - 1) by lia.
  cell_out gv U1 js1 t1 stk1 (t1 - 1). rewrite E0. forward.
  all: try solve [ptr_side].
  cell_in.
  forward.
  all: try solve [ptr_side].
  (* readString *)
  dw_assoc.
  rs_prefix gv U1 js1 t1 stk1 Hne v_name__3 v_value ov Hov.
  (* tableGet(&instance->fields, name, &value) *)
  sep_apply (vmw_lend gv U1 [] js1 t1 stk1 o0 4 Hi0 ltac:(lia) ltac:(lia) ltac:(simpl; tauto)).
  sep_apply (node4_open gv U1 o0 (next_of o0 U1)). Intros kl tcnt tcap tes te.
  sep_apply (vmw_objl gv U1 [o0] js1 t1 stk1). Intros LL.
  assert_PROP (field_compatible tInstance (DOT _fields) o0) as Hff by fc_from_fa.
  forward.
  forward_call (Ews, field_address tInstance (DOT _fields) o0, tcnt, tcap, tes, te, ov, gv, U1, LL, v_value).
  Intros vret. destruct vret as [bf v]. simpl fst in *; simpl snd in *.
  sep_apply (objl_close gv U1 LL [o0] js1 t1 stk1).
  destruct bf.
  - fif; [ | bad_br ].
    assert (Hv : value_in U1 v) by auto.
    sep_apply (node4_close gv U1 o0 (next_of o0 U1) kl tcnt tcap tes te); auto.
    sep_apply (vmw_unlend gv U1 [] js1 t1 stk1 o0 4 Hi0).
    pop_tac gv U1 js1 t1 stk1.
    push_value gv U1 js1 (t1 - 1) stk1 v_value v.
    forward.
    replace (t1 - 1 + 1) with t1 by lia.
    fin_inv U1 js1 t1 (upd_Znth (t1 - 1) stk1 v).
    all: try (apply Forall_upd_Znth; auto).
  - fif; [ bad_br | ].
    forward.
    all: try solve [ptr_side].
    sep_apply (node4_close gv U1 o0 (next_of o0 U1) kl tcnt tcap tes te); auto.
    sep_apply (vmw_unlend gv U1 [] js1 t1 stk1 o0 4 Hi0).
    repeat match goal with |- semax _ _ (Ssequence (Sset _ _) _) _ =>
      forward; try solve [ptr_side] end.
    forward.
    forward_call (gv, U1, js1, t1, stk1, kl, ov).
    { repeat split; auto; try lia.
      eapply Forall_impl; [| exact Hjj]. intros j Hj'. simpl in Hj'. lia. }
    Intros vret. destruct vret as [[b U'] stk']. cbn [fst snd] in *.
    destruct b.
    + forward_if; [ bad_br | ].
      forward.
      Exists U' js1 t1 stk'. to_blank_all. entailer!.
      all: try (eapply grows_trans; eauto).
    + forward_if; [ | bad_br ].
      sep_apply (data_at__Tsh_join tValue v_value).
      forward.
      Exists 2 U' 0 stk'. entailer!. eapply grows_trans; eauto.
Qed.
