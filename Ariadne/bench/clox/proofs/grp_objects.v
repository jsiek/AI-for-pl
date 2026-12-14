(* Proofs of one group of a split run (ariadne/split.py).
   The proofs are split over grpA.v, grpB.v, grpB2.v and grpC.v (compiling them in
   one file takes about 40 minutes); this file re-exports them. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox.
Require Export Clox.grpA Clox.grpB Clox.grpB2 Clox.grpC.
#[export] Existing Instance NullExtension.Espec.

(* ===== group objects: copyString, printObject, adjustCapacity, tableSet ===== *)
From Flocq Require Core Binary BinarySingleNaN.
From Stdlib Require Lra Reals.
Require compcert.lib.IEEE754_extra.
Require Import Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.verif_object.
Require Clox.verif_table3.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

(* ---------- the load-factor test of tableSet: count + 1 > capacity * 0.75 ---------- *)
Module LoadFactor.
Import Stdlib.Reals.Reals Flocq.Core.Core Flocq.IEEE754.Binary Stdlib.micromega.Lra compcert.lib.IEEE754_extra.
Local Open Scope Z_scope.
Transparent Float.of_int Float.mul Float.cmp Float.compare Float.of_bits.

Definition c075 := Float.of_bits (Int64.repr 4604930618986332160).

Lemma c075_val : B2R 53 1024 c075 = (IZR 6755399441055744 * bpow radix2 (-53))%R /\
                 is_finite 53 1024 c075 = true.
Proof.
  replace c075 with (B754_finite 53 1024 false 6755399441055744 (-53)
         (Bits.binary_float_of_bits_aux_correct 52 11 eq_refl eq_refl eq_refl
            4604930618986332160)) by (vm_compute; reflexivity).
  split; reflexivity.
Qed.

Lemma c075_bounds : (0 <= B2R 53 1024 c075 <= 1)%R.
Proof.
  rewrite (proj1 c075_val). simpl bpow.
  assert (H : (0 < IZR (Z.pow_pos 2 53))%R) by (apply IZR_lt; reflexivity).
  split.
  - apply Rmult_le_pos; [apply IZR_le; lia | left; apply Rinv_0_lt_compat; exact H].
  - apply (Rmult_le_reg_r (IZR (Z.pow_pos 2 53))); [exact H|].
    rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r, Rmult_1_l.
    apply IZR_le. compute. discriminate.
Qed.

Lemma of_int_exact : forall n, B2R 53 1024 (Float.of_int n) = IZR (Int.signed n) /\
  is_finite 53 1024 (Float.of_int n) = true.
Proof.
  intros. unfold Float.of_int.
  destruct (BofZ_exact 53 1024 eq_refl eq_refl (Int.signed n)) as [A [B _]].
  { pose proof (Int.signed_range n). unfold Int.min_signed, Int.max_signed in H.
    simpl in H. split; lia. }
  auto.
Qed.

Lemma vexp : Valid_exp (SpecFloat.fexp 53 1024).
Proof. apply FLT_exp_valid. reflexivity. Qed.
Lemma vrnd : Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE).
Proof. apply BinarySingleNaN.valid_rnd_round_mode. Qed.

Lemma cmp_gt_075 : forall x y,
  Int.signed y < Int.signed x -> 0 <= Int.signed y ->
  Float.cmp Cgt (Float.of_int x) (Float.mul (Float.of_int y) c075) = true.
Proof.
  intros x y Hxy Hy.
  destruct (of_int_exact x) as [Ex Fx]. destruct (of_int_exact y) as [Ey Fy].
  destruct c075_val as [_ Fc]. pose proof c075_bounds as [Hc0 Hc1].
  unfold Float.cmp, Float.compare, Float.mul.
  match goal with |- context [Bmult 53 1024 ?p ?q] =>
    pose proof (Bmult_correct 53 1024 p q Float.binop_nan BinarySingleNaN.mode_NE (Float.of_int y) c075) as M end.
  match type of M with context [round ?a ?b ?c ?d] =>
    assert (Hr : (0 <= round a b c d <= IZR (Int.signed y))%R);
    [ | set (r := round a b c d) in * ] end.
  { assert (Hm : (0 <= B2R 53 1024 (Float.of_int y) * B2R 53 1024 c075 <= IZR (Int.signed y))%R).
    { rewrite Ey. split.
      - apply Rmult_le_pos; auto. apply IZR_le; lia.
      - rewrite <- (Rmult_1_r (IZR (Int.signed y))) at 2.
        apply Rmult_le_compat_l; auto. apply IZR_le; lia. }
    split.
    - rewrite <- (round_0 radix2 (SpecFloat.fexp 53 1024)
                    (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)).
      apply round_le; [exact vexp | exact vrnd | tauto].
    - rewrite <- Ey.
      rewrite <- (round_generic radix2 (SpecFloat.fexp 53 1024)
                    (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                    (B2R 53 1024 (Float.of_int y))) at 2.
      + apply round_le; [exact vexp | exact vrnd | rewrite Ey in *; tauto].
      + idtac.
      all: first [exact vrnd | exact vexp | apply generic_format_B2R]. }
  rewrite Rlt_bool_true in M.
  2:{ rewrite Rabs_pos_eq by tauto. apply (Rle_lt_trans _ (IZR (Int.signed y))); [tauto|].
      pose proof (Int.signed_range y). unfold Int.max_signed, Int.half_modulus, Int.modulus in H.
      simpl in H. simpl bpow. apply IZR_lt. lia. }
  destruct M as [M1 [M2 _]].
  rewrite Bcompare_correct; auto.
  2:{ rewrite M2, Fy, Fc. reflexivity. }
  rewrite M1, Ex. fold r.
  rewrite Rcompare_Gt; [reflexivity|].
  apply (Rle_lt_trans _ (IZR (Int.signed y))); [tauto|]. apply IZR_lt; exact Hxy.
Qed.

(* the test is false only if count + 1 <= capacity *)
Lemma load_ok : forall a b, 0 <= a <= Int.max_signed -> 0 <= b <= Int.max_signed ->
  Float.cmp Cgt (Float.of_int (Int.repr a))
    (Float.mul (Float.of_int (Int.repr b)) (Float.of_bits (Int64.repr 4604930618986332160))) = false ->
  a <= b.
Proof.
  intros a b Ha Hb H. fold c075 in H. destruct (Z_le_gt_dec a b) as [|Hgt]; auto.
  rewrite (cmp_gt_075 (Int.repr a) (Int.repr b)) in H; [discriminate| |];
  rewrite !Int.signed_repr by rep_lia; lia.
Qed.
End LoadFactor.

(* ---------- list helpers ---------- *)

Ltac pside := repeat match goal with |- _ /\ _ => split end; try (unfold MAXCAP in *; lia); auto.

Definition D_entry : reptype tEntry := (Vundef, (Vundef, (Vundef, (Vundef, Vundef)))).
Lemma D_entry_eq : default_val tEntry = D_entry.
Proof. reflexivity. Qed.
Definition X_entry : reptype tEntry := (nullval, (Vundef, (Vundef, (Vundef, Vundef)))).

Lemma In_upd_Znth_inv : forall {A} {d : Inhabitant A} i (l : list A) x y,
  In x (upd_Znth i l y) -> x = y \/ In x l.
Proof.
  intros. unfold upd_Znth in H.
  match type of H with context [if ?b then _ else _] => destruct b end; [|auto].
  apply in_app_or in H. destruct H as [H|[H|H]]; auto; right; eapply sublist_In; eauto.
Qed.

Lemma app_Zrepeat0 : forall {A} (l : list A) (x : A), l ++ Zrepeat x 0 = l.
Proof. intros. apply app_nil_r. Qed.

Lemma Forall_upd' : forall {A} {d : Inhabitant A} (P : A -> Prop) i (l : list A) x,
  Forall P l -> P x -> Forall P (upd_Znth i l x).
Proof.
  intros. rewrite Forall_forall in *. intros y Hy.
  apply In_upd_Znth_inv in Hy. destruct Hy as [->|Hy]; auto.
Qed.

(* ---------- adjustCapacity ---------- *)

Lemma table_heap_free : forall cap es e, table_heap cap es e |--
  !! (e = nullval -> cap = 0 /\ es = []) &&
  (if eq_dec e nullval then emp
   else malloc_token Ews (tarray tEntry cap) e * data_at Ews (tarray tEntry cap) es e).
Proof.
  intros. unfold table_heap. destruct (zeq cap 0).
  - normalize. rewrite if_true by auto. apply andp_right; [apply prop_right | auto].
    intros _. split; auto. apply Zlength_nil_inv; lia.
  - normalize. destruct (eq_dec e nullval) as [E|E].
    + subst e. entailer!.
      all: match goal with H : field_compatible _ _ nullval |- _ => destruct H as [Hp _]; contradiction end.
    + entailer!.
Qed.

Lemma body_adjustCapacity: semax_body Vprog Gprog f_adjustCapacity adjustCapacity_spec.
Proof.
  start_function.
  destruct H1 as [Hc [Hcap Hes]]. unfold MAXCAP in *.
  assert (Hnd : NoDup (map fst U)) by (destruct H3; auto).
  assert_PROP (0 <= cap <= Int.max_signed /\ Zlength es = cap /\ Forall entry_ok es) as Hth
    by (unfold table_heap; entailer!).
  destruct Hth as [Hcap' [Hlen Hok]].
  forward_call (existT (fun t => list (reptype t)) tEntry [], nullval, 0, c, 0, gv).
  { rewrite if_true by auto. cancel. }
  { simpl. repeat split; try rep_lia; auto. }
  destruct (zeq c 0) as [|_]; [lia|]. Intros ne.
  cbn [projT1 projT2].
  replace (sublist 0 (Z.min 0 c) [] ++ Zrepeat (default_val tEntry) (c - Z.min 0 c))
    with (Zrepeat (default_val tEntry) c) by list_solve.
  forward_for_simple_bound c (EX i : Z, PROP ()
     LOCAL (temp _entries ne; temp _table t; temp _capacity (vint c); gvars gv)
     SEP (mem_mgr gv; malloc_token Ews (tarray tEntry c) ne;
          data_at Ews (tarray tEntry c)
            (Zrepeat verif_table3.nil_entry i ++ Zrepeat (default_val tEntry) (c - i)) ne;
          data_at Ews tTable (table_val cnt cap e) t; table_heap cap es e; objlist_l gv U L U))%assert.
  { change (Zrepeat verif_table3.nil_entry 0) with (@nil (reptype tEntry)).
    rewrite app_nil_l. replace (c - 0) with c by lia. entailer!. }
  { assert_PROP (field_compatible (tarray tEntry c) [] ne) as Hfc by entailer!.
    forward.
    replace (Znth i (Zrepeat verif_table3.nil_entry i ++ Zrepeat (default_val tEntry) (c - i)))
      with D_entry by (rewrite <- D_entry_eq; list_solve).
    unfold D_entry. cbn [snd].
    change (Vlong (Int64.repr (Int.signed (Int.repr 0)))) with nullval.
    fold X_entry.
    rewrite (focus_elem Ews tEntry c i _ ne) by (auto; list_solve).
    rewrite upd_Znth_same by list_solve.
    rewrite (verif_table3.entry_value_split2 Ews X_entry).
    sep_apply (data_at_data_at_ Ews tValue (Vundef, (Vundef, (Vundef, Vundef)))
      (field_address tEntry (DOT _value) (field_address (tarray tEntry c) (SUB i) ne))).
    forward_call (field_address tEntry (DOT _value) (field_address (tarray tEntry c) (SUB i) ne),
                  1, false, Float.of_int (Int.repr 0), nullval).
    { entailer!.
      rewrite (verif_table3.arr_addr2 c i ne) by auto.
      rewrite verif_table3.eval_field_value by (apply verif_table3.fc_elem; auto).
      match goal with H : field_compatible tValue [] ?p |- _ =>
        destruct H as [Hp _]; destruct p; try contradiction; reflexivity end. }
    simpl fst.
    sep_apply (verif_table3.init_unfocus c i ne X_entry H1 Hfc).
    entailer!. }
  replace (c - c) with 0 by lia. rewrite app_Zrepeat0.
  forward.
  assert (Hnil_in : entry_in U verif_table3.nil_entry).
  { split; [left; reflexivity|]. unfold verif_table3.nil_entry, value_in. simpl snd.
    split; [exists 1; split; [reflexivity | lia]|].
    repeat split; simpl; auto.
    intro Hc3. apply Vint_inj in Hc3. apply (f_equal Int.unsigned) in Hc3.
    rewrite !Int.unsigned_repr in Hc3 by rep_lia. lia. }
  assert (Hnil_ok : entry_ok verif_table3.nil_entry).
  { unfold verif_table3.nil_entry, entry_ok, value_ok. simpl. repeat split; auto.
    all: rewrite Int.signed_repr by rep_lia; rep_lia. }
  forward.
  forward_loop
   (EX i : Z, EX cnt2 : Z, EX es2 : list (reptype tEntry),
    PROP (0 <= i <= cap; 0 <= cnt2 <= i; Zlength es2 = c; Forall (entry_in U) es2;
          Forall entry_ok es2; forall x, In x es2 -> fst x <> nullval -> In x es)
    LOCAL (temp _i__1 (vint i); temp _entries ne; temp _table t; temp _capacity (vint c); gvars gv)
    SEP (mem_mgr gv; malloc_token Ews (tarray tEntry c) ne; data_at Ews (tarray tEntry c) es2 ne;
         data_at Ews tTable (table_val cnt2 cap e) t; table_heap cap es e; objlist_l gv U L U))%assert
  continue:
   (EX i : Z, EX cnt2 : Z, EX es2 : list (reptype tEntry),
    PROP (0 <= i < cap; 0 <= cnt2 <= i + 1; Zlength es2 = c; Forall (entry_in U) es2;
          Forall entry_ok es2; forall x, In x es2 -> fst x <> nullval -> In x es)
    LOCAL (temp _i__1 (vint i); temp _entries ne; temp _table t; temp _capacity (vint c); gvars gv)
    SEP (mem_mgr gv; malloc_token Ews (tarray tEntry c) ne; data_at Ews (tarray tEntry c) es2 ne;
         data_at Ews tTable (table_val cnt2 cap e) t; table_heap cap es e; objlist_l gv U L U))%assert
  break:
   (EX cnt2 : Z, EX es2 : list (reptype tEntry),
    PROP (0 <= cnt2 <= cap; Zlength es2 = c; Forall (entry_in U) es2;
          Forall entry_ok es2; forall x, In x es2 -> fst x <> nullval -> In x es)
    LOCAL (temp _entries ne; temp _table t; temp _capacity (vint c); gvars gv)
    SEP (mem_mgr gv; malloc_token Ews (tarray tEntry c) ne; data_at Ews (tarray tEntry c) es2 ne;
         data_at Ews tTable (table_val cnt2 cap e) t; table_heap cap es e; objlist_l gv U L U))%assert.
  { assert (F1 : Forall (entry_in U) (Zrepeat verif_table3.nil_entry c))
      by (apply verif_table3.Forall_Zrepeat'; auto).
    assert (F2 : Forall entry_ok (Zrepeat verif_table3.nil_entry c))
      by (apply verif_table3.Forall_Zrepeat'; auto).
    assert (F3 : forall x, In x (Zrepeat verif_table3.nil_entry c) -> fst x <> nullval -> In x es).
    { intros x Hx Hn. unfold Zrepeat in Hx. apply repeat_spec in Hx. subst x.
      exfalso; apply Hn; reflexivity. }
    assert (F4 : Zlength (Zrepeat verif_table3.nil_entry c) = c) by (rewrite Zlength_Zrepeat; lia).
    Exists 0 0 (Zrepeat verif_table3.nil_entry c). unfold table_val. entailer!. }
  { Intros i cnt2 es2. unfold table_val.
    forward.
    forward_if.
    2: { forward. Exists cnt2 es2. entailer!. }
    assert (Hcap0 : cap <> 0) by lia.
    rewrite (table_heap_pos cap) by auto. Intros.
    assert_PROP (field_compatible (tarray tEntry cap) [] e) as Hfo by entailer!.
    forward.
    forward.
    rewrite (entry_add_ptr cap e i) by (auto; lia).
    destruct (entry_split' (Znth i es)) as (k & vt & vb & vn & vo & Ek).
    assert (Hein : entry_in U (Znth i es))
      by (rewrite Forall_forall in Hes; apply Hes; apply Znth_In; lia).
    assert (Heok : entry_ok (Znth i es))
      by (rewrite Forall_forall in Hok; apply Hok; apply Znth_In; lia).
    assert (Hia : In (Znth i es) es) by (apply Znth_In; lia).
    rewrite Ek in Hein, Hia, Heok. destruct Hein as [Hkn Hvin]. simpl in Hkn, Hvin.
    destruct Heok as [Hktc Hvok].
    rewrite (focus_elem Ews tEntry cap i es e) by (auto; lia).
    fixZk Ek. Intros.
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB i) e)) as Hfe
      by entailer!.
    pose proof (off0_fa _ Hfe) as Eo.
    forward.
    forward_if (PROP (k <> nullval)
      LOCAL (temp _t'8 k; temp _entry (field_address (tarray tEntry cap) (SUB i) e);
             temp _i__1 (vint i); temp _entries ne; temp _table t; temp _capacity (vint c); gvars gv)
      SEP (mem_mgr gv; malloc_token Ews (tarray tEntry c) ne; data_at Ews (tarray tEntry c) es2 ne;
           data_at Ews tTable (vint cnt2, (vint cap, e)) t;
           malloc_token Ews (tarray tEntry cap) e;
           data_at Ews (tarray tEntry i) (sublist 0 i es) e;
           data_at Ews tEntry (k, (vt, (vb, (vn, vo)))) (field_address (tarray tEntry cap) (SUB i) e);
           data_at Ews (tarray tEntry (cap - (i + 1))) (sublist (i + 1) cap es)
             (field_address0 (tarray tEntry cap) (SUB (i + 1)) e);
           objlist_l gv U L U))%assert.
    { destruct Hkn as [-> | Hk6].
      - apply denote_tc_test_eq_split; apply valid_pointer_null.
      - apply denote_tc_test_eq_split; [| apply valid_pointer_null].
        vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto;
                             eapply string_not_lent; eauto]). }
    { forward.
      unf Ews cap i es e Hfo Ek.
      Exists i cnt2 es2. rewrite (table_heap_pos cap) by auto. unfold table_val. entailer!. }
    { forward. entailer!. }
    Intros.
    destruct Hkn as [-> | Hk6]; [contradiction|].
    forward.
    forward_call (Ews, ne, c, es2, k, gv, U, L).
    Intros j.
    forward.
    forward.
    assert_PROP (field_compatible (tarray tEntry c) [] ne) as Hfn by entailer!.
    rewrite (focus_elem Ews tEntry c j es2 ne) by (auto; lia).
    rewrite (entry_value_split' Ews (Znth j es2)). Intros.
    assert (Hfe2 : field_compatible tEntry [] (field_address (tarray tEntry c) (SUB j) ne))
      by (apply verif_table3.fc_elem; auto; lia).
    pose proof (off0_fa _ Hfe2) as Eo2.
    forward.
    rewrite (entry_value_split' Ews (k, (vt, (vb, (vn, vo))))). simpl fst. simpl snd.
    assert (Ev1 : field_address tEntry (DOT _value) (field_address (tarray tEntry cap) (SUB i) e) =
                  offset_val 8 (field_address (tarray tEntry cap) (SUB i) e))
      by (rewrite field_compatible_field_address by auto with field_compatible; reflexivity).
    assert (Ev2 : field_address tEntry (DOT _value) (field_address (tarray tEntry c) (SUB j) ne) =
                  offset_val 8 (field_address (tarray tEntry c) (SUB j) ne))
      by (rewrite field_compatible_field_address by auto with field_compatible; reflexivity).
    rewrite Ev1, Ev2.
    sep_apply (data_at_data_at_ Ews tValue (snd (Znth j es2))
                 (offset_val 8 (field_address (tarray tEntry c) (SUB j) ne))).
    forward_call (Ews, offset_val 8 (field_address (tarray tEntry c) (SUB j) ne),
                  offset_val 8 (field_address (tarray tEntry cap) (SUB i) e),
                  (vt, (vb, (vn, vo))), false).
    { cbv iota. cancel. }
    cbv iota. rewrite <- Ev1, <- Ev2.
    sep_apply (entry_join Ews k (vt, (vb, (vn, vo))) (field_address (tarray tEntry c) (SUB j) ne)).
    sep_apply (unfocus_entry_upd Ews c j es2 ne (k, (vt, (vb, (vn, vo)))) ltac:(lia) ltac:(auto) Hfn).
    sep_apply (entry_join Ews k (vt, (vb, (vn, vo))) (field_address (tarray tEntry cap) (SUB i) e)).
    sep_apply (unfocus_entry Ews cap i es e (k, (vt, (vb, (vn, vo)))) ltac:(lia) ltac:(auto) Hfo Ek).
    forward. forward.
    Exists i (cnt2 + 1) (upd_Znth j es2 (k, (vt, (vb, (vn, vo))))).
    rewrite (table_heap_pos cap) by auto. unfold table_val. entailer!.
    split; [|split].
    - apply Forall_upd'; auto. apply (proj1 (Forall_forall _ _) Hes _ Hia).
    - apply Forall_upd'; auto. apply (proj1 (Forall_forall _ _) Hok _ Hia).
    - intros x Hx Hn. apply In_upd_Znth_inv in Hx. destruct Hx as [->|Hx]; auto. }
  { Intros i cnt2 es2. forward. Exists (i + 1) cnt2 es2. entailer!. }
  Intros cnt2 es2. unfold table_val.
  sep_apply (table_heap_free cap es e). Intros.
  assert_PROP (is_pointer_or_null e) as Hpe
    by (destruct (eq_dec e nullval) as [E|E]; [subst e; entailer! | entailer!]).
  forward. forward.
  forward_call (existT (fun t => list (reptype t)) tEntry es, e, cap, 0, (32 * cap)%Z, gv).
  { cbn [projT1 projT2]. cancel. }
  destruct (zeq 0 0); [|lia]. Intros vr.
  forward. forward.
  Exists cnt2 es2 ne. unfold table_val.
  rewrite (table_heap_pos c) by lia.
  entailer!.
  unfold table_in, MAXCAP.
  repeat match goal with |- _ /\ _ => split end; try lia; auto.
Qed.

(* ---------- tableSet ---------- *)

Lemma body_tableSet: semax_body Vprog Gprog f_tableSet tableSet_spec.
Proof.
  start_function.
  match goal with H : table_in _ _ _ _ |- _ => destruct H as [Hc [Hcap Hes]] end.
  unfold MAXCAP in Hcap.
  match goal with H : lent_ok _ _ |- _ => rename H into Hlo end.
  match goal with H : U_ok _ |- _ => rename H into HU end.
  match goal with H : In (key, 6) _ |- _ => rename H into Hkey end.
  match goal with H : value_in _ _ |- _ => rename H into Hvin0 end.
  assert (Hnd : NoDup (map fst U)) by (destruct HU; auto).
  assert (HL : ~ In key L) by (eapply string_not_lent; eauto).
  assert (Hvok : value_ok v) by (eapply value_in_ok; eauto).
  assert_PROP (0 <= cap <= Int.max_signed /\ Zlength es = cap /\ Forall entry_ok es) as Hth
    by (unfold table_heap; entailer!).
  destruct Hth as [Hcap' [Hlen Hok]].
  unfold table_val.
  forward. forward.
  forward_if (EX cnt1 : Z, EX cap1 : Z, EX es1 : list (reptype tEntry), EX e1 : val,
     PROP (cap <= cap1; table_in U cnt1 cap1 es1; cnt1 + 1 <= cap1;
           forall x, In x es1 -> fst x <> nullval -> In x es)
     LOCAL (temp _table t; temp _key key; temp _value vp; gvars gv)
     SEP (mem_mgr gv; data_at Ews tTable (table_val cnt1 cap1 e1) t; table_heap cap1 es1 e1;
          objlist_l gv U L U; data_at shv tValue v vp))%assert.
  - forward.
    forward_call (cap).
    forward.
    set (c := (if cap <? 8 then 8 else 2 * cap)%Z).
    assert (Hcc : cap < c /\ 0 < c <= MAXCAP).
    { unfold c, MAXCAP in *. destruct (cap <? 8) eqn:E.
      - apply Z.ltb_lt in E. lia.
      - apply Z.ltb_ge in E. lia. }
    forward_call (gv, t, cnt, cap, es, e, U, L, c).
    { unfold table_in. pside. }
    Intros vr. destruct vr as [[cnt' es'] e']. simpl fst in *. simpl snd in *.
    Exists cnt' c es' e'. entailer!.
  - forward. Exists cnt cap es e. entailer!.
    assert (cnt + 1 <= Zlength es) by (apply LoadFactor.load_ok; auto; rep_lia).
    split; [unfold table_in, MAXCAP; split; [lia | split; [lia | auto]] | lia].
  - Intros cnt1 cap1 es1 e1.
    match goal with H : table_in U cnt1 cap1 es1 |- _ => destruct H as [Hc1 [Hcap1 Hes1]] end.
    assert (Hcap0 : cap1 <> 0) by lia.
    rewrite table_heap_pos by auto. Intros.
    unfold table_val.
    forward. forward.
    forward_call (Ews, e1, cap1, es1, key, gv, U, L).
    Intros i.
    forward.
    try rewrite <- (field_address_eq_fold cap1 i e1).
    match goal with H : fst (Znth i es1) = nullval \/ _ |- _ => rename H into Hk end.
    assert_PROP (field_compatible (tarray tEntry cap1) [] e1) as Hfc by entailer!.
    rewrite (focus_elem Ews tEntry cap1 i es1 e1) by (auto; lia).
    destruct (entry_split' (Znth i es1)) as (k & vt & vb & vn & vo & Ek).
    assert (Hein : entry_in U (Znth i es1))
      by (rewrite Forall_forall in Hes1; apply Hes1; apply Znth_In; lia).
    assert (Heok : entry_ok (Znth i es1))
      by (match goal with H : Forall entry_ok es1 |- _ => rewrite Forall_forall in H; apply H end;
          apply Znth_In; lia).
    rewrite Ek in Hk, Hein, Heok. simpl in Hk. destruct Hein as [_ Hvin]. simpl snd in Hvin.
    destruct Heok as [Hktc Hvok'].
    fixZk Ek. Intros.
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap1) (SUB i) e1)) as Hfe
      by entailer!.
    pose proof (off0_fa _ Hfe) as Eo.
    pose proof (off8_fa _ Hfe) as Eo8.
    forward.
    destruct Hvin as [[z [-> Hz]] Hvin].
    destruct Hk as [-> | ->].
    + (* an empty slot or a tombstone *)
      forward.
      change (bool2val (Int64.cmpu Ceq Int64.zero (Int64.repr (Int.signed (Int.repr 0)))))
        with (Vint Int.one).
      forward_if (PROP ()
        LOCAL (temp _t'3 (Val.of_bool (Z.eqb z 1));
               temp _entry (field_address (tarray tEntry cap1) (SUB i) e1);
               temp _isNewKey (Vint Int.one);
               temp _table t; temp _key key; temp _value vp; gvars gv)
        SEP (data_at Ews (tarray tEntry i) (sublist 0 i es1) e1;
             data_at Ews tEntry (nullval, (vint z, (vb, (vn, vo))))
               (field_address (tarray tEntry cap1) (SUB i) e1);
             data_at Ews (tarray tEntry (cap1 - (i + 1))) (sublist (i + 1) cap1 es1)
               (field_address0 (tarray tEntry cap1) (SUB (i + 1)) e1);
             objlist_l gv U L U; mem_mgr gv;
             data_at Ews tTable (vint cnt1, (vint cap1, e1)) t;
             malloc_token Ews (tarray tEntry cap1) e1; data_at shv tValue v vp))%assert.
      * forward. forward. entailer!.
        unfold bool2val. destruct (zeq z 1) as [->|Hn]; [reflexivity|].
        rewrite (proj2 (Z.eqb_neq z 1) Hn). reflexivity.
      * match goal with H : typed_false _ _ |- _ => compute in H; discriminate H end.
      * forward_if (PROP ()
          LOCAL (temp _entry (field_address (tarray tEntry cap1) (SUB i) e1);
                 temp _isNewKey (Vint Int.one);
                 temp _table t; temp _key key; temp _value vp; gvars gv)
          SEP (data_at Ews (tarray tEntry i) (sublist 0 i es1) e1;
               data_at Ews tEntry (nullval, (vint z, (vb, (vn, vo))))
                 (field_address (tarray tEntry cap1) (SUB i) e1);
               data_at Ews (tarray tEntry (cap1 - (i + 1))) (sublist (i + 1) cap1 es1)
                 (field_address0 (tarray tEntry cap1) (SUB (i + 1)) e1);
               objlist_l gv U L U; mem_mgr gv;
               data_at Ews tTable (vint (if z =? 1 then cnt1 + 1 else cnt1), (vint cap1, e1)) t;
               malloc_token Ews (tarray tEntry cap1) e1; data_at shv tValue v vp))%assert.
        -- forward. forward.
           destruct (z =? 1); [|match goal with H : typed_true _ _ |- _ => compute in H; discriminate H end].
           entailer!.
        -- forward.
           destruct (z =? 1); [match goal with H : typed_false _ _ |- _ => compute in H; discriminate H end|].
           entailer!.
        -- forward.
           fold (data_at Ews tEntry (key, (vint z, (vb, (vn, vo))))
                   (field_address (tarray tEntry cap1) (SUB i) e1)).
           rewrite entry_value_split'. simpl fst. simpl snd. Intros.
           forward_call (shv, field_address tEntry (DOT _value) (field_address (tarray tEntry cap1) (SUB i) e1), vp, v, false).
           { entailer!. simpl typeof. rewrite verif_table3.eval_field_value by auto.
             match goal with H : Zlength (sublist 0 i es1) = i |- _ => rewrite H in * end.
             match goal with H : field_compatible tValue [] vp |- _ => destruct H as [Hp _] end.
             match goal with H : field_compatible tValue [] (field_address tEntry (DOT _value) _) |- _ =>
               destruct H as [Hq _] end.
             destruct vp; try contradiction.
             destruct (field_address tEntry (DOT _value) _); try contradiction. reflexivity. }
           { cancel. }
           sep_apply (entry_join Ews key v (field_address (tarray tEntry cap1) (SUB i) e1)).
           sep_apply (unfocus_entry_upd Ews cap1 i es1 e1 (key, v) ltac:(lia) ltac:(auto) Hfc).
           forward.
           Exists true (if z =? 1 then cnt1 + 1 else cnt1) (Zlength es1) (upd_Znth i es1 (key, v)) e1.
           rewrite (table_heap_pos (Zlength es1)) by auto. unfold table_val.
           entailer!.
           assert (Hktc' : tc_val (tptr tString) key) by (simpl; auto).
           split; [split|].
           ++ unfold table_in.
              split; [destruct (z =? 1); lia|]. split; [auto|].
              apply Forall_upd'; auto. split; [right; auto | auto].
           ++ intros x Hx Hn. apply In_upd_Znth_inv in Hx. destruct Hx as [->|Hx]; auto.
           ++ apply Forall_upd'; auto. split; auto.
    + (* the key is already there *)
      assert (Hpk : isptr key)
        by (destruct HU as [_ HF]; rewrite Forall_forall in HF; apply (HF _ Hkey)).
      destruct key as [| | | | | bk ok]; try contradiction.
      forward.
      { entailer!. apply denote_tc_test_eq_split; [| apply valid_pointer_null].
        vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto]). }
      change (bool2val false) with (Vint Int.zero).
      forward_if (PROP ()
        LOCAL (temp _t'3 (Vint Int.zero);
               temp _entry (field_address (tarray tEntry cap1) (SUB i) e1);
               temp _isNewKey (Vint Int.zero);
               temp _table t; temp _key (Vptr bk ok); temp _value vp; gvars gv)
        SEP (data_at Ews (tarray tEntry i) (sublist 0 i es1) e1;
             data_at Ews tEntry (Vptr bk ok, (vint z, (vb, (vn, vo))))
               (field_address (tarray tEntry cap1) (SUB i) e1);
             data_at Ews (tarray tEntry (cap1 - (i + 1))) (sublist (i + 1) cap1 es1)
               (field_address0 (tarray tEntry cap1) (SUB (i + 1)) e1);
             objlist_l gv U L U; mem_mgr gv;
             data_at Ews tTable (vint cnt1, (vint cap1, e1)) t;
             malloc_token Ews (tarray tEntry cap1) e1; data_at shv tValue v vp))%assert.
      * match goal with H : typed_true _ _ |- _ => compute in H; discriminate H end.
      * forward. entailer!.
      * forward_if (PROP ()
          LOCAL (temp _entry (field_address (tarray tEntry cap1) (SUB i) e1);
                 temp _isNewKey (Vint Int.zero);
                 temp _table t; temp _key (Vptr bk ok); temp _value vp; gvars gv)
          SEP (data_at Ews (tarray tEntry i) (sublist 0 i es1) e1;
               data_at Ews tEntry (Vptr bk ok, (vint z, (vb, (vn, vo))))
                 (field_address (tarray tEntry cap1) (SUB i) e1);
               data_at Ews (tarray tEntry (cap1 - (i + 1))) (sublist (i + 1) cap1 es1)
                 (field_address0 (tarray tEntry cap1) (SUB (i + 1)) e1);
               objlist_l gv U L U; mem_mgr gv;
               data_at Ews tTable (vint cnt1, (vint cap1, e1)) t;
               malloc_token Ews (tarray tEntry cap1) e1; data_at shv tValue v vp))%assert.
        -- exfalso. match goal with H : 0 <> 0 |- _ => apply H; reflexivity end.
        -- forward. entailer!.
        -- forward.
           fold (data_at Ews tEntry (Vptr bk ok, (vint z, (vb, (vn, vo))))
                   (field_address (tarray tEntry cap1) (SUB i) e1)).
           rewrite entry_value_split'. simpl fst. simpl snd. Intros.
           forward_call (shv, field_address tEntry (DOT _value) (field_address (tarray tEntry cap1) (SUB i) e1), vp, v, false).
           { entailer!. simpl typeof. rewrite verif_table3.eval_field_value by auto.
             match goal with H : Zlength (sublist 0 i es1) = i |- _ => rewrite H in * end.
             match goal with H : field_compatible tValue [] vp |- _ => destruct H as [Hp _] end.
             match goal with H : field_compatible tValue [] (field_address tEntry (DOT _value) _) |- _ =>
               destruct H as [Hq _] end.
             destruct vp; try contradiction.
             destruct (field_address tEntry (DOT _value) _); try contradiction. reflexivity. }
           { cancel. }
           sep_apply (entry_join Ews (Vptr bk ok) v (field_address (tarray tEntry cap1) (SUB i) e1)).
           sep_apply (unfocus_entry_upd Ews cap1 i es1 e1 (Vptr bk ok, v) ltac:(lia) ltac:(auto) Hfc).
           forward.
           Exists false cnt1 (Zlength es1) (upd_Znth i es1 (Vptr bk ok, v)) e1.
           rewrite (table_heap_pos (Zlength es1)) by auto. unfold table_val.
           entailer!.
           split; [split|].
           ++ unfold table_in.
              split; [lia|]. split; [auto|].
              apply Forall_upd'; auto. split; [right; auto | auto].
           ++ intros x Hx Hn. apply In_upd_Znth_inv in Hx. destruct Hx as [->|Hx]; auto.
           ++ apply Forall_upd'; auto. split; auto.
Qed.

(* ---------- copyString ---------- *)

Lemma chars_split_sh : forall sh s cp,
  data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp =
  data_at sh (tarray tschar (Zlength s)) (map Vbyte s) cp *
  data_at sh (tarray tschar (Zlength s + 1 - Zlength s)) (map Vbyte [Byte.zero])
    (field_address0 (tarray tschar (Zlength s + 1)) (SUB (Zlength s)) cp).
Proof.
  intros. rewrite map_app.
  apply (split2_data_at_Tarray_app (Zlength s) (Zlength s + 1) sh tschar (map Vbyte s) (map Vbyte [Byte.zero])).
  - list_solve.
  - list_solve.
Qed.

(* the source chars as an array of a readable share, and what restores the rest *)
Definition cs_sh (lit : bool) (shc : share) : share := if lit then Ers else shc.

Definition cs_frame (gv : globals) (lit : bool) (bs : list byte) (c : val) : mpred :=
  if lit then
    data_at Ers (tarray tschar (Zlength bs + 1 - Zlength bs)) (map Vbyte [Byte.zero])
      (field_address0 (tarray tschar (Zlength bs + 1)) (SUB (Zlength bs)) c) *
    (cstring Ers bs c -* lits gv)
  else lits gv.

Lemma cs_open : forall gv lit shc bs c,
  (lit = true -> is_lit gv c bs) -> ~ In Byte.zero bs ->
  lits gv * (if lit then emp else data_at shc (tarray tschar (Zlength bs)) (map Vbyte bs) c) |--
  data_at (cs_sh lit shc) (tarray tschar (Zlength bs)) (map Vbyte bs) c * cs_frame gv lit bs c.
Proof.
  intros. unfold cs_sh, cs_frame. destruct lit.
  - rewrite sepcon_emp.
    eapply derives_trans; [apply (lits_focus' gv c bs (H eq_refl))|].
    unfold cstring at 1. normalize.
    rewrite chars_split_sh. cancel.
  - cancel.
Qed.

Lemma cs_close : forall gv lit shc bs c,
  ~ In Byte.zero bs ->
  data_at (cs_sh lit shc) (tarray tschar (Zlength bs)) (map Vbyte bs) c * cs_frame gv lit bs c |--
  lits gv * (if lit then emp else data_at shc (tarray tschar (Zlength bs)) (map Vbyte bs) c).
Proof.
  intros. unfold cs_sh, cs_frame. destruct lit; cbv iota.
  - rewrite sepcon_emp.
    assert (Hc : data_at Ers (tarray tschar (Zlength bs)) (map Vbyte bs) c *
                 data_at Ers (tarray tschar (Zlength bs + 1 - Zlength bs)) (map Vbyte [Byte.zero])
                   (field_address0 (tarray tschar (Zlength bs + 1)) (SUB (Zlength bs)) c)
                 |-- cstring Ers bs c).
    { unfold cstring. rewrite chars_split_sh. entailer!. }
    sep_apply Hc. sep_apply (modus_ponens_wand (cstring Ers bs c) (lits gv)). cancel.
  - cancel.
Qed.

Lemma chars_join_q : forall bs q,
  data_at Ews (tarray tschar (Zlength bs)) (map Vbyte bs) q *
  data_at Ews (tarray tschar (Zlength bs + 1 - Zlength bs)) [Vundef]
    (field_address0 (tarray tschar (Zlength bs + 1)) (SUB (Zlength bs)) q)
  |-- data_at Ews (tarray tschar (Zlength bs + 1)) (map Vbyte bs ++ [Vundef]) q.
Proof.
  intros.
  rewrite (split2_data_at_Tarray_app (Zlength bs) (Zlength bs + 1) Ews tschar (map Vbyte bs) [Vundef])
    by list_solve.
  cancel.
Qed.

Lemma body_copyString: semax_body Vprog Gprog f_copyString copyString_spec.
Proof.
  start_function.
  match goal with H : lit = true -> _ |- _ => rename H into Hlit end.
  match goal with H : ~ In Byte.zero bs |- _ => rename H into Hz end.
  match goal with H : Zlength bs < Int.max_signed |- _ => rename H into Hlen end.
  match goal with H : trace_ok js L |- _ => rename H into Htr end.
  match goal with H : incl L _ |- _ => rename H into Hincl end.
  match goal with H : ni = true -> _ |- _ => rename H into Hni end.
  rewrite vmw_ni_split. Intros.
  sep_apply (cs_open gv lit shc bs c Hlit Hz).
  set (sh' := cs_sh lit shc).
  assert (Hsh : readable_share sh') by (unfold sh', cs_sh; destruct lit; auto).
  forward_call (sh', c, bs, Zlength bs).
  { cancel. }
  all: try (pose proof (Zlength_nonneg bs); repeat split; rep_lia).
  Intros hv.
  rewrite vm_state_ni_unfold. Intros frs gl st ini os.
  match goal with H : vm_props_ni _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Hvp end.
  sep_apply (vm_strings_focus gv U frs js t stk gl st ini (head_ptr os) (head_ptr U)).
  Intros cnt cap es e.
  match goal with H : table_in U cnt cap es |- _ => rename H into Hti end.
  assert_PROP (NoDup (map fst os)) as Hnd by (sep_apply (open_chain_nodup gv U os (head_ptr os)); entailer!).
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos
    by (sep_apply (open_chain_in gv U os (head_ptr os)); entailer!).
  pose proof (lent_ok_os_ni _ _ _ _ _ _ _ _ _ _ Hvp Hnd Hos) as Hlo.
  pose proof (vm_props_ni_Uok _ _ _ _ _ _ _ _ _ _ Hvp) as HU.
  unfold strings_addr.
  forward_call (gv, field_address tVM (DOT _strings) (gv _vm), Ews, cnt, cap, es, e, U, L ++ map fst os, c, sh', bs, hv).
  all: try (repeat match goal with |- _ /\ _ => split end; solve [auto | rep_lia]).
  all: try cancel.
  Intros r.
  change (field_address tVM (DOT _strings) (gv _vm)) with (strings_addr gv).
  sep_apply (vm_strings_back gv frs js t stk gl ini (head_ptr os) (head_ptr U) (table_val cnt cap e)).
  sep_apply (table_at_fold U cnt cap es e Hti).
  match goal with H : null_or U 6 r |- _ => destruct H as [-> | Hrin] end.
  - forward_if.
    { exfalso; discriminate. }
    forward_call (existT (fun t => list (reptype t)) tschar [], nullval, 0, Zlength bs + 1, 0, gv).
    { rewrite if_true by auto. cancel. }
    all: try (simpl; repeat match goal with |- _ /\ _ => split end; solve [auto | rep_lia]).
    pose proof (Zlength_nonneg bs) as Hbs0.
    destruct (zeq (Zlength bs + 1) 0); [lia|]. Intros q.
    cbn [projT1 projT2].
    replace (sublist 0 (Z.min 0 (Zlength bs + 1)) [] ++
             Zrepeat (default_val tschar) (Zlength bs + 1 - Z.min 0 (Zlength bs + 1)))
      with (Zrepeat Vundef (Zlength bs) ++ [Vundef]) by list_solve.
    assert_PROP (field_compatible (tarray tschar (Zlength bs + 1)) [] q) as Hfq by entailer!.
    rewrite (split2_data_at_Tarray_app (Zlength bs) (Zlength bs + 1) Ews tschar
               (Zrepeat Vundef (Zlength bs)) [Vundef]) by list_solve.
    Intros.
    forward_call (Ews, sh', q, c, Zlength bs, bs).
    sep_apply (chars_join_q bs q).
    forward.
    replace (upd_Znth (Zlength bs) (map Vbyte bs ++ [Vundef]) (vint 0))
      with (map Vbyte (bs ++ [Byte.zero]))
      by (rewrite map_app; change (map Vbyte [Byte.zero]) with [vint 0]; list_solve).
    sep_apply (cs_close gv lit shc bs c Hz).
    sep_apply (vm_state_fold_ni ni gv U L js t stk frs gl (table_val cnt cap e) ini os Hvp).
    sep_apply (vmw_ni_fold ni gv U L js t stk).
    forward_call (gv, U, L, js, t, stk, q, bs, hv, hs, ni).
    all: try exact Hni.
    Intros vret. destruct vret as [q' stk']. simpl fst in *. simpl snd in *.
    forward.
    Exists ((q', 6) :: U) q' stk'.
    entailer!.
    all: first [apply grows_cons | (left; reflexivity) | (split; [apply grows_cons | left; reflexivity])].
  - assert (Hpr : isptr r)
      by (destruct HU as [_ HF]; rewrite Forall_forall in HF; apply (HF _ Hrin)).
    assert (Hnl : ~ In r (L ++ map fst os)) by (eapply string_not_lent; eauto).
    destruct r as [| | | | | br orr]; try contradiction.
    forward_if.
    { apply denote_tc_test_eq_split; [| apply valid_pointer_null].
      vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto; apply U_nodup; auto]). }
    + sep_apply (vm_state_fold_ni ni gv U L js t stk frs gl (table_val cnt cap e) ini os Hvp).
      sep_apply (cs_close gv lit shc bs c Hz).
      forward.
      Exists U (Vptr br orr) stk. rewrite vmw_ni_split. entailer!. apply grows_refl.
    + discriminate.
Qed.

(* ---------- printObject ---------- *)

Lemma po_open : forall gv stk sh vp (v : reptype tValue) src U js t,
  readable_share sh ->
  val_arg gv stk sh vp v src * vm_state gv U [] js t stk |--
  EX sh' : share, EX os : list (val * Z),
   !! (readable_share sh' /\ U_ok U /\ Forall (fun e => In (fst e, 7) U) os) &&
   (data_at sh' tValue v vp * objlist_l gv U (map fst os) U * open_chain gv U os (head_ptr os) *
    (data_at sh' tValue v vp * objlist_l gv U (map fst os) U * open_chain gv U os (head_ptr os) -*
      val_arg gv stk sh vp v src * vm_state gv U [] js t stk)).
Proof.
  intros. rewrite vm_state_unfold. Intros frs gl st ini os.
  match goal with H0 : vm_props _ _ _ _ _ _ _ _ _ |- _ => rename H0 into Hp end.
  assert (HU : U_ok U) by (eapply vm_props_Uok; eauto).
  assert_PROP (Forall (fun e => In (fst e, 7) U) os) as Hos
    by (sep_apply (open_chain_in gv U os (head_ptr os)); entailer!).
  simpl app.
  destruct src as [k|].
  - unfold val_arg. Intros. subst vp v.
    match goal with H : (0 <= k < 16384)%Z |- _ => rename H into Hk end.
    pose proof Hp as Hp'. destruct Hp' as (_&_&_&_&_&Hl&_).
    Exists Ews os.
    sep_apply (vm_slot_focus gv frs js t stk gl st ini (head_ptr os) (head_ptr U) k Hk Hl).
    entailer!.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tValue (Znth k stk) (stack_slot gv k))
                 (vm_data gv frs js t stk gl st ini (head_ptr os) (head_ptr U))).
    Exists frs gl st ini os. simpl app. entailer!.
  - unfold val_arg. Exists sh os. entailer!.
    rewrite <- wand_sepcon_adjoint. Exists frs gl st ini os. simpl app. entailer!.
Qed.

Lemma kind_ne : forall U q k q' k', U_ok U -> In (q, k) U -> In (q', k') U -> k <> k' -> q <> q'.
Proof.
  intros U q k q' k' [Hnd _] H1 H2 Hk E. subst q'. apply Hk. eapply nodup_kind; eauto.
Qed.

Lemma notin_os : forall U (os : list (val * Z)) q k, U_ok U -> Forall (fun e => In (fst e, 7) U) os ->
  In (q, k) U -> k <> 7 -> ~ In q (map fst os).
Proof.
  intros U os q k HU Hos Hq Hk Hin. apply list_in_map_inv in Hin. destruct Hin as [[u i] [E Hin]].
  simpl in E. subst u. rewrite Forall_forall in Hos. specialize (Hos _ Hin). simpl in Hos.
  apply Hk. destruct HU as [Hnd _]. eapply nodup_kind; eauto.
Qed.

Lemma notin_cons' : forall (q a : val) l, q <> a -> ~ In q l -> ~ In q (a :: l).
Proof. intros q a l H1 H2 [E|E]; [congruence | contradiction]. Qed.

Ltac notin_tac :=
  repeat (apply notin_cons'; [eapply kind_ne; [eassumption | eassumption | eassumption | lia] |]);
  eapply notin_os; [eassumption | eassumption | eassumption | lia].

Lemma open_chain_hdr : forall gv U os p u, In u (map fst os) ->
  open_chain gv U os p |-- EX nx : val, data_at Ews tObj (vint 7, nx) u *
    (data_at Ews tObj (vint 7, nx) u -* open_chain gv U os p).
Proof.
  induction os as [|[u' i] os IH]; intros p u Hin; simpl in Hin |- *; [contradiction|].
  Intros c. destruct Hin as [E|Hin].
  - subst u'. Exists (next_of u U). cancel.
    rewrite <- wand_sepcon_adjoint. Exists c. entailer!.
  - sep_apply (IH (head_ptr os) u Hin). Intros nx. Exists nx. cancel.
    rewrite <- wand_sepcon_adjoint. Exists c. entailer!.
    rewrite sepcon_comm. apply modus_ponens_wand.
Qed.

Lemma str_struct : forall (h : reptype tObj) (l c hs o : val),
  field_compatible tString [] o ->
  data_at Ews tString (h, (l, (c, hs))) o =
  data_at Ews tObj h o * field_at Ews tString (DOT _length) l o *
  field_at Ews tString (DOT _chars) c o * field_at Ews tString (DOT _hash) hs o *
  spacer Ews 20 24 o * spacer Ews 36 40 o.
Proof.
  intros. rewrite <- blk6 by auto.
  symmetry. apply data_at_singleton_array_eq. reflexivity.
Qed.

Definition nm_pred (nm : val) (ho : reptype tObj) (ln cs hs : val) (s : list byte) : mpred :=
  if eq_dec nm nullval then emp
  else data_at Ews tString (ho, (ln, (cs, hs))) nm * cstring Ews s cs.

Lemma fn_focus : forall gv U LL f,
  U_ok U -> In (f, 3) U -> ~ In f LL -> (forall q, In (q, 6) U -> ~ In q LL) ->
  objlist_l gv U LL U |--
  EX nx : val, EX nm : val, EX ho : reptype tObj, EX ln : val, EX cs : val, EX hs : val, EX s : list byte,
    data_at Ews tObj (vint 3, nx) f *
    field_at Ews tFunction (DOT _name) nm f * nm_pred nm ho ln cs hs s *
    (data_at Ews tObj (vint 3, nx) f *
     field_at Ews tFunction (DOT _name) nm f * nm_pred nm ho ln cs hs s -* objlist_l gv U LL U).
Proof.
  intros gv U LL f HU Hf HfL Hs.
  assert (Hnd : NoDup (map fst U)) by (destruct HU; auto).
  rewrite (objlist_l_lend gv U LL U f 3 Hf HfL Hnd) at 1. unfold node at 1.
  unfold obj_body at 1.
  Intros ar uc nm bs ls cap code lines. Intros vals vcap varr.
  unfold fun_body at 1. Intros.
  match goal with H : null_or U 6 nm |- _ => pose proof H as Hnm end.
  destruct Hnm as [-> | Hnm].
  - Exists (next_of f U) nullval (default_val tObj) Vundef Vundef Vundef (@nil byte).
    unfold nm_pred. rewrite if_true by auto. cancel.
    rewrite <- wand_sepcon_adjoint.
    rewrite (objlist_l_lend gv U LL U f 3 Hf HfL Hnd). unfold node. unfold obj_body.
    Exists ar uc nullval bs ls cap code lines. Exists vals vcap varr. unfold fun_body.
    entailer!.
  - assert (Hnl : ~ In nm (f :: LL)).
    { apply notin_cons'; [eapply kind_ne; eauto; lia | apply Hs; auto]. }
    assert (Hnp : isptr nm).
    { destruct HU as [_ Hfa]. rewrite Forall_forall in Hfa. apply (Hfa _ Hnm). }
    rewrite (objlist_l_lend gv U (f :: LL) U nm 6 Hnm Hnl Hnd) at 1. unfold node at 1.
    unfold obj_body at 1. Intros s cp h.
    assert_PROP (field_compatible tString [] nm) as Hfc by (entailer!; eapply fc_base; eauto).
    Exists (next_of f U) nm (vint 6, next_of nm U) (vint (Zlength s)) cp (Vint h) s.
    unfold nm_pred. rewrite if_false by (intro E; subst; contradiction).
    rewrite str_struct by auto. unfold cstring. entailer!.
    rewrite <- wand_sepcon_adjoint. Intros.
    rewrite (objlist_l_lend gv U LL U f 3 Hf HfL Hnd).
    rewrite (objlist_l_lend gv U (f :: LL) U nm 6 Hnm Hnl Hnd).
    unfold node. unfold obj_body.
    Exists ar uc nm bs ls cap code lines. Exists vals vcap varr. Exists s cp h. unfold fun_body.
    entailer!.
Qed.

Lemma fold_sepcon_perm : forall (l1 l2 : list mpred), Permutation l1 l2 ->
  fold_right sepcon emp l1 = fold_right sepcon emp l2.
Proof.
  induction 1; simpl; auto.
  - rewrite IHPermutation. auto.
  - rewrite <- !sepcon_assoc, (sepcon_comm y x). auto.
  - congruence.
Qed.

Lemma perm_out : forall {A} (a : A) l, In a l -> exists l', Permutation l (a :: l').
Proof.
  intros. apply in_split in H. destruct H as [l1 [l2 ->]]. exists (l1 ++ l2).
  apply Permutation_sym, Permutation_middle.
Qed.

Lemma lits_focus3 : forall gv i1 s1 i2 s2 i3 s3,
  In (i1, s1) lit_table -> In (i2, s2) lit_table -> In (i3, s3) lit_table ->
  i1 <> i2 -> i1 <> i3 -> i2 <> i3 ->
  lits gv |-- cstring Ers s1 (gv i1) * cstring Ers s2 (gv i2) * cstring Ers s3 (gv i3) *
    (cstring Ers s1 (gv i1) * cstring Ers s2 (gv i2) * cstring Ers s3 (gv i3) -* lits gv).
Proof.
  intros gv i1 s1 i2 s2 i3 s3 H1 H2 H3 N12 N13 N23.
  destruct (perm_out _ _ H1) as [r1 P1].
  assert (H2' : In (i2, s2) r1).
  { apply (Permutation_in _ P1) in H2. destruct H2 as [E|]; [inv E; congruence | auto]. }
  destruct (perm_out _ _ H2') as [r2 P2].
  assert (H3' : In (i3, s3) r2).
  { apply (Permutation_in _ P1) in H3. destruct H3 as [E|H3]; [inv E; congruence |].
    apply (Permutation_in _ P2) in H3. destruct H3 as [E|]; [inv E; congruence | auto]. }
  destruct (perm_out _ _ H3') as [r3 P3].
  set (g := fun e : ident * list byte => cstring Ers (snd e) (gv (fst e))).
  assert (E : lits gv = g (i1, s1) * (g (i2, s2) * (g (i3, s3) * fold_right sepcon emp (map g r3)))).
  { unfold lits. fold g.
    rewrite (fold_sepcon_perm _ _ (Permutation_map g P1)). simpl.
    rewrite (fold_sepcon_perm _ _ (Permutation_map g P2)). simpl.
    rewrite (fold_sepcon_perm _ _ (Permutation_map g P3)). simpl. reflexivity. }
  rewrite E at 1. unfold g; simpl fst; simpl snd. cancel.
  rewrite <- wand_sepcon_adjoint. rewrite E. unfold g; simpl fst; simpl snd. cancel.
Qed.

Lemma cstring_eq : forall sh s p, ~ In Byte.zero s ->
  cstring sh s p = data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) p.
Proof. intros. unfold cstring. apply pred_ext; entailer!. Qed.

Lemma ob0_method : forall gv U o, obj_body gv U 0 o |-- EX m : val, !! In (m, 2) U &&
  (field_at Ews tBound (DOT _method) m o * (field_at Ews tBound (DOT _method) m o -* obj_body gv U 0 o)).
Proof.
  intros. unfold obj_body. Intros r m. Exists m. entailer!.
  rewrite <- wand_sepcon_adjoint. Exists r m. entailer!.
Qed.

Lemma ob1_name : forall gv U o, obj_body gv U 1 o |-- EX n : val, !! In (n, 6) U &&
  (field_at Ews tClass (DOT _name) n o * (field_at Ews tClass (DOT _name) n o -* obj_body gv U 1 o)).
Proof.
  intros. unfold obj_body. Intros n tv. Exists n. entailer!.
  rewrite <- wand_sepcon_adjoint. Exists n tv. entailer!.
Qed.

Lemma ob2_fun : forall gv U o, obj_body gv U 2 o |-- EX f : val, !! In (f, 3) U &&
  (field_at Ews tClosure (DOT _function) f o * (field_at Ews tClosure (DOT _function) f o -* obj_body gv U 2 o)).
Proof.
  intros. unfold obj_body. Intros f n ups us. Exists f.
  apply andp_right; [apply prop_right; auto|]. cancel.
  rewrite <- wand_sepcon_adjoint. Exists f n ups us. entailer!.
Qed.

Lemma ob4_klass : forall gv U o, obj_body gv U 4 o |-- EX kl : val, !! In (kl, 1) U &&
  (field_at Ews tInstance (DOT _klass) kl o * (field_at Ews tInstance (DOT _klass) kl o -* obj_body gv U 4 o)).
Proof.
  intros. unfold obj_body. Intros kl tv. Exists kl. entailer!.
  rewrite <- wand_sepcon_adjoint. Exists kl tv. entailer!.
Qed.

Definition pf_lits (gv : globals) : mpred :=
  cstring Ers (bytes_of [60;115;99;114;105;112;116;62]) (gv ___stringlit_56) *
  cstring Ers (bytes_of [60;102;110;32]) (gv ___stringlit_57) *
  cstring Ers (bytes_of [62]) (gv ___stringlit_58).

Ltac lit_tac := unfold lit_table; repeat (first [left; reflexivity | right]).

Lemma lits_pf : forall gv, lits gv |--
  cstring Ers (bytes_of [60;115;99;114;105;112;116;62]) (gv ___stringlit_56) *
  cstring Ers (bytes_of [60;102;110;32]) (gv ___stringlit_57) *
  cstring Ers (bytes_of [62]) (gv ___stringlit_58) * (pf_lits gv -* lits gv).
Proof.
  intros. apply lits_focus3; try (compute; congruence). all: try lit_tac.
Qed.

Lemma lits_pf_back : forall gv,
  cstring Ers (bytes_of [60;115;99;114;105;112;116;62]) (gv ___stringlit_56) *
  cstring Ers (bytes_of [60;102;110;32]) (gv ___stringlit_57) *
  cstring Ers (bytes_of [62]) (gv ___stringlit_58) * (pf_lits gv -* lits gv) |-- lits gv.
Proof. intros. unfold pf_lits. apply modus_ponens_wand. Qed.

Ltac idx_of P l :=
  match l with
  | P :: _ => constr:(O)
  | _ :: ?l' => let n := idx_of P l' in constr:(S n)
  end.

(* replace the SEP conjunct lits gv by the right side of lem : lits gv |-- R *)
Ltac lits_open_lem gv lem :=
  match type of lem with lits gv |-- ?R =>
    match goal with |- semax _ (PROPx _ (LOCALx _ (SEPx ?l))) _ _ =>
      let n := idx_of (lits gv) l in
      let k := eval compute in (Z.of_nat n) in
      replace_SEP k R; [go_lowerx; rewrite sepcon_emp; apply lem |
        flatten_sepcon_in_SEP; try flatten_sepcon_in_SEP; try flatten_sepcon_in_SEP]
    end
  end.

Ltac close_W EW :=
  try rewrite EW; match goal with |- context [?P -* ?Q] => sep_apply (modus_ponens_wand P Q) end.

Lemma body_printObject: semax_body Vprog Gprog f_printObject printObject_spec.
Proof.
  start_function.
  destruct H as [b [n [o [-> Hin]]]].
  unfold vmw. Intros.
  sep_apply (po_open gv stk sh vp (vint 3, (b, (n, o))) src U js t SH).
  Intros sh' os.
  match goal with H : U_ok U |- _ => rename H into HU end.
  match goal with H : Forall (fun e => In (fst e, 7) U) os |- _ => rename H into Hos end.
  match goal with |- context [?P -* ?Q] => remember (P -* Q) as W eqn:EW end.
  assert (Hnd : NoDup (map fst U)) by (destruct HU; auto).
  assert (Hk : 0 <= k <= 7)
    by (destruct HU as [_ Hfa]; rewrite Forall_forall in Hfa; apply (Hfa _ Hin)).
  unfold stdio. Intros.
  assert (Hk8 : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  destruct Hk8 as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].
  - (* bound method *)
    assert (Hnl : ~ In o (map fst os)) by notin_tac.
    rewrite (objlist_l_lend gv U (map fst os) U o 0 Hin Hnl Hnd). unfold node.
    sep_apply (ob0_method gv U o). Intros m.
    match goal with H : In (m, 2) U |- _ => rename H into Hm end.
    assert (Hml : ~ In m (o :: map fst os)) by notin_tac.
    rewrite (objlist_l_lend gv U (o :: map fst os) U m 2 Hm Hml Hnd). unfold node.
    sep_apply (ob2_fun gv U m). Intros f.
    match goal with H : In (f, 3) U |- _ => rename H into Hf end.
    assert (Hfl : ~ In f (m :: o :: map fst os)) by notin_tac.
    sep_apply (fn_focus gv U (m :: o :: map fst os) f HU Hf Hfl ltac:(intros; notin_tac)).
    Intros nx nm ho ln cs hs s.
    forward. forward.
    forward_if; try discriminate.
    + forward. forward. forward.
      lits_open_lem gv (lits_pf gv).
      unfold nm_pred.
      forward_call (gv, f, Ews, nm, Ews, ho, ln, cs, hs, s).
      fold (nm_pred nm ho ln cs hs s).
      sep_apply (lits_pf_back gv).
      sep_apply (modus_ponens_wand
        (data_at Ews tObj (vint 3, nx) f * field_at Ews tFunction (DOT _name) nm f *
         nm_pred nm ho ln cs hs s) (objlist_l gv U (m :: o :: map fst os) U)).
      sep_apply (modus_ponens_wand (field_at Ews tClosure (DOT _function) f m) (obj_body gv U 2 m)).
      sep_apply (node_fold gv U m 2 (next_of m U)).
      sep_apply (eq_der _ _ (objlist_l_lend gv U (o :: map fst os) U m 2 Hm Hml Hnd)).
      sep_apply (modus_ponens_wand (field_at Ews tBound (DOT _method) m o) (obj_body gv U 0 o)).
      sep_apply (node_fold gv U o 0 (next_of o U)).
      sep_apply (eq_der _ _ (objlist_l_lend gv U (map fst os) U o 0 Hin Hnl Hnd)).
      close_W EW.
      forward.
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* class *)
    assert (Hnl : ~ In o (map fst os)) by notin_tac.
    rewrite (objlist_l_lend gv U (map fst os) U o 1 Hin Hnl Hnd). unfold node.
    sep_apply (ob1_name gv U o). Intros nm.
    match goal with H : In (nm, 6) U |- _ => rename H into Hnm end.
    assert (Hnml : ~ In nm (o :: map fst os)) by notin_tac.
    sep_apply (objlist_str_focus gv U (o :: map fst os) nm Hnm Hnml Hnd).
    Intros s cp h. unfold str_parts at 1. Intros.
    forward. forward.
    forward_if; try discriminate.
    + forward. forward.
      forward. forward.
      rewrite <- (cstring_eq Ews s cp) by auto.
      forward_call (Ews, cp, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      rewrite (cstring_eq Ews s cp) by auto.
      sep_apply (str_back nm s cp h (objlist_l gv U (o :: map fst os) U)).
      sep_apply (modus_ponens_wand (field_at Ews tClass (DOT _name) nm o) (obj_body gv U 1 o)).
      sep_apply (node_fold gv U o 1 (next_of o U)).
      sep_apply (eq_der _ _ (objlist_l_lend gv U (map fst os) U o 1 Hin Hnl Hnd)).
      close_W EW.
      forward.
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* closure *)
    assert (Hnl : ~ In o (map fst os)) by notin_tac.
    rewrite (objlist_l_lend gv U (map fst os) U o 2 Hin Hnl Hnd). unfold node.
    sep_apply (ob2_fun gv U o). Intros f.
    match goal with H : In (f, 3) U |- _ => rename H into Hf end.
    assert (Hfl : ~ In f (o :: map fst os)) by notin_tac.
    sep_apply (fn_focus gv U (o :: map fst os) f HU Hf Hfl ltac:(intros; notin_tac)).
    Intros nx nm ho ln cs hs s.
    forward. forward.
    forward_if; try discriminate.
    + forward. forward.
      lits_open_lem gv (lits_pf gv).
      unfold nm_pred.
      forward_call (gv, f, Ews, nm, Ews, ho, ln, cs, hs, s).
      fold (nm_pred nm ho ln cs hs s).
      sep_apply (lits_pf_back gv).
      sep_apply (modus_ponens_wand
        (data_at Ews tObj (vint 3, nx) f * field_at Ews tFunction (DOT _name) nm f *
         nm_pred nm ho ln cs hs s) (objlist_l gv U (o :: map fst os) U)).
      sep_apply (modus_ponens_wand (field_at Ews tClosure (DOT _function) f o) (obj_body gv U 2 o)).
      sep_apply (node_fold gv U o 2 (next_of o U)).
      sep_apply (eq_der _ _ (objlist_l_lend gv U (map fst os) U o 2 Hin Hnl Hnd)).
      close_W EW.
      forward.
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* function *)
    assert (Hnl : ~ In o (map fst os)) by notin_tac.
    sep_apply (fn_focus gv U (map fst os) o HU Hin Hnl ltac:(intros; notin_tac)).
    Intros nx nm ho ln cs hs s.
    forward. forward.
    forward_if; try discriminate.
    + forward.
      lits_open_lem gv (lits_pf gv).
      unfold nm_pred.
      forward_call (gv, o, Ews, nm, Ews, ho, ln, cs, hs, s).
      fold (nm_pred nm ho ln cs hs s).
      sep_apply (lits_pf_back gv).
      sep_apply (modus_ponens_wand
        (data_at Ews tObj (vint 3, nx) o * field_at Ews tFunction (DOT _name) nm o *
         nm_pred nm ho ln cs hs s) (objlist_l gv U (map fst os) U)).
      close_W EW.
      forward.
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* instance *)
    assert (Hnl : ~ In o (map fst os)) by notin_tac.
    rewrite (objlist_l_lend gv U (map fst os) U o 4 Hin Hnl Hnd). unfold node.
    sep_apply (ob4_klass gv U o). Intros kl.
    match goal with H : In (kl, 1) U |- _ => rename H into Hkl end.
    assert (Hkll : ~ In kl (o :: map fst os)) by notin_tac.
    rewrite (objlist_l_lend gv U (o :: map fst os) U kl 1 Hkl Hkll Hnd). unfold node.
    sep_apply (ob1_name gv U kl). Intros nm.
    match goal with H : In (nm, 6) U |- _ => rename H into Hnm end.
    assert (Hnml : ~ In nm (kl :: o :: map fst os)) by notin_tac.
    sep_apply (objlist_str_focus gv U (kl :: o :: map fst os) nm Hnm Hnml Hnd).
    Intros s cp h. unfold str_parts at 1. Intros.
    forward. forward.
    forward_if; try discriminate.
    + forward. forward. forward.
      forward. forward.
      rewrite <- (cstring_eq Ews s cp) by auto.
      forward_call (Ews, cp, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      rewrite (cstring_eq Ews s cp) by auto.
      sep_apply (str_back nm s cp h (objlist_l gv U (kl :: o :: map fst os) U)).
      forward.
      get_lit ___stringlit_61.
      lits_open_lem gv (lits_focus gv ___stringlit_61 s0 Hs).
      forward_call (Ers, gv ___stringlit_61, s0, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r0.
      sep_apply (modus_ponens_wand (cstring Ers s0 (gv ___stringlit_61)) (lits gv)).
      sep_apply (modus_ponens_wand (field_at Ews tClass (DOT _name) nm kl) (obj_body gv U 1 kl)).
      sep_apply (node_fold gv U kl 1 (next_of kl U)).
      sep_apply (eq_der _ _ (objlist_l_lend gv U (o :: map fst os) U kl 1 Hkl Hkll Hnd)).
      sep_apply (modus_ponens_wand (field_at Ews tInstance (DOT _klass) kl o) (obj_body gv U 4 o)).
      sep_apply (node_fold gv U o 4 (next_of o U)).
      sep_apply (eq_der _ _ (objlist_l_lend gv U (map fst os) U o 4 Hin Hnl Hnd)).
      close_W EW.
      forward.
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* native *)
    assert (Hnl : ~ In o (map fst os)) by notin_tac.
    rewrite (objlist_l_lend gv U (map fst os) U o 5 Hin Hnl Hnd). unfold node. Intros.
    forward.
    forward.
    forward_if; try discriminate.
    + forward.
      get_lit ___stringlit_60.
      lits_open_lem gv (lits_focus gv ___stringlit_60 s Hs).
      forward_call (Ers, gv ___stringlit_60, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      sep_apply (modus_ponens_wand (cstring Ers s (gv ___stringlit_60)) (lits gv)).
      sep_apply (node_fold gv U o 5 (next_of o U)).
      sep_apply (eq_der _ _ (objlist_l_lend gv U (map fst os) U o 5 Hin Hnl Hnd)).
      close_W EW.
      forward.
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* string *)
    assert (Hnl : ~ In o (map fst os)) by notin_tac.
    rewrite (objlist_l_lend gv U (map fst os) U o 6 Hin Hnl Hnd). unfold node.
    unfold obj_body at 1. Intros s cp h.
    forward. forward.
    forward_if; try discriminate.
    + forward. forward. forward.
      rewrite <- (cstring_eq Ews s cp) by auto.
      forward_call (Ews, cp, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      rewrite (cstring_eq Ews s cp) by auto.
      sep_apply (str_body gv U o s cp h); auto.
      sep_apply (node_fold gv U o 6 (next_of o U)).
      sep_apply (eq_der _ _ (objlist_l_lend gv U (map fst os) U o 6 Hin Hnl Hnd)).
      close_W EW.
      forward.
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* upvalue *)
    destruct (in_dec Val.eq o (map fst os)) as [Ho | Hnl].
    + sep_apply (open_chain_hdr gv U os (head_ptr os) o Ho). Intros nx.
      forward. forward.
      forward_if; try discriminate.
      * forward.
        get_lit ___stringlit_59.
        lits_open_lem gv (lits_focus gv ___stringlit_59 s Hs).
        forward_call (Ers, gv ___stringlit_59, s, gv ___stdout_FILE, false, gv).
        { entailer!. unfold std_stream. auto. }
        try Intros r.
        sep_apply (modus_ponens_wand (cstring Ers s (gv ___stringlit_59)) (lits gv)).
        sep_apply (modus_ponens_wand (data_at Ews tObj (vint 7, nx) o) (open_chain gv U os (head_ptr os))).
        close_W EW.
        forward.
        unfold vmw, stdio. entailer!.
      * no_default_pv.
    + rewrite (objlist_l_lend gv U (map fst os) U o 7 Hin Hnl Hnd). unfold node. Intros.
      forward. forward.
      forward_if; try discriminate.
      * forward.
        get_lit ___stringlit_59.
        lits_open_lem gv (lits_focus gv ___stringlit_59 s Hs).
        forward_call (Ers, gv ___stringlit_59, s, gv ___stdout_FILE, false, gv).
        { entailer!. unfold std_stream. auto. }
        try Intros r.
        sep_apply (modus_ponens_wand (cstring Ers s (gv ___stringlit_59)) (lits gv)).
        sep_apply (node_fold gv U o 7 (next_of o U)).
        sep_apply (eq_der _ _ (objlist_l_lend gv U (map fst os) U o 7 Hin Hnl Hnd)).
        close_W EW.
        forward.
        unfold vmw, stdio. entailer!.
      * no_default_pv.
Qed.
