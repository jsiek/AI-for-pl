(* readString and readUpvalue (vm.c), against their local specs. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

Lemma body_readString : semax_body Vprog Gprog f_readString readString_spec.
Proof.
  start_function.
  forward_call (f, v_constant, cl, fn, code, pos, cap, bs, sh, Tsh, nv, varr).
  destruct (andb (pos <? Zlength bs) (Znth pos bs <? nv)) eqn:Hok; simpl.
  - Intros.
    forward_if (PROP () LOCAL (temp _t'2 (Val.of_bool (negb (zeq t 3 && zeq k 6)));
                  lvar _constant (tptr tValue) v_constant; temp _frame f; temp _name b)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip)
          (offset_val (if pos <? Zlength bs then pos + 1 else pos) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint nv) fn;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn;
        data_at Tsh (tptr tValue) (offset_val (sizeof tValue * Znth pos bs) varr) v_constant;
        data_at shv tValue (vint t, (bv, (fv, ov)))
                (offset_val (sizeof tValue * Znth pos bs) varr);
        if zeq t 3 then data_at sho tObj (vint k, nx) ov else emp;
        data_at_ shb (tptr tString) b)).
    + match goal with H : _ |- _ => simpl in H; discriminate H end.
    + forward.
      forward_call (shv, sho, offset_val (sizeof tValue * Znth pos bs) varr, t, bv, fv, ov, k, nx, 6).
      forward.
      entailer!.
      destruct (zeq t 3), (zeq k 6); reflexivity.
    + forward_if.
      * match goal with H : typed_true _ _ |- _ => rename H into Hf end.
        assert (Hr : (zeq t 3 && zeq k 6)%bool = false)
          by (destruct (zeq t 3), (zeq k 6); simpl in Hf; try discriminate; reflexivity).
        forward.
        rewrite Hr. entailer!.
      * match goal with H : typed_false _ _ |- _ => rename H into Hf end.
        assert (Hr : (zeq t 3 && zeq k 6)%bool = true)
          by (destruct (zeq t 3), (zeq k 6); simpl in Hf; try discriminate; reflexivity).
        assert (t = 3) by (destruct (zeq t 3); [auto | discriminate]).
        subst t.
        forward. forward. forward. forward.
        destruct (zeq k 6); [| rewrite andb_false_r in Hr; discriminate].
        rewrite if_true by auto.
        entailer!.
  - forward_if (PROP () LOCAL (temp _t'2 (vint 1);
                  lvar _constant (tptr tValue) v_constant; temp _frame f; temp _name b)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip)
          (offset_val (if pos <? Zlength bs then pos + 1 else pos) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint nv) fn;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn;
        data_at_ Tsh (tptr tValue) v_constant;
        data_at_ shb (tptr tString) b)).
    + forward. entailer!.
    + congruence.
    + forward_if.
      * forward. entailer!.
      * match goal with H : _ = Int.zero |- _ =>
          apply (f_equal Int.unsigned) in H; vm_compute in H; discriminate H end.
Qed.

Local Ltac bad :=
  first [ congruence
        | exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end
        | match goal with H : _ = Int.zero |- _ =>
            apply (f_equal Int.unsigned) in H; vm_compute in H; discriminate H end ].

Local Ltac fw := forward; try solve [entailer! | entailer!; simpl; rep_lia].

Lemma body_readUpvalue : semax_body Vprog Gprog f_readUpvalue readUpvalue_spec.
Proof.
  start_function.
  forward_call (f, v_slot, cl, fn, code, pos, cap, bs, sh, Tsh).
  destruct (pos <? Zlength bs) eqn:Hp; simpl.
  - assert (Hi8 : 0 <= Znth pos bs <= Byte.max_unsigned).
    { apply Z.ltb_lt in Hp.
      match goal with HF : Forall _ bs |- _ => rewrite Forall_forall in HF; apply HF end.
      apply Znth_In; lia. }
    destruct (Znth pos bs <? n) eqn:Hi; simpl.
    + apply Z.ltb_lt in Hi.
      destruct (zeq n 0); [lia|].
      assert (Hu : is_pointer_or_null (Znth (Znth pos bs) us)).
      { match goal with HF : Forall is_pointer_or_null us |- _ =>
          rewrite Forall_forall in HF; apply HF end.
        apply Znth_In; lia. }
      forward_if (PROP () LOCAL (temp _t'2 (vint 0);
                  lvar _slot tuchar v_slot; temp _frame f; temp _upvalue b)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val (pos + 1) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
        field_at Ews tClosure (DOT _upvalues) ups cl;
        data_at shu (tarray (tptr tUpvalue) n) us ups;
        if Val.eq (Znth (Znth pos bs) us) nullval then emp
        else data_at sho tObj hv (Znth (Znth pos bs) us);
        data_at Tsh tuchar (vint (Znth pos bs)) v_slot;
        data_at_ shb (tptr tUpvalue) b)).
      * bad.
      * fw. fw. fw. fw. all: try (entailer!; unfold Int.lt; rewrite !Int.signed_repr by rep_lia;
          destruct (zlt _ _); first [reflexivity | lia]).
      * destruct (Val.eq (Znth (Znth pos bs) us) nullval) as [Hn|Hn].
        -- forward_if (PROP () LOCAL (temp _t'3 (vint 1);
                  lvar _slot tuchar v_slot; temp _frame f; temp _upvalue b)
              SEP (field_at Ews tFrame (DOT _closure) cl f;
                field_at Ews tFrame (DOT _ip) (offset_val (pos + 1) code) f;
                field_at Ews tClosure (DOT _function) fn cl;
                field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
                field_at Ews tFunction (DOT _chunk DOT _code) code fn;
                data_at sh (tarray tuchar cap) (code_cells bs cap) code;
                field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
                field_at Ews tClosure (DOT _upvalues) ups cl;
                data_at shu (tarray (tptr tUpvalue) n) us ups;
                data_at Tsh tuchar (vint (Znth pos bs)) v_slot;
                data_at_ shb (tptr tUpvalue) b)).
           ++ bad.
           ++ fw. fw. fw. fw.
              assert (Hn2 : forall d, @Znth val d (Znth pos bs) us = nullval).
              { intros d. rewrite <- Hn. clear Hn Hu.
                set (j := Znth pos bs) in *. clearbody j. unfold Znth.
                destruct (Z_lt_dec j 0); [lia|].
                apply nth_indep. rewrite <- ZtoNat_Zlength. lia. }
              rewrite !Hn2. forward. entailer!.
           ++ forward_if; [forward; entailer! | bad].
        -- forward_if (PROP () LOCAL (temp _t'3 (vint 0);
                  lvar _slot tuchar v_slot; temp _frame f; temp _upvalue b)
              SEP (field_at Ews tFrame (DOT _closure) cl f;
                field_at Ews tFrame (DOT _ip) (offset_val (pos + 1) code) f;
                field_at Ews tClosure (DOT _function) fn cl;
                field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
                field_at Ews tFunction (DOT _chunk DOT _code) code fn;
                data_at sh (tarray tuchar cap) (code_cells bs cap) code;
                field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
                field_at Ews tClosure (DOT _upvalues) ups cl;
                data_at shu (tarray (tptr tUpvalue) n) us ups;
                data_at sho tObj hv (Znth (Znth pos bs) us);
                data_at Tsh tuchar (vint (Znth pos bs)) v_slot;
                data_at_ shb (tptr tUpvalue) b)).
           ++ bad.
           ++ fw. fw. fw. fw. fw. all: try (entailer!;
              destruct (Znth (Znth pos bs) us); try contradiction; simpl in Hu; try reflexivity;
              subst; contradiction).
           ++ forward_if; [bad|].
              fw. fw. fw. fw. fw. fw. all: try entailer!.
    + apply Z.ltb_ge in Hi.
      forward_if (PROP () LOCAL (temp _t'2 (vint 1);
                  lvar _slot tuchar v_slot; temp _frame f; temp _upvalue b)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val (pos + 1) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
        field_at Ews tClosure (DOT _upvalues) ups cl;
        if zeq n 0 then emp else data_at shu (tarray (tptr tUpvalue) n) us ups;
        data_at Tsh tuchar (vint (Znth pos bs)) v_slot;
        data_at_ shb (tptr tUpvalue) b)).
      * bad.
      * fw. fw. fw. fw. all: try (entailer!; unfold Int.lt; rewrite !Int.signed_repr by rep_lia;
          destruct (zlt _ _); first [reflexivity | lia]).
        all: try (destruct (zlt (Znth pos bs) n); [lia|]; entailer!).
      * forward_if (PROP () LOCAL (temp _t'3 (vint 1);
                  lvar _slot tuchar v_slot; temp _frame f; temp _upvalue b)
          SEP (field_at Ews tFrame (DOT _closure) cl f;
            field_at Ews tFrame (DOT _ip) (offset_val (pos + 1) code) f;
            field_at Ews tClosure (DOT _function) fn cl;
            field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
            field_at Ews tFunction (DOT _chunk DOT _code) code fn;
            data_at sh (tarray tuchar cap) (code_cells bs cap) code;
            field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
            field_at Ews tClosure (DOT _upvalues) ups cl;
            if zeq n 0 then emp else data_at shu (tarray (tptr tUpvalue) n) us ups;
            data_at Tsh tuchar (vint (Znth pos bs)) v_slot;
            data_at_ shb (tptr tUpvalue) b)).
        -- forward. entailer!.
        -- bad.
        -- forward_if; [forward; entailer! | bad].
  - forward_if (PROP () LOCAL (temp _t'2 (vint 1);
                  lvar _slot tuchar v_slot; temp _frame f; temp _upvalue b)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
        field_at Ews tClosure (DOT _upvalues) ups cl;
        if zeq n 0 then emp else data_at shu (tarray (tptr tUpvalue) n) us ups;
        data_at_ Tsh tuchar v_slot;
        data_at_ shb (tptr tUpvalue) b)).
    + forward. entailer!.
    + bad.
    + forward_if (PROP () LOCAL (temp _t'3 (vint 1);
                  lvar _slot tuchar v_slot; temp _frame f; temp _upvalue b)
      SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
        field_at Ews tClosure (DOT _upvalues) ups cl;
        if zeq n 0 then emp else data_at shu (tarray (tptr tUpvalue) n) us ups;
        data_at_ Tsh tuchar v_slot;
        data_at_ shb (tptr tUpvalue) b)).
      * forward. entailer!.
      * bad.
      * forward_if; [forward; entailer! | bad].
Qed.

Lemma body_call : semax_body Vprog Gprog f_call call_spec.
Proof.
  start_function.
  assert_PROP (isptr fn) by entailer!.
  forward. forward.
  forward_if.
  { contradiction. }
  forward.
  forward_if.
  { lia. }
  forward. forward. forward.
  assert_PROP (field_compatible tVM [] (gv _vm)) by entailer!.
  assert_PROP (force_val (sem_binary_operation' Oadd (tarray tFrame 64) tint
      (eval_field tVM _frames (gv _vm)) (vint fc))
     = field_address tVM [ArraySubsc fc; StructField _frames] (gv _vm)) as Hfa.
  { entailer!. unfold field_address. rewrite if_true.
    2: { apply field_compatible_cons; simpl; split; [lia|].
         apply field_compatible_cons; simpl; split; auto. left; reflexivity. }
    match goal with H : field_compatible _ _ (gv _vm) |- _ => destruct H as [Hp _] end.
    destruct (gv _vm); try contradiction. simpl.
    unfold sem_add_ptr_int; simpl. f_equal. }
  forward.
  forward. forward. forward. forward.
  forward.
  { entailer!. all: destruct st; try contradiction; unfold sem_sub_pi; simpl; auto. }
  forward.
  try rewrite add_repr.
  replace (force_val (@sem_sub_pi CompSpecs tValue Signed
              (force_val (@sem_sub_pi CompSpecs tValue Signed st (vint ar))) (vint 1)))
    with (offset_val (- (sizeof tValue * (ar + 1))) st).
  2: { destruct st; try contradiction. unfold sem_sub_pi; simpl. f_equal.
       rewrite !ptrofs_of_ints_unfold.
       rewrite !Int.signed_repr by rep_lia.
       rewrite <- (Ptrofs.repr_unsigned i).
       rewrite !ptrofs_mul_repr, !ptrofs_sub_repr, ptrofs_add_repr.
       f_equal. simpl. lia. }
  entailer!.
  apply derives_refl'. f_equal.
  match goal with H : Zlength frs = 64 |- _ =>
    assert (Hl : @Zlength (val * (val * val)) frs = 64) by exact H end.
  rewrite !upd_Znth_twice by (rewrite ?upd_Znth_Zlength by rep_lia; rep_lia).
  rewrite !upd_Znth_same by (rewrite ?upd_Znth_Zlength by rep_lia; rep_lia).
  reflexivity.
Qed.
