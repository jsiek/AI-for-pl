(* body_run is split by opcode: the state at the dispatch of the switch
   (run_pre), the loop invariant and the switch's postcondition (run_RA),
   and each case's statement (case_stmt k).  Each case is a lemma of its
   own (run_c*.v), used by body_run (run_main.v). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

(* the addresses of run's local variables *)
Record LV : Type := mkLV {
  l_value : val; l_instruction : val; l_constant : val; l_slot : val; l_slot__1 : val;
  l_name : val; l_name__1 : val; l_name__2 : val; l_upvalue : val; l_upvalue__1 : val;
  l_name__3 : val; l_name__4 : val; l_name__5 : val; l_offset : val; l_offset__1 : val;
  l_offset__2 : val; l_argCount : val; l_method__1 : val; l_argCount__1 : val;
  l_method__2 : val; l_argCount__2 : val; l_constant__1 : val; l_isLocal : val;
  l_index : val; l_name__6 : val; l_name__7 : val }.

Definition run_Q (gv : globals) (L : LV) (js1 : list Z) : list localdef :=
  temp _frame (fptr gv js1) :: lvar _name__7 (tptr tString) (l_name__7 L) ::
  lvar _name__6 (tptr tString) (l_name__6 L) :: lvar _index tuchar (l_index L) ::
  lvar _isLocal tuchar (l_isLocal L) ::
  lvar _constant__1 (tptr tValue) (l_constant__1 L) ::
  lvar _argCount__2 tuchar (l_argCount__2 L) ::
  lvar _method__2 (tptr tString) (l_method__2 L) ::
  lvar _argCount__1 tuchar (l_argCount__1 L) ::
  lvar _method__1 (tptr tString) (l_method__1 L) ::
  lvar _argCount tuchar (l_argCount L) :: lvar _offset__2 tushort (l_offset__2 L) ::
  lvar _offset__1 tushort (l_offset__1 L) :: lvar _offset tushort (l_offset L) ::
  lvar _name__5 (tptr tString) (l_name__5 L) ::
  lvar _name__4 (tptr tString) (l_name__4 L) ::
  lvar _name__3 (tptr tString) (l_name__3 L) ::
  lvar _upvalue__1 (tptr tUpvalue) (l_upvalue__1 L) ::
  lvar _upvalue (tptr tUpvalue) (l_upvalue L) ::
  lvar _name__2 (tptr tString) (l_name__2 L) ::
  lvar _name__1 (tptr tString) (l_name__1 L) ::
  lvar _name (tptr tString) (l_name L) :: lvar _slot__1 tuchar (l_slot__1 L) ::
  lvar _slot tuchar (l_slot L) :: lvar _constant (tptr tValue) (l_constant L) ::
  lvar _instruction tuchar (l_instruction L) :: lvar _value tValue (l_value L) ::
  gvars gv :: nil.

Definition run_R (L : LV) : list mpred :=
  data_at_ Tsh (tptr tString) (l_name__7 L) ::
  data_at_ Tsh (tptr tString) (l_name__6 L) :: data_at_ Tsh tuchar (l_index L) ::
  data_at_ Tsh tuchar (l_isLocal L) :: data_at_ Tsh (tptr tValue) (l_constant__1 L) ::
  data_at_ Tsh tuchar (l_argCount__2 L) ::
  data_at_ Tsh (tptr tString) (l_method__2 L) ::
  data_at_ Tsh tuchar (l_argCount__1 L) ::
  data_at_ Tsh (tptr tString) (l_method__1 L) :: data_at_ Tsh tuchar (l_argCount L) ::
  data_at_ Tsh tushort (l_offset__2 L) :: data_at_ Tsh tushort (l_offset__1 L) ::
  data_at_ Tsh tushort (l_offset L) :: data_at_ Tsh (tptr tString) (l_name__5 L) ::
  data_at_ Tsh (tptr tString) (l_name__4 L) ::
  data_at_ Tsh (tptr tString) (l_name__3 L) ::
  data_at_ Tsh (tptr tUpvalue) (l_upvalue__1 L) ::
  data_at_ Tsh (tptr tUpvalue) (l_upvalue L) ::
  data_at_ Tsh (tptr tString) (l_name__2 L) ::
  data_at_ Tsh (tptr tString) (l_name__1 L) ::
  data_at_ Tsh (tptr tString) (l_name L) :: data_at_ Tsh tuchar (l_slot__1 L) ::
  data_at_ Tsh tuchar (l_slot L) :: data_at_ Tsh (tptr tValue) (l_constant L) :: nil.

Definition run_inv (gv : globals) (U : universe) (L : LV) : environ -> mpred :=
  EX U1 : universe, EX js1 : list Z, EX t1 : Z, EX stk1 : list (reptype tValue),
    PROPx [grows U U1; js1 <> []] (LOCALx (run_Q gv L js1)
      (SEPx (vmw gv U1 [] js1 t1 stk1 :: run_R L ++
             data_at_ Tsh tuchar (l_instruction L) :: data_at_ Ews tValue (l_value L) ::
             data_at_ (Share.comp Ews) tValue (l_value L) :: nil))).

Definition run_RA (gv : globals) (U : universe) (L : LV) : ret_assert :=
  loop_nocontinue_ret_assert (run_inv gv U L)
   (frame_ret_assert
      (function_body_ret_assert tint
         (EX (r : Z) (U' : universe) (t' : Z) (stk' : list (reptype tValue)),
          PROP (grows U U')  RETURN (vint r) SEP (vmw gv U' [] [] t' stk'))%argsassert)
      (stackframe_of f_run)).

Definition run_pre (gv : globals) (L : LV) (U1 : universe) (js1 : list Z) (t1 : Z)
    (stk1 : list (reptype tValue)) (ins : Z) : environ -> mpred :=
  PROPx nil (LOCALx (temp _t'117 (vint ins) :: temp _t'1 (Val.of_bool true) :: run_Q gv L js1)
    (SEPx (vmw gv U1 [] js1 t1 stk1 :: data_at Tsh tuchar (vint ins) (l_instruction L) ::
           run_R L ++ data_at_ Ews tValue (l_value L) ::
           data_at_ (Share.comp Ews) tValue (l_value L) :: nil))).

Definition run_ls : labeled_statements :=
  ltac:(let b := eval cbv delta [f_run] beta iota in (fn_body f_run) in
        match b with context [Sswitch _ ?ls] => exact ls end).

Fixpoint sel (k : Z) (ls : labeled_statements) : option labeled_statements :=
  match ls with
  | LSnil => None
  | LScons None _ r => sel k r
  | LScons (Some k') _ r => if Z.eqb k k' then Some ls else sel k r
  end.

Definition case_stmt (k : Z) : statement :=
  match sel k run_ls with
  | Some (LScons _ c r) => Ssequence c (seq_of_labeled_statement r)
  | _ => Sskip
  end.

Definition run_case (k : Z) : Prop :=
  forall (Espec : OracleKind) (gv : globals) (U : universe) (L : LV)
         (U1 : universe) (js1 : list Z) (t1 : Z) (stk1 : list (reptype tValue)),
  grows U U1 -> js1 <> [] ->
  @semax CompSpecs Espec (func_tycontext f_run Vprog Gprog nil)
    (run_pre gv L U1 js1 t1 stk1 k) (case_stmt k) (switch_ret_assert (run_RA gv U L)).

(* push(&value) of a value just set (push with ni = false), then break *)
Ltac push_simple2 gv U1 js1 t1 stk1 ty b v_value v_instruction :=
  let vv := constr:((vint ty, (Val.of_bool b, (Vfloat (Float.of_int (Int.repr 0)), nullval))) : reptype tValue) in
  sep_apply (push_res_cell gv U1 Ews v_value vv);
  ni_pre;
  forward_call (gv, U1, @nil val, js1, t1, stk1, v_value, Ews, vv, @None Z, @None (val * Z), @nil val, false);
  [ repeat match goal with |- _ /\ _ => split end;
    try apply push_src_cell; try apply push_frame_same; try (right; reflexivity);
    try (let Hni := fresh in intro Hni; discriminate Hni);
    auto with share; apply vin_simple; lia | ];
  Intros; ni_post;
  sep_apply (push_res_cell' gv U1 Ews v_value vv);
  forward;
  Exists U1 js1 (t1 + 1) (upd_Znth t1 stk1 vv);
  sep_apply (data_at_data_at_ Ews tValue vv v_value);
  match goal with |- context [data_at Tsh tuchar ?x v_instruction] => sep_apply (data_at_data_at_ Tsh tuchar x v_instruction) end;
  entailer!;
  apply Forall_upd_Znth; auto; apply vin_simple; lia.

(* the start of a case lemma: names for the locals, the statement and the
   abbreviations forward expects *)
Ltac case_start :=
  intros Espec gv U L U1 js1 t1 stk1 Hg Hne;
  destruct L as [v_value v_instruction v_constant v_slot v_slot__1 v_name v_name__1
    v_name__2 v_upvalue v_upvalue__1 v_name__3 v_name__4 v_name__5 v_offset v_offset__1
    v_offset__2 v_argCount v_method__1 v_argCount__1 v_method__2 v_argCount__2
    v_constant__1 v_isLocal v_index v_name__6 v_name__7];
  unfold run_pre, run_RA, run_inv, run_Q, run_R;
  cbn [l_value l_instruction l_constant l_slot l_slot__1 l_name l_name__1 l_name__2
       l_upvalue l_upvalue__1 l_name__3 l_name__4 l_name__5 l_offset l_offset__1
       l_offset__2 l_argCount l_method__1 l_argCount__1 l_method__2 l_argCount__2
       l_constant__1 l_isLocal l_index l_name__6 l_name__7 app];
  cbv [case_stmt sel run_ls Z.eqb Pos.eqb];
  match goal with |- semax _ _ _ (switch_ret_assert ?R) =>
    let P := fresh "POSTCONDITION" in pose (P := @abbreviate ret_assert R);
    change (switch_ret_assert R) with (switch_ret_assert P) end;
  simplify_func_tycontext;
  match goal with |- semax _ _ (Ssequence ?c ?r) _ =>
    let MC := fresh "MORE_COMMANDS" in pose (MC := @abbreviate statement r);
    change (Ssequence c r) with (Ssequence c MC) end;
  let Hvm := fresh "Hvm" in
  assert_PROP (Forall (fun j => 0 <= j <= t1) js1 /\ U_ok U1 /\ Zlength stk1 = 16384 /\
               0 <= t1 <= 16384 /\ Forall (value_in U1) stk1) as Hvm;
  [ sep_apply (vmw_vals gv U1 [] js1 t1 stk1); entailer! | ];
  destruct Hvm as (Hjt & HU1 & Hstk & Ht1 & Hvals).
