Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

Lemma table_heap_of_unfold : forall t,
  table_heap_of t |-- EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    !! (t = table_val cnt cap e) && table_heap cap es e.
Proof.
  intros [c [k e]]. destruct c, k; simpl; try apply FF_left.
  Intros es. Exists (Int.signed i) (Int.signed i0) es e.
  unfold table_val. rewrite !Int.repr_signed. entailer!.
Qed.

Lemma freeVM_post : forall gv (V : reptype tVM) (Delta : tycontext),
  ENTAIL Delta, PROP () LOCAL (gvars gv) SEP (data_at Ews tVM V (gv _vm); mem_mgr gv)
  |-- (PROP () RETURN () SEP (mem_mgr gv; EX v : reptype tVM, data_at Ews tVM v (gv _vm)) *
       stackframe_of f_freeVM)%logic.
Proof.
  intros. forget (gv _vm) as p.
  go_lowerx.
  Exists V. unfold stackframe_of. cbn [f_freeVM fn_vars map fold_right].
  cancel.
Qed.

Lemma body_freeVM : semax_body Vprog Gprog f_freeVM freeVM_spec.
Proof.
  start_function.
  rewrite vm_rep_unfold. Intros v objs.
  destruct v as [fr [fc [stk [st [gl [strs [is [ou ob]]]]]]]].
  change (vm_globals (fr, (fc, (stk, (st, (gl, (strs, (is, (ou, ob))))))))) with gl.
  change (vm_strings (fr, (fc, (stk, (st, (gl, (strs, (is, (ou, ob))))))))) with strs.
  change (vm_objects (fr, (fc, (stk, (st, (gl, (strs, (is, (ou, ob))))))))) with ob.
  sep_apply (table_heap_of_unfold gl). Intros c1 k1 es1 e1. subst gl.
  sep_apply (table_heap_of_unfold strs). Intros c2 k2 es2 e2. subst strs.
  unfold_data_at (data_at _ tVM _ _).
  rewrite (field_at_data_at Ews tVM (DOT _globals)).
  rewrite (field_at_data_at Ews tVM (DOT _strings)).
  simpl nested_field_type.
  forward_call (field_address tVM (DOT _globals) (gv _vm), c1, k1, es1, e1, gv).
  forward_call (field_address tVM (DOT _strings) (gv _vm), c2, k2, es2, e2, gv).
  match goal with |- context [data_at Ews tTable ?x (field_address tVM (DOT _globals) ?p)] =>
    replace (data_at Ews tTable x (field_address tVM (DOT _globals) p))
      with (field_at Ews tVM (DOT _globals) x p) by (rewrite field_at_data_at; reflexivity) end.
  match goal with |- context [data_at Ews tTable ?x (field_address tVM (DOT _strings) ?p)] =>
    replace (data_at Ews tTable x (field_address tVM (DOT _strings) p))
      with (field_at Ews tVM (DOT _strings) x p) by (rewrite field_at_data_at; reflexivity) end.
  forward.
  match goal with |- context [field_at Ews tVM (DOT _initString) ?iv (gv _vm)] =>
    set (IV := iv) end.
  forward_call (gv, ob, objs).
  gather_SEP 1 2 3 4 5 6 7 8 9.
  gather_SEP 0 2.
  replace_SEP 0 (data_at Ews tVM (fr, (fc, (stk, (st, (table_val 0 0 nullval,
       (table_val 0 0 nullval, (IV, (ou, ob)))))))) (gv _vm)).
  { go_lowerx. unfold_data_at (data_at _ tVM _ _). cancel. }
  apply freeVM_post.
Qed.
