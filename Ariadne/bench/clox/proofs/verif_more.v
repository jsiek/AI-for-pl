Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma body_clockNative : semax_body Vprog Gprog f_clockNative clockNative_spec.
Proof.
  start_function.
  forward_call tt. Intros f.
  forward_call (res, 2, false, f, nullval).
  Exists f. entailer!.
Qed.

Local Ltac expand_main_pre ::= expand_main_pre_keep.

Lemma body_main : semax_body Vprog Gprog f_main main_spec.
Proof.
  start_function.
  sep_apply (create_mem_mgr gv).
  repeat forward.
  rewrite (data_at_Tsh_split (tarray tschar 5)).
  rewrite (data_at_Tsh_split (tarray (tptr tschar) 2)).
  match goal with |- context [data_at Ews (tarray tschar 5) ?l v_a0] =>
    replace l with (map Vbyte (bytes_of [99;108;111;120] ++ [Byte.zero])) by reflexivity end.
  match goal with |- context [data_at Ews (tarray (tptr tschar) 2) ?l v_argv] =>
    replace l with ([v_a0] ++ [nullval]) by reflexivity end.
  forward_call (gv, 1, v_argv, [bytes_of [99;108;111;120]], [v_a0]).
  { simpl args_pred. unfold cstring.
    change (Zlength (bytes_of [99;108;111;120]) + 1) with 5. change (1 + 1) with 2.
    entailer!.
    match goal with H : In _ _ |- _ => simpl in H end.
    repeat match goal with H : _ \/ _ |- _ => destruct H as [H | H] end;
    try contradiction;
    match goal with H : @eq byte _ _ |- _ =>
      apply (f_equal Byte.unsigned) in H; vm_compute in H; discriminate end. }
  Intros r.
  forward.
  simpl args_pred. unfold cstring. Intros.
  change (Zlength (bytes_of [99;108;111;120]) + 1) with 5. change (1 + 1) with 2.
  sep_apply (data_at_Tsh_join (tarray tschar 5)).
  sep_apply (data_at_Tsh_join (tarray (tptr tschar) 2)).
  Exists r. entailer!.
Qed.
