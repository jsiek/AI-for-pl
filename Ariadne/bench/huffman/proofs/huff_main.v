Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

(* main hands its globals to huffcode_main unexpanded *)
Ltac expand_main_pre ::= idtac.

Lemma join_Ews_ : forall t v p,
  data_at Ews t v p * data_at (Share.comp Ews) t v p |-- data_at_ Tsh t p.
Proof.
  intros. rewrite (data_at_share_join _ _ _ _ _ _ (comp_join_top Ews)).
  apply data_at_data_at_.
Qed.

Lemma body_main : semax_body Vprog Gprog f_main main_spec.
Proof.
  start_function.
  eapply semax_pre with (PROP () LOCAL (gvars gv)
     SEP (globvars2pred gv (prog_vars prog); has_ext tt) *
     fold_right sepcon emp
       [var_block Tsh (_a0, tarray tschar 9);
        var_block Tsh (_argv, tarray (tptr tschar) 2)]).
  { apply andp_left2. apply sepcon_derives; [ | apply derives_refl ].
    intro rho. unfold main_pre_old. unfold PROPx, LOCALx, SEPx, local, lift1. simpl.
    unfold gvars_denote. normalize.
    rewrite prop_true_andp. auto. unfold_lift. split; auto. }
  repeat
   lazymatch goal with |- semax _ (_ * fold_right sepcon emp (var_block _ (?i,_) :: _)) _ _ =>
     simple apply var_block_lvar2;
       [ reflexivity | reflexivity | reflexivity | reflexivity | let n := fresh "v" i in intros n ]
   end.
  repeat (simple apply postcondition_var_block;
   [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |  ]).
  change (fold_right sepcon emp (@nil (environ->mpred))) with
   (@emp (environ->mpred) _ _).
  rewrite ?sepcon_emp, ?emp_sepcon.
  repeat rewrite <- data_at__offset_zero.
  abbreviate_semax.
  sep_apply (create_mem_mgr gv).
  do 11 forward.
  set (s := map Byte.repr [104;117;102;102;99;111;100;101]).
  match goal with |- context [data_at Tsh (tarray tschar 9) ?l v_a0] =>
    replace l with (map Vbyte (s ++ [Byte.zero])) by reflexivity end.
  match goal with |- context [data_at Tsh (tarray (tptr tschar) 2) ?l v_argv] =>
    replace l with ([v_a0] ++ [nullval]) by reflexivity end.
  rewrite <- (data_at_share_join _ _ _ _ _ _ (comp_join_top Ews)).
  rewrite <- (data_at_share_join _ _ _ (tarray tschar 9) _ _ (comp_join_top Ews)).
  Intros.
  forward_call (gv, 1, v_argv, [s], [v_a0]).
  { simpl args_pred. unfold cstring. rewrite prop_true_andp.
    change (1 + 1) with 2. cancel.
    unfold s. simpl. intuition (try discriminate). }
  Intros r.
  forward.
  Exists r. simpl args_pred. unfold cstring. Intros. change (1+1) with 2.
  sep_apply (join_Ews_ (tarray tschar 9) (map Vbyte (s ++ [Byte.zero])) v_a0).
  sep_apply (join_Ews_ (tarray (tptr tschar) 2) ([v_a0] ++ [nullval]) v_argv).
  entailer!.
Qed.
