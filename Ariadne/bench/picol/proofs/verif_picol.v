Require Import VST.floyd.proofauto. Require Import VST.floyd.library.
Require Import Picol.picol_full Picol.spec_picol.
#[export] Existing Instance NullExtension.Espec.
Require Import Picol.picol_defs Picol.verif_libc Picol.verif_util Picol.verif_parse
  Picol.verif_parse2 Picol.verif_parse3 Picol.verif_gettoken Picol.verif_interp Picol.verif_frames Picol.verif_vars Picol.verif_cmd_common
  Picol.verif_retcodes Picol.verif_core_cmds Picol.verif_cmds Picol.verif_control
  Picol.verif_proc Picol.verif_main Picol.verif_pstring Picol.verif_strutil Picol.verif_cmdexpr
  Picol.verif_evalutil Picol.verif_callproc Picol.verif_globs Picol.verif_pmain Picol.verif_expr Picol.verif_evalutil2 Picol.verif_eval.
Require Import Picol.ariadne_tactics.

(* Gprog is defined in picol_defs.v (frozen specs of spec_picol.v + ours). *)


Ltac ext_ret :=
  repeat (rewrite exp_unfold; let x := fresh "x" in Intros x);
  rewrite <- insert_local; rewrite lower_andp;
  apply derives_extract_prop;
  let H1 := fresh "Hr" in let H2 := fresh "Hr" in
  intros [H1 H2]; unfold_lift in H1; unfold_lift in H2;
  match goal with r: option val |- _ => destruct r end; try contradiction;
  unfold eval_id in H1; simpl in H1; subst.


Transparent peq.
Lemma prog_correct: semax_prog prog tt Vprog Gprog.
Proof.
  prove_semax_prog.
  semax_func_cons body_fopen.
  { rewrite exp_unfold. Intros pp.
  rewrite <- insert_local. rewrite lower_andp.
  apply derives_extract_prop. intros [Hret Hret2]. unfold_lift in Hret. unfold_lift in Hret2.
  match goal with r: option val |- _ => destruct r end; try contradiction.
  unfold eval_id in Hret; simpl in Hret. subst pp. destruct (eq_dec _ nullval) as [Hn|Hn].
    rewrite Hn; entailer!. renormalize. sep_apply (FILE_handle_ptr v1). entailer!. }
  semax_func_cons body_fclose. { ext_ret. entailer!. }
  semax_func_cons body_fflush. { ext_ret. entailer!. }
  semax_func_cons body_fread. { ext_ret. entailer!. }
  semax_func_cons body_fgets.
  { ext_ret. destruct (eq_dec _ nullval) as [Hn|Hn]. rewrite Hn; entailer!.
    unfold PROPx, LOCALx, SEPx; simpl. normalize. unfold cstringn. entailer!. }
  semax_func_cons body_fputs. { ext_ret. entailer!. }
  semax_func_cons body_perror.
  semax_func_cons body_strtod. { ext_ret. entailer!. }
  semax_func_cons body_realloc.
  { ext_ret. destruct (eq_dec _ nullval) as [Hn|Hn]. rewrite Hn; entailer!.
    unfold PROPx, LOCALx, SEPx; simpl. normalize. entailer!. }
  Opaque peq.
  semax_func_cons body_free.
  semax_func_cons body_exit.
  fast_sfc body_xrealloc.
  fast_sfc body_xstrdup.
  fast_sfc body_fmt_append.
  fast_sfc body_fmt_str3.
  fast_sfc body_fmt_int.
  semax_func_cons body_fmt_double.
  fast_sfc body_picolInitParser.
  fast_sfc body_picolParseSep.
  fast_sfc body_picolParseEol.
  fast_sfc body_picolParseCommand.
  fast_sfc body_picolParseVar.
  fast_sfc body_picolParseBrace.
  fast_sfc body_picolParseString.
  fast_sfc body_picolParseComment.
  fast_sfc body_picolGetToken.
  fast_sfc body_picolInitInterp.
  fast_sfc body_picolSetResult.
  fast_sfc body_picolGetVar.
  fast_sfc body_picolSetVar.
  fast_sfc body_picolGetCommand.
  fast_sfc body_picolRegisterCommand.
  fast_sfc body_picolEval.
  fast_sfc body_picolExpr.
  fast_sfc body_picolExprExpansion.
  fast_sfc body_picolArityErr.
  fast_sfc body_picolCommandExpr.
  fast_sfc body_picolCommandSet.
  fast_sfc body_picolCommandPuts.
  fast_sfc body_picolCommandIf.
  fast_sfc body_picolCommandWhile.
  fast_sfc body_picolCommandRetCodes.
  fast_sfc body_picolDropCallFrame.
  fast_sfc body_picolFreeInterp.
  fast_sfc body_picolCallProcFail.
  fast_sfc body_picolCommandCallProc.
  fast_sfc body_picolCommandProc.
  fast_sfc body_picolCommandReturn.
  fast_sfc body_picolRegisterCoreCommands.
  fast_sfc body_picol_main.
  fast_sfc body_strlen.
  fast_sfc body___strchrnul.
  fast_sfc body_strchr.
  fast_sfc body_strcmp.
  fast_sfc body_memcpy.
  fast_sfc body_isupper.
  fast_sfc body___isupper_l.
  fast_sfc body_main.
Qed.
