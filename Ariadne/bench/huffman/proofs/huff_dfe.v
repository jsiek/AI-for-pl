Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Lemma eta_exp2 : forall (Delta : tycontext) (P : environ -> mpred)
  (Q : Z -> Z -> environ -> mpred),
  ENTAIL Delta, P |-- (EX x : Z, EX y : Z, Q x y) ->
  ENTAIL Delta, P |-- (fun rho => @exp mpred _ Z (fun x => @exp mpred _ Z (fun y => Q x y rho))).
Proof. intros. exact H. Qed.

Lemma code_or_null_nonnull : forall q, q <> nullval -> code_or_null q = code_rep q.
Proof. intros. unfold code_or_null. rewrite if_false by auto. auto. Qed.

Lemma code_rep_intro : forall q nb bits bl,
  0 <= nb <= MAXBITS -> Zlength bl = numbytes nb -> is_pointer_or_null bits ->
  malloc_token Ews t_code q * data_at Ews t_code (Vlong (Int64.repr nb), bits) q *
  bits_rep nb bits bl |-- code_rep q.
Proof. intros. unfold code_rep. Exists nb bits bl. entailer!. Qed.

Lemma body_do_file_encode : semax_body Vprog Gprog f_do_file_encode do_file_encode_spec.
Proof.
  start_function.
  unfold enc_rep. Intros.
  forward. forward.
  forward_loop (EX cb : Z, EX cbit : Z,
    PROP (0 <= cb <= 255; 0 <= cbit <= 7)
    LOCAL (temp _curbyte (Vint (Int.repr cb)); temp _curbit (Vint (Int.repr cbit));
           temp _in fi; temp _out fo; temp _se pSE; gvars gv)
    SEP (fh own_i fi; fh own_o fo; malloc_token Ews t_enc pSE;
         data_at Ews t_enc codes pSE; iter_sepcon code_or_null codes))
  break: (EX cb : Z, EX cbit : Z,
    PROP (0 <= cb <= 255; 0 <= cbit <= 7)
    LOCAL (temp _curbyte (Vint (Int.repr cb)); temp _curbit (Vint (Int.repr cbit));
           temp _in fi; temp _out fo; temp _se pSE; gvars gv)
    SEP (fh own_i fi; fh own_o fo; malloc_token Ews t_enc pSE;
         data_at Ews t_enc codes pSE; iter_sepcon code_or_null codes)).
  - Exists 0 0. entailer!.
  - Intros cb cbit.
    sep_apply (fh_pre gv own_i fi H).
    forward_call (fi, own_i, gv).
    Intros r.
    change (if own_i then FILE_handle fi else emp) with (fh own_i fi).
    forward.
    forward_if.
    assert (Hr : 0 <= r <= 255).
    { match goal with Hd : r = -1 \/ _, Hn : Int.repr r <> _ |- _ =>
        destruct Hd as [Hd|Hd]; [subst; exfalso; apply Hn; reflexivity | exact Hd] end. }
    forward.
    rewrite zext8_repr by lia. rewrite zext8_repr by lia.
    rewrite (iter_sepcon_Znth code_or_null codes r) by lia.
    Intros.
    assert_PROP (is_pointer_or_null (Znth r codes)) by entailer!.
    unfold t_enc. forward.
    unfold code_or_null at 1.
    forward_if (PROP ()
      LOCAL (temp _code (Znth r codes); temp _curbyte (Vint (Int.repr cb));
             temp _curbit (Vint (Int.repr cbit));
             temp _in fi; temp _out fo; temp _se pSE; gvars gv)
      SEP (fh own_i fi; fh own_o fo;
           malloc_token Ews (tarray (tptr t_code) 256) pSE;
           data_at Ews (tarray (tptr t_code) 256) codes pSE;
           code_rep (Znth r codes);
           iter_sepcon code_or_null (remove_Znth r codes))).
    + if_tac; ptr_test_tac.
    + rewrite if_true by nullv.
      forward. Exists (Int.repr 1). unfold enc_rep.
      rewrite (iter_sepcon_Znth code_or_null codes r) by lia.
      entailer!. unfold code_or_null. rewrite if_true by nullv. cancel.
    + rewrite if_false by nullv. forward. entailer!.
    + set (q := Znth r codes).
      unfold code_rep at 1. Intros nb bits bl.
      forward.
      forward_loop (EX i : Z, EX cb' : Z, EX cbit' : Z,
        PROP (0 <= i <= nb; 0 <= cb' <= 255; 0 <= cbit' <= 7)
        LOCAL (temp _i (Vlong (Int64.repr i)); temp _code q;
               temp _curbyte (Vint (Int.repr cb')); temp _curbit (Vint (Int.repr cbit'));
               temp _in fi; temp _out fo; temp _se pSE; gvars gv)
        SEP (fh own_i fi; fh own_o fo;
             malloc_token Ews (tarray (tptr t_code) 256) pSE;
             data_at Ews (tarray (tptr t_code) 256) codes pSE;
             malloc_token Ews t_code q;
             data_at Ews t_code (Vlong (Int64.repr nb), bits) q;
             bits_rep nb bits bl;
             iter_sepcon code_or_null (remove_Znth r codes)))%assert
      continue: (EX i : Z, EX cb' : Z, EX cbit' : Z,
        PROP (0 <= i < nb; 0 <= cb' <= 255; 0 <= cbit' <= 7)
        LOCAL (temp _i (Vlong (Int64.repr i)); temp _code q;
               temp _curbyte (Vint (Int.repr cb')); temp _curbit (Vint (Int.repr cbit'));
               temp _in fi; temp _out fo; temp _se pSE; gvars gv)
        SEP (fh own_i fi; fh own_o fo;
             malloc_token Ews (tarray (tptr t_code) 256) pSE;
             data_at Ews (tarray (tptr t_code) 256) codes pSE;
             malloc_token Ews t_code q;
             data_at Ews t_code (Vlong (Int64.repr nb), bits) q;
             bits_rep nb bits bl;
             iter_sepcon code_or_null (remove_Znth r codes)))%assert
      break: (EX cb' : Z, EX cbit' : Z,
        PROP (0 <= cb' <= 255; 0 <= cbit' <= 7)
        LOCAL (temp _curbyte (Vint (Int.repr cb')); temp _curbit (Vint (Int.repr cbit'));
               temp _in fi; temp _out fo; temp _se pSE; gvars gv)
        SEP (fh own_i fi; fh own_o fo;
             malloc_token Ews (tarray (tptr t_code) 256) pSE;
             data_at Ews (tarray (tptr t_code) 256) codes pSE;
             malloc_token Ews t_code q;
             data_at Ews t_code (Vlong (Int64.repr nb), bits) q;
             bits_rep nb bits bl;
             iter_sepcon code_or_null (remove_Znth r codes)))%assert.
      * Exists 0 cb cbit. entailer!.
      * Intros i cb' cbit'.
        unfold MAXBITS in *.
        forward.
        forward_if.
        2: { forward. Exists cb' cbit'. entailer!. }
        unfold bits_rep.
        destruct (eq_dec bits nullval).
        { Intros. lia. }
        Intros.
        forward.
        replace (numbytes nb) with (Zlength bl) by auto.
        forward_call (Ews, bits, bl, i).
        { repeat split; try rep_lia; rewrite H8; apply numbytes_bound; lia. }
        Intros rb.
        forward.
        { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
        set (nc := Int.zero_ext 8 (Int.or (Int.repr cb') (Int.shl rb (Int.repr cbit')))).
        pose proof (zext8_unsigned (Int.or (Int.repr cb') (Int.shl rb (Int.repr cbit')))).
        forward. forward.
        rewrite add_repr, zext8_repr by lia. rewrite ?zext8_repr by lia.
        forward_if (EX cb2 : Z, EX cbit2 : Z,
          PROP (0 <= cb2 <= 255; 0 <= cbit2 <= 7)
          LOCAL (temp _i (Vlong (Int64.repr i)); temp _code q;
               temp _curbyte (Vint (Int.repr cb2)); temp _curbit (Vint (Int.repr cbit2));
               temp _in fi; temp _out fo; temp _se pSE; gvars gv)
          SEP (fh own_i fi; fh own_o fo;
             malloc_token Ews (tarray (tptr t_code) 256) pSE;
             data_at Ews (tarray (tptr t_code) 256) codes pSE;
             malloc_token Ews t_code q;
             data_at Ews t_code (Vlong (Int64.repr nb), bits) q;
             bits_rep nb bits bl;
             iter_sepcon code_or_null (remove_Znth r codes)))%assert.
        -- sep_apply (fh_pre gv own_o fo H0).
           forward_call (Int.unsigned nc, fo, own_o, gv).
           { rewrite Int.repr_unsigned. entailer!. }
           { subst nc. rep_lia. }
           change (if own_o then FILE_handle fo else emp) with (fh own_o fo).
           forward. forward.
           Exists 0 0. unfold bits_rep. rewrite if_false by auto. rewrite <- H8.
           entailer!.
        -- forward. Exists (Int.unsigned nc) (cbit' + 1).
           unfold bits_rep. rewrite if_false by auto. rewrite <- H8.
           rewrite Int.repr_unsigned. entailer!.
        -- Intros cb2 cbit2. Exists i cb2 cbit2. entailer!.
           unfold bits_rep. rewrite if_false by auto. cancel.
      * Intros i cb' cbit'. forward. Exists (i + 1) cb' cbit'. entailer!.
      * Intros cb' cbit'.
        unfold POSTCONDITION, abbreviate. simpl RA_normal.
        apply eta_exp2. Exists cb' cbit'.
        rewrite (iter_sepcon_Znth code_or_null codes r) by lia.
        assert_PROP (isptr q) by entailer!.
        rewrite (code_or_null_nonnull (Znth r codes)) by (apply isptr_not_null; auto).
        sep_apply (code_rep_intro q nb bits bl); auto. entailer!. apply derives_refl.
    + forward. Exists cb cbit. entailer!.
  - try Intros cb cbit.
    forward_if (PROP ()
      LOCAL (gvars gv)
      SEP (fh own_i fi; fh own_o fo; malloc_token Ews t_enc pSE;
         data_at Ews t_enc codes pSE; iter_sepcon code_or_null codes)).
    + sep_apply (fh_pre gv own_o fo H0).
      match goal with |- context [temp _curbyte (Vint (Int.repr ?c))] =>
        forward_call (c, fo, own_o, gv) end.
      change (if own_o then FILE_handle fo else emp) with (fh own_o fo).
      entailer!.
    + forward. entailer!.
    + forward. Exists (Int.repr 0). unfold enc_rep. entailer!.
Qed.
