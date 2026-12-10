Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas Clox.obj_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

Lemma eq_der : forall P Q : mpred, P = Q -> Q |-- P.
Proof. intros. subst. apply derives_refl. Qed.

Lemma methods_back : forall v o,
  data_at Ews tTable v (field_address tClass (DOT _methods) o) |-- field_at Ews tClass (DOT _methods) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma fields_back : forall v o,
  data_at Ews tTable v (field_address tInstance (DOT _fields) o) |-- field_at Ews tInstance (DOT _fields) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma chunk_back : forall v o,
  data_at Ews tChunk v (field_address tFunction (DOT _chunk) o) |-- field_at Ews tFunction (DOT _chunk) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Ltac free_obj T v o gv Hfc :=
  forward_call (existT (fun t => list (reptype t)) T [v], o, 1, 0, sizeof T, gv);
  [ assert (o <> nullval) by (intro; subst; destruct Hfc; contradiction);
    rewrite if_false by auto; simpl; cancel | ];
  destruct (zeq 0 0); [|lia]; (let v := fresh "vret" in try Intros v); forward; entailer!.

Lemma body_freeObject : semax_body Vprog Gprog f_freeObject freeObject_spec.
Proof.
  start_function.
  forward.
  forward_if (PROP () LOCAL () SEP (mem_mgr gv)).
  - simpl obj_body. Intros r m.
    assert_PROP (field_compatible tBound [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    sep_apply (eq_der _ _ (blk0 (vint 0, nx) r m o Hfc)).
    free_obj constr:(tBound) constr:(((vint 0, nx), (r, m))) o gv Hfc.
  - simpl obj_body. Intros n cnt cap es e.
    assert_PROP (field_compatible tClass [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    rewrite (field_at_data_at Ews tClass (DOT _methods)).
    forward_call (field_address tClass (DOT _methods) o, cnt, cap, es, e, gv).
    sep_apply (methods_back (table_val 0 0 nullval) o).
    sep_apply (eq_der _ _ (blk1 (vint 1, nx) n (table_val 0 0 nullval) o Hfc)).
    free_obj constr:(tClass) constr:(((vint 1, nx), (n, table_val 0 0 nullval))) o gv Hfc.
  - simpl obj_body. Intros f n ups us.
    assert_PROP (field_compatible tClosure [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    destruct (zeq n 0) as [Hn | Hn].
    + Intros. subst n ups.
      forward. forward. forward.
      forward_call (existT (fun t => list (reptype t)) (tptr tUpvalue) [], nullval, 0, 0, 0, gv).
      { rewrite if_true by auto. cancel. }
      destruct (zeq 0 0); [|lia]. try Intros vret.
      sep_apply (eq_der _ _ (blk2 (vint 2, nx) f (vint 0) nullval o Hfc)).
      free_obj constr:(tClosure) constr:(((vint 2, nx), (f, (nullval, vint 0)))) o gv Hfc.
    + Intros.
      assert_PROP (isptr ups) as Hups by entailer!.
      forward. forward. forward.
      forward_call (existT (fun t => list (reptype t)) (tptr tUpvalue) us, ups, n, 0,
                    (8 * Int.signed (Int.repr n))%Z, gv).
      { rewrite if_false by (destruct ups; try contradiction; discriminate). cancel. }
      destruct (zeq 0 0); [|lia]. try Intros vret.
      sep_apply (eq_der _ _ (blk2 (vint 2, nx) f (vint n) ups o Hfc)).
      free_obj constr:(tClosure) constr:(((vint 2, nx), (f, (ups, vint n)))) o gv Hfc.
  - simpl obj_body. Intros ar uc nm bs ls cap code lines vals vcap varr.
    assert_PROP (field_compatible tFunction [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    rewrite (field_at_data_at Ews tFunction (DOT _chunk)).
    forward_call (field_address tFunction (DOT _chunk) o, bs, ls, cap, code, lines, vals, vcap, varr, gv).
    sep_apply (chunk_back (chunk_val [] [] 0 nullval nullval [] 0 nullval) o).
    sep_apply (eq_der _ _ (blk3 (vint 3, nx) (vint ar) (vint uc) nm
                 (chunk_val [] [] 0 nullval nullval [] 0 nullval) o Hfc)).
    free_obj constr:(tFunction)
      constr:(((vint 3, nx), (vint ar, (vint uc, (chunk_val [] [] 0 nullval nullval [] 0 nullval, nm)))))
      o gv Hfc.
  - simpl obj_body. Intros kl cnt cap es e.
    assert_PROP (field_compatible tInstance [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    rewrite (field_at_data_at Ews tInstance (DOT _fields)).
    forward_call (field_address tInstance (DOT _fields) o, cnt, cap, es, e, gv).
    sep_apply (fields_back (table_val 0 0 nullval) o).
    sep_apply (eq_der _ _ (blk4 (vint 4, nx) kl (table_val 0 0 nullval) o Hfc)).
    free_obj constr:(tInstance) constr:(((vint 4, nx), (kl, table_val 0 0 nullval))) o gv Hfc.
  - simpl obj_body. Intros f.
    assert_PROP (field_compatible tNative [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    sep_apply (eq_der _ _ (blk5 (vint 5, nx) f o Hfc)).
    free_obj constr:(tNative) constr:(((vint 5, nx), f)) o gv Hfc.
  - simpl obj_body. Intros s cp h.
    assert_PROP (field_compatible tString [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    assert_PROP (isptr cp) as Hcp by entailer!.
    forward. forward. forward.
    forward_call (existT (fun t => list (reptype t)) tschar (map Vbyte (s ++ [Byte.zero])), cp,
                  Zlength s + 1, 0, Zlength s + 1, gv).
    { rewrite if_false by (destruct cp; try contradiction; discriminate). cancel. }
    destruct (zeq 0 0); [|lia]. try Intros vret.
    sep_apply (eq_der _ _ (blk6 (vint 6, nx) (vint (Zlength s)) cp (Vint h) o Hfc)).
    free_obj constr:(tString) constr:(((vint 6, nx), (vint (Zlength s), (cp, Vint h)))) o gv Hfc.
  - simpl obj_body. Intros loc c nx'.
    assert_PROP (field_compatible tUpvalue [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    sep_apply (eq_der _ _ (blk7 (vint 7, nx) loc c nx' o Hfc)).
    free_obj constr:(tUpvalue) constr:(((vint 7, nx), (loc, (c, nx')))) o gv Hfc.
  - exfalso. rewrite !Int.unsigned_repr in * by rep_lia. lia.
Qed.
