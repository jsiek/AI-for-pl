(* Proofs of the objects group, continued from grpB.v (split for the
   build's time limit): findEntry, printValue, tableFindString. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.verif_object.
Require Import Clox.grpA Clox.grpB.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

Ltac null_ptr_contra :=
  match goal with H : ?x = ?n, Hp : isptr ?x |- _ =>
    rewrite H in Hp; simpl in Hp; contradiction end.

Ltac unf sh cap idx es e Hfc Ek :=
  match goal with |- context [data_at sh tEntry ?x (field_address (tarray tEntry cap) (SUB idx) e)] =>
    sep_apply (unfocus_entry sh cap idx es e x ltac:(lia) ltac:(auto) Hfc
                 ltac:(rewrite <- Ek; apply Znth_indep_d'; lia)) end.

Lemma body_findEntry: semax_body Vprog Gprog f_findEntry findEntry_spec.
Proof.
  start_function.
  assert (HL : ~ In key L) by (eapply string_not_lent; eauto).
  assert (Hnd : NoDup (map fst U)) by (destruct H4; auto).
  sep_apply (objlist_hash_focus gv U L key H2 HL Hnd). Intros h.
  forward.
  forward.
  sep_apply (modus_ponens_wand (field_at Ews tString (DOT _hash) (Vint h) key) (objlist_l gv U L U)).
  replace (Int.sub (Int.repr cap) (Int.repr 1)) with (Int.repr (cap - 1))
    by (unfold Int.sub; rewrite !Int.unsigned_repr by rep_lia; auto).
  assert_PROP (field_compatible (tarray tEntry cap) [] e) as Hfc by entailer!.
  forward.
  forward_loop
    (EX idx : Z, EX tb : val,
     PROP (0 <= idx < cap; tomb_ok cap es e tb)
     LOCAL (temp _index (Vint (Int.repr idx)); temp _tombstone tb; temp _entries e;
            temp _capacity (vint cap); temp _key key)
     SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e))%assert
  continue:
    (EX idx : Z, EX tb : val,
     PROP (0 <= idx < cap; tomb_ok cap es e tb)
     LOCAL (temp _index (Vint (Int.repr idx)); temp _tombstone tb; temp _entries e;
            temp _capacity (vint cap); temp _key key)
     SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e))%assert.
  { pose proof (and_bound' h (cap - 1) ltac:(rep_lia)).
    Exists (Int.unsigned (Int.and h (Int.repr (cap - 1)))) nullval.
    rewrite Int.repr_unsigned. entailer!. unfold tomb_ok. auto. }
  { Intros idx tb.
    forward. forward.
    assert (Ea : force_val (sem_binary_operation' Oadd (tptr tEntry) tuint e (vint idx)) = field_address (tarray tEntry cap) (SUB idx) e).
    { rewrite field_address_offset by auto with field_compatible.
      destruct e; try (destruct Hfc; contradiction). simpl. f_equal.
      unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Int.unsigned_repr by rep_lia. rewrite ptrofs_mul_repr. f_equal. }
    rewrite Ea. clear Ea.
    destruct (entry_split' (Znth idx es)) as (k & vt & vb & vn & vo & Ek).
    assert (Hein : entry_in U (Znth idx es))
      by (rewrite Forall_forall in H1; apply H1; apply Znth_In; lia).
    rewrite Ek in Hein. destruct Hein as [Hkn Hvin].
    simpl in Hvin. destruct Hvin as [[z [Hvt Hz]] _]. subst vt.
    assert (Hkp : k = nullval \/ (In (k, 6) U /\ isptr k)).
    { destruct Hkn as [Hkn | Hkn]; [auto | right; split; auto].
      destruct H4 as [_ Hfa]. rewrite Forall_forall in Hfa. apply (Hfa _ Hkn). }
    assert (Hktc : tc_val (tptr tString) k).
    { destruct Hkp as [-> | [_ Hp]]; [simpl; auto|]. destruct k; try contradiction; simpl; auto. }
    rewrite (focus_elem sh tEntry cap idx es e) by (auto; lia).
    fixZk Ek. Intros.
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB idx) e)) as Hfe
      by entailer!.
    pose proof (off0_fa _ Hfe) as Eo.
    pose proof (off8_fa _ Hfe) as Eo8.
    pose proof (fa_entry_isptr cap idx e Hfc ltac:(lia)) as Hep.
    forward.
    forward_if (EX tb2 : val,
      PROP (tomb_ok cap es e tb2)
      LOCAL (temp _index (vint idx); temp _tombstone tb2; temp _entries e;
             temp _capacity (vint cap); temp _key key)
      SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e))%assert.
    { destruct Hkp as [-> | [Hk6 _]].
      - apply denote_tc_test_eq_split; apply valid_pointer_null.
      - apply denote_tc_test_eq_split; [| apply valid_pointer_null].
        vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto;
                             eapply string_not_lent; eauto]). }
    { (* key == NULL *)
      subst k.
      forward.
      unf sh cap idx es e Hfc Ek.
      forward_if.
      - (* nil value: return *)
        destruct H6 as [-> | (j & Hj & -> & Hjn)].
        + forward_if (PROP () LOCAL (temp _t'1 (field_address (tarray tEntry cap) (SUB idx) e))
                      SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e)).
          all: try solve [apply denote_tc_test_eq_split; apply valid_pointer_null].
          all: try solve [exfalso; first [discriminate | solve [auto]]].
          all: try solve [forward; entailer!].
          forward. Exists idx. entailer!. left. rewrite Ek. reflexivity.
        + pose proof (fa_entry_isptr cap j e Hfc Hj) as Hjp.
          forward_if (PROP () LOCAL (temp _t'1 (field_address (tarray tEntry cap) (SUB j) e))
                      SEP (objlist_l gv U L U; data_at sh (tarray tEntry cap) es e)).
          all: try solve [apply denote_tc_test_eq_split; [| apply valid_pointer_null];
                          vp_find ltac:(solve [apply arr_elem_valid0; auto])].
          all: try solve [exfalso; first [discriminate | solve [auto] | null_ptr_contra]].
          all: try solve [forward; entailer!].
          forward. Exists j. entailer!.
      - (* deleted entry: a tombstone *)
        destruct H6 as [-> | (j & Hj & -> & Hjn)].
        + forward_if.
          all: try solve [apply denote_tc_test_eq_split; apply valid_pointer_null].
          all: try solve [exfalso; first [discriminate | solve [auto]]].
          forward. Exists (field_address (tarray tEntry cap) (SUB idx) e). entailer!.
          right. exists idx. split; [lia|]. split; auto. rewrite Ek. reflexivity.
        + pose proof (fa_entry_isptr cap j e Hfc Hj) as Hjp.
          forward_if.
          all: try solve [apply denote_tc_test_eq_split; [| apply valid_pointer_null];
                          vp_find ltac:(solve [apply arr_elem_valid0; auto])].
          all: try solve [exfalso; first [discriminate | solve [auto] | null_ptr_contra]].
          forward. Exists (field_address (tarray tEntry cap) (SUB j) e). entailer!.
          all: try (unfold tomb_ok; first [right; exists j; auto | eauto]).
    }
    { (* key <> NULL *)
      destruct Hkp as [Hk0 | [Hk6 Hkp]]; [contradiction|].
      assert (HkL : ~ In k L) by (eapply string_not_lent; eauto).
      forward.
      unf sh cap idx es e Hfc Ek.
      forward_if.
      { apply denote_tc_test_eq_split.
        - vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto]).
        - vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto]). }
      - forward. Exists idx. entailer!. right. rewrite Ek. reflexivity.
      - forward. Exists tb. entailer!.
    }
    { Intros tb2. forward.
      replace (Int.sub (Int.repr cap) (Int.repr 1)) with (Int.repr (cap - 1))
        by (unfold Int.sub; rewrite !Int.unsigned_repr by rep_lia; auto).
      rewrite add_repr.
      pose proof (and_bound' (Int.repr (idx + 1)) (cap - 1) ltac:(rep_lia)).
      Exists (Int.unsigned (Int.and (Int.repr (idx + 1)) (Int.repr (cap - 1)))) tb2.
      rewrite Int.repr_unsigned. entailer!. }
  }
Qed.

Lemma pv_focus : forall gv stk sh vp (v : reptype tValue) src U js t,
  readable_share sh ->
  val_arg gv stk sh vp v src * vm_state gv U [] js t stk |--
  EX sh' : share, !! readable_share sh' && (data_at sh' tValue v vp *
    (data_at sh' tValue v vp -* (val_arg gv stk sh vp v src * vm_state gv U [] js t stk))).
Proof.
  intros. destruct src as [k|].
  - unfold val_arg. Intros. subst vp v.
    match goal with H : (0 <= k < 16384)%Z |- _ => rename H into Hk end.
    Exists Ews. rewrite vm_state_unfold. Intros frs gl st ini os.
    match goal with Hp : vm_props _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof Hp as Hp'; destruct Hp' as (_&_&_&_&_&Hl&_) end.
    sep_apply (vm_slot_focus gv frs js t stk gl st ini (head_ptr os) (head_ptr U) k Hk Hl).
    entailer!.
    rewrite <- wand_sepcon_adjoint.
    sep_apply (modus_ponens_wand (data_at Ews tValue (Znth k stk) (stack_slot gv k))
                 (vm_data gv frs js t stk gl st ini (head_ptr os) (head_ptr U))).
    Exists frs gl st ini os. entailer!.
  - unfold val_arg. Exists sh. entailer!.
    rewrite <- wand_sepcon_adjoint. cancel.
Qed.

Lemma tsh_join : forall t p,
  data_at_ Ews t p * data_at_ (Share.comp Ews) t p |-- data_at_ Tsh t p.
Proof. intros. rewrite pv_tsh_split. apply derives_refl. Qed.

Lemma vmw_fold : forall gv U L js t stk,
  vm_state gv U L js t stk * lits gv * stdio gv * mem_mgr gv |-- vmw gv U L js t stk.
Proof. intros. unfold vmw. apply derives_refl. Qed.

Lemma stdio_fold : forall gv,
  data_at Ers FILEp (gv ___stdin_FILE) (gv _stdin) *
  data_at Ers FILEp (gv ___stdout_FILE) (gv _stdout) *
  data_at Ers FILEp (gv ___stderr_FILE) (gv _stderr) |-- stdio gv.
Proof. intros. unfold stdio. apply derives_refl. Qed.

Lemma lit_in : forall id, In id (map fst lit_table) -> exists s, In (id, s) lit_table.
Proof.
  intros id H. apply list_in_map_inv in H. destruct H as [[i s] [E H]]. simpl in E. subst. eauto.
Qed.

Lemma lits_focus' : forall gv m s, is_lit gv m s ->
  lits gv |-- cstring Ers s m * (cstring Ers s m -* lits gv).
Proof. intros gv m s [id [Hin ->]]. apply lits_focus; auto. Qed.

Ltac no_default_pv := exfalso; match goal with H : ?x <> ?x |- _ => apply H; reflexivity end.

Ltac get_lit id :=
  let s := fresh "s" in let Hs := fresh "Hs" in
  destruct (lit_in id ltac:(simpl; tauto)) as [s Hs].

Lemma body_printValue : semax_body Vprog Gprog f_printValue printValue_spec.
Proof.
  start_function.
  unfold vmw. repeat flatten_sepcon_in_SEP.
  sep_apply (pv_focus gv stk sh vp v src U js t SH). Intros sh'.
  remember (data_at sh' tValue v vp -* (val_arg gv stk sh vp v src * vm_state gv U [] js t stk)) as W eqn:EW.
  pose proof H as Hvin.
  destruct v as [vt [vb [vn vo]]]. destruct H as [[z [-> Hz]] [Hb [Hn [Ho Hobj]]]].
  forward.
  assert (Hz4 : z = 0 \/ z = 1 \/ z = 2 \/ z = 3) by lia.
  unfold stdio. repeat flatten_sepcon_in_SEP.
  destruct Hz4 as [-> | [-> | [-> | ->]]].
  - (* bool *)
    forward_if; try discriminate.
    + forward.
      forward_if (EX m : val,
        PROP (exists s, is_lit gv m s)
        LOCAL (temp _t'1 m; temp _value vp; gvars gv; lvar _buf (tarray tschar 32) v_buf)
        SEP (data_at sh' tValue (vint 0, (vb, (vn, vo))) vp; W; lits gv;
             data_at Ers FILEp (gv ___stdin_FILE) (gv _stdin);
             data_at Ers FILEp (gv ___stdout_FILE) (gv _stdout);
             data_at Ers FILEp (gv ___stderr_FILE) (gv _stderr); mem_mgr gv;
             data_at_ Tsh (tarray tschar 32) v_buf))%assert.
      { forward. Exists (gv ___stringlit_80). entailer!.
        get_lit ___stringlit_80. exists s. exists ___stringlit_80. auto. }
      { forward. Exists (gv ___stringlit_79). entailer!.
        get_lit ___stringlit_79. exists s. exists ___stringlit_79. auto. }
      Intros m. match goal with H : exists s, is_lit gv m s |- _ => destruct H as (s & Hm) end.
      replace_SEP 2 (cstring Ers s m * (cstring Ers s m -* lits gv)).
      { go_lowerx. rewrite sepcon_emp. apply lits_focus'; auto. }
      flatten_sepcon_in_SEP.
      forward.
      forward_call (Ers, m, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      sep_apply (modus_ponens_wand (cstring Ers s m) (lits gv)).
      forward.
      sep_apply (modus_ponens_wand (data_at sh' tValue (vint 0, (vb, (vn, vo))) vp)
        (val_arg gv stk sh vp (vint 0, (vb, (vn, vo))) src * vm_state gv U [] js t stk)).
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* nil *)
    forward_if; try discriminate.
    + forward.
      get_lit ___stringlit_78.
      replace_SEP 3 (cstring Ers s (gv ___stringlit_78) * (cstring Ers s (gv ___stringlit_78) -* lits gv)).
      { go_lowerx. rewrite sepcon_emp. apply lits_focus; auto. }
      flatten_sepcon_in_SEP.
      forward_call (Ers, gv ___stringlit_78, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      sep_apply (modus_ponens_wand (cstring Ers s (gv ___stringlit_78)) (lits gv)).
      forward.
      try rewrite EW; sep_apply (modus_ponens_wand (data_at sh' tValue (vint 1, (vb, (vn, vo))) vp)
        (val_arg gv stk sh vp (vint 1, (vb, (vn, vo))) src * vm_state gv U [] js t stk)).
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* number *)
    forward_if; try discriminate.
    + destruct vn; try contradiction.
      forward.
      rewrite pv_tsh_split. Intros.
      forward_call (v_buf, 32, f).
      Intros s.
      sep_apply (pv_cstringn_split Ews s 32 v_buf). Intros.
      forward.
      forward_call (Ews, v_buf, s, gv ___stdout_FILE, false, gv).
      { entailer!. unfold std_stream. auto. }
      try Intros r.
      sep_apply (pv_cstringn_join Ews s 32 v_buf ltac:(auto)).
      sep_apply (tsh_join (tarray tschar 32) v_buf).
      forward.
      try rewrite EW; sep_apply (modus_ponens_wand (data_at sh' tValue (vint 2, (vb, (Vfloat f, vo))) vp)
        (val_arg gv stk sh vp (vint 2, (vb, (Vfloat f, vo))) src * vm_state gv U [] js t stk)).
      unfold vmw, stdio. entailer!.
    + no_default_pv.
  - (* object *)
    forward_if; try discriminate.
    + destruct (Hobj eq_refl) as [k Hk].
      try rewrite EW; sep_apply (modus_ponens_wand (data_at sh' tValue (vint 3, (vb, (vn, vo))) vp)
        (val_arg gv stk sh vp (vint 3, (vb, (vn, vo))) src * vm_state gv U [] js t stk)).
      flatten_sepcon_in_SEP.
      sep_apply (stdio_fold gv).
      sep_apply (vmw_fold gv U [] js t stk).
      forward_call (gv, U, js, t, stk, vp, sh, (vint 3, (vb, (vn, vo))), src, k).
      { try unfold obj_val. exists vb, vn, vo. auto. }
      forward.
      entailer!.
    + no_default_pv.
Qed.

Definition str_parts (k : val) (s : list byte) (cp : val) (h : int) : mpred :=
  field_at Ews tString (DOT _length) (vint (Zlength s)) k *
  field_at Ews tString (DOT _chars) cp k *
  field_at Ews tString (DOT _hash) (Vint h) k *
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp.

Lemma objlist_str_focus : forall gv U L k,
  In (k, 6) U -> ~ In k L -> NoDup (map fst U) ->
  objlist_l gv U L U |-- EX s : list byte, EX cp : val, EX h : int,
    !! (~ In Byte.zero s /\ Zlength s < Int.max_signed) &&
    (str_parts k s cp h * (str_parts k s cp h -* objlist_l gv U L U)).
Proof.
  intros gv U L k Hin HL Hnd.
  rewrite (objlist_l_lend gv U L U k 6 Hin HL Hnd) at 1. unfold node at 1.
  unfold obj_body at 1. Intros s cp h. Exists s cp h. unfold str_parts. entailer!.
  rewrite <- wand_sepcon_adjoint.
  rewrite (objlist_l_lend gv U L U k 6 Hin HL Hnd). unfold node. unfold obj_body.
  Exists s cp h. entailer!.
Qed.

Lemma chars_split : forall s cp,
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp =
  data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp *
  data_at Ews (tarray tschar (Zlength s + 1 - Zlength s)) (map Vbyte [Byte.zero])
    (field_address0 (tarray tschar (Zlength s + 1)) (SUB (Zlength s)) cp).
Proof.
  intros. rewrite map_app.
  apply (split2_data_at_Tarray_app (Zlength s) (Zlength s + 1) Ews tschar (map Vbyte s) (map Vbyte [Byte.zero])).
  - list_solve.
  - list_solve.
Qed.

Lemma chars_join : forall s cp,
  data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp *
  data_at Ews (tarray tschar (Zlength s + 1 - Zlength s)) (map Vbyte [Byte.zero])
    (field_address0 (tarray tschar (Zlength s + 1)) (SUB (Zlength s)) cp)
  |-- data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp.
Proof. intros. rewrite (chars_split s cp). apply derives_refl. Qed.

Lemma str_back : forall k s cp h P,
  field_at Ews tString (DOT _length) (vint (Zlength s)) k *
  field_at Ews tString (DOT _chars) cp k *
  field_at Ews tString (DOT _hash) (Vint h) k *
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp *
  (str_parts k s cp h -* P) |-- P.
Proof.
  intros. fold (str_parts k s cp h). apply modus_ponens_wand.
Qed.

Lemma body_tableFindString: semax_body Vprog Gprog f_tableFindString tableFindString_spec.
Proof.
  start_function.
  destruct H0 as [Hc [Hcap Hes]]. unfold MAXCAP in Hcap.
  assert (Hnd : NoDup (map fst U)) by (destruct H2; auto).
  unfold table_val.
  forward.
  forward_if.
  { forward. Exists nullval. entailer!. left. auto. }
  assert (Hc0 : cnt <> 0) by (intro; subst; contradiction).
  rewrite table_heap_pos by lia. Intros.
  forward.
  forward.
  replace (Int.sub (Int.repr cap) (Int.repr 1)) with (Int.repr (cap - 1))
    by (unfold Int.sub; rewrite !Int.unsigned_repr by rep_lia; auto).
  assert_PROP (field_compatible (tarray tEntry cap) [] e) as Hfc by entailer!.
  forward_loop
    (EX idx : Z,
     PROP (0 <= idx < cap)
     LOCAL (temp _index (Vint (Int.repr idx)); temp _table t; temp _chars c;
            temp _length (vint (Zlength b)); temp _hash (Vint h))
     SEP (data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
          data_at Ews (tarray tEntry cap) es e; objlist_l gv U L U;
          data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert
  continue:
    (EX idx : Z,
     PROP (0 <= idx < cap)
     LOCAL (temp _index (Vint (Int.repr idx)); temp _table t; temp _chars c;
            temp _length (vint (Zlength b)); temp _hash (Vint h))
     SEP (data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
          data_at Ews (tarray tEntry cap) es e; objlist_l gv U L U;
          data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert.
  { pose proof (and_bound' h (cap - 1) ltac:(rep_lia)).
    Exists (Int.unsigned (Int.and h (Int.repr (cap - 1)))).
    rewrite Int.repr_unsigned. entailer!. }
  { Intros idx.
    forward. forward. forward.
    assert (Ea : force_val (sem_binary_operation' Oadd (tptr tEntry) tuint e (vint idx)) = field_address (tarray tEntry cap) (SUB idx) e).
    { rewrite field_address_offset by auto with field_compatible.
      destruct e; try (destruct Hfc; contradiction). simpl. f_equal.
      unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Int.unsigned_repr by rep_lia. rewrite ptrofs_mul_repr. f_equal. }
    rewrite Ea. clear Ea.
    destruct (entry_split' (Znth idx es)) as (k & vt & vb & vn & vo & Ek).
    assert (Hein : entry_in U (Znth idx es))
      by (rewrite Forall_forall in Hes; apply Hes; apply Znth_In; lia).
    rewrite Ek in Hein. destruct Hein as [Hkn Hvin].
    simpl in Hvin. destruct Hvin as [[z [Hvt Hz]] _]. subst vt.
    assert (Hkp : k = nullval \/ (In (k, 6) U /\ isptr k)).
    { destruct Hkn as [Hkn | Hkn]; [auto | right; split; auto].
      destruct H2 as [_ Hfa]. rewrite Forall_forall in Hfa. apply (Hfa _ Hkn). }
    assert (Hktc : tc_val (tptr tString) k).
    { destruct Hkp as [-> | [_ Hp]]; [simpl; auto|]. destruct k; try contradiction; simpl; auto. }
    rewrite (focus_elem Ews tEntry cap idx es e) by (auto; lia).
    fixZk Ek. Intros.
    assert_PROP (field_compatible tEntry [] (field_address (tarray tEntry cap) (SUB idx) e)) as Hfe
      by entailer!.
    pose proof (off0_fa _ Hfe) as Eo.
    pose proof (off8_fa _ Hfe) as Eo8.
    forward.
    forward_if
      (PROP ()
       LOCAL (temp _index (vint idx); temp _table t; temp _chars c;
              temp _length (vint (Zlength b)); temp _hash (Vint h))
       SEP (data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
            data_at Ews (tarray tEntry cap) es e; objlist_l gv U L U;
            data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c)).
    { destruct Hkp as [-> | [Hk6 _]].
      - apply denote_tc_test_eq_split; apply valid_pointer_null.
      - apply denote_tc_test_eq_split; [| apply valid_pointer_null].
        vp_find ltac:(solve [apply objlist_l_valid with (k := 6); auto;
                             eapply string_not_lent; eauto]). }
    { (* key == NULL *)
      subst k.
      forward.
      unf Ews cap idx es e Hfc Ek.
      forward_if.
      - forward. Exists nullval. rewrite table_heap_pos by lia. entailer!; try (left; auto).
      - forward. entailer!. }
    { (* key <> NULL *)
      destruct Hkp as [Hk0 | [Hk6 Hkp]]; [contradiction|].
      assert (HkL : ~ In k L) by (eapply string_not_lent; eauto).
      forward.
      replace_SEP 5 (EX s : list byte, EX cp : val, EX h : int,
        !! (~ In Byte.zero s /\ Zlength s < Int.max_signed) &&
        (str_parts k s cp h * (str_parts k s cp h -* objlist_l gv U L U))).
      { go_lowerx. rewrite sepcon_emp. apply objlist_str_focus; auto. }
      Intros s cp hs.
      Intros. unfold str_parts at 1. Intros.
      forward.
      forward_if
        (EX v1 : int,
         PROP (v1 <> Int.zero -> Zlength s = Zlength b)
         LOCAL (temp _t'1 (Vint v1); temp _t'9 k;
                temp _entry (field_address (tarray tEntry cap) (SUB idx) e);
                temp _index (vint idx); temp _table t; temp _chars c;
                temp _length (vint (Zlength b)); temp _hash (Vint h))
         SEP (data_at Ews (tarray tEntry idx) (sublist 0 idx es) e;
              data_at Ews tEntry (k, (vint z, (vb, (vn, vo)))) (field_address (tarray tEntry cap) (SUB idx) e);
              data_at Ews (tarray tEntry (cap - (idx + 1))) (sublist (idx + 1) cap es)
                (field_address0 (tarray tEntry cap) (SUB (idx + 1)) e);
              field_at Ews tString (DOT _length) (vint (Zlength s)) k;
              field_at Ews tString (DOT _chars) cp k;
              field_at Ews tString (DOT _hash) (Vint hs) k;
              data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp;
              str_parts k s cp hs -* objlist_l gv U L U;
              data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
              data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert.
      { forward. forward. forward.
        Exists (if Int.eq hs h then Int.one else Int.zero). entailer!.
        all: try (destruct (Int.eq hs h); reflexivity).
        all: try (intros _; first [assumption | apply repr_inj_signed; try rep_lia; congruence]). }
      { forward. Exists Int.zero. entailer!. }
      Intros v1.
      forward_if
        (EX v2 : int,
         PROP ()
         LOCAL (temp _t'2 (Vint v2); temp _t'9 k;
                temp _entry (field_address (tarray tEntry cap) (SUB idx) e);
                temp _index (vint idx); temp _table t; temp _chars c;
                temp _length (vint (Zlength b)); temp _hash (Vint h))
         SEP (data_at Ews (tarray tEntry idx) (sublist 0 idx es) e;
              data_at Ews tEntry (k, (vint z, (vb, (vn, vo)))) (field_address (tarray tEntry cap) (SUB idx) e);
              data_at Ews (tarray tEntry (cap - (idx + 1))) (sublist (idx + 1) cap es)
                (field_address0 (tarray tEntry cap) (SUB (idx + 1)) e);
              field_at Ews tString (DOT _length) (vint (Zlength s)) k;
              field_at Ews tString (DOT _chars) cp k;
              field_at Ews tString (DOT _hash) (Vint hs) k;
              data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp;
              str_parts k s cp hs -* objlist_l gv U L U;
              data_at sht tTable (vint cnt, (vint cap, e)) t; malloc_token Ews (tarray tEntry cap) e;
              data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert.
      { assert (Hlen : Zlength s = Zlength b)
          by (match goal with H : v1 <> Int.zero -> _ |- _ => apply H end; auto).
        forward. forward.
        rewrite (chars_split s cp). Intros.
        replace (data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp)
          with (data_at Ews (tarray tschar (Zlength b)) (map Vbyte s) cp) by (rewrite Hlen; reflexivity).
        forward_call (Ews, shc, cp, c, Zlength b, s, b).
        Intros i.
        replace (data_at Ews (tarray tschar (Zlength b)) (map Vbyte s) cp)
          with (data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp) by (rewrite Hlen; reflexivity).
        sep_apply (chars_join s cp).
        forward.
        Exists (if Int.eq i Int.zero then Int.one else Int.zero). entailer!.
        all: try (change (Int.repr 0) with Int.zero; destruct (Int.eq i Int.zero); reflexivity). }
      { forward. Exists Int.zero. entailer!. }
      Intros v2.
      forward_if.
      { forward.
        sep_apply (str_back k s cp hs (objlist_l gv U L U)).
        unf Ews cap idx es e Hfc Ek.
        forward.
        Exists k. rewrite table_heap_pos by lia. entailer!; try (right; auto). }
      { forward.
        sep_apply (str_back k s cp hs (objlist_l gv U L U)).
        unf Ews cap idx es e Hfc Ek.
        entailer!. } }
    { forward. forward.
      replace (Int.sub (Int.repr cap) (Int.repr 1)) with (Int.repr (cap - 1))
        by (unfold Int.sub; rewrite !Int.unsigned_repr by rep_lia; auto).
      rewrite add_repr.
      pose proof (and_bound' (Int.repr (idx + 1)) (cap - 1) ltac:(rep_lia)).
      Exists (Int.unsigned (Int.and (Int.repr (idx + 1)) (Int.repr (cap - 1)))).
      rewrite Int.repr_unsigned. entailer!. }
  }
Qed.
