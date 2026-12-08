Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.

Lemma body_binary : semax_body Vprog Gprog f_binary binary_spec.
Proof.
  start_function.
  open_world.
  forward.
  assert_PROP (Zlength rs = 40) as Hlen by entailer!.
  forward_call (gv, k2, Ews, rs).
  forward.
  { match goal with |- context [@Znth ?A ?d k2 rs] =>
      assert (Hr : rule_ok (@Znth A d k2 rs)) by
        (apply (proj1 (@Forall_Znth A d rs rule_ok)); [assumption | rewrite <- Hlen in Hk2; exact Hk2]);
      destruct (@Znth A d k2 rs) as [? [? ?]]; destruct Hr as [? [-> ?]] end.
    entailer!. }
  match goal with |- context [@Znth ?A ?d k2 rs] =>
    assert (Hr : rule_ok (@Znth A d k2 rs)) by
      (apply (proj1 (@Forall_Znth A d rs rule_ok)); [assumption | rewrite <- Hlen in Hk2; exact Hk2]);
    destruct (@Znth A d k2 rs) as [pf [inf pr]]; destruct Hr as [kp [-> Hkp]] end.
  close_world.
  forward_call (gv, vint (kp + 1)).
  forward_if.
  all: try (forward_call (gv, vint 15, vint 22); forward; entailer!).
  all: try (forward_call (gv, vint 17, vint 22); forward; entailer!).
  all: try (forward_call (gv, vint 16, vint 22); forward; entailer!).
  all: try (forward; fail).
  all: first [ (forward_call (gv, vint 15); forward; entailer!)
             | (forward_call (gv, vint 16); forward; entailer!)
             | (forward_call (gv, vint 17); forward; entailer!)
             | (forward_call (gv, vint 18); forward; entailer!)
             | (forward_call (gv, vint 19); forward; entailer!)
             | (forward_call (gv, vint 20); forward; entailer!)
             | (forward_call (gv, vint 21); forward; entailer!) ].
Qed.

Ltac fix_prev :=
  match goal with Hf : field_compatible tParser [] (?gv _parser) |- _ =>
    let Hp := fresh in pose proof Hf as Hp; destruct Hp as [Hp _];
    unfold field_address; rewrite if_true by auto with field_compatible;
    destruct (gv _parser); try contradiction; reflexivity end.

Lemma tc_uchar_zext : forall x, tc_val tuchar (Vint (Int.zero_ext 8 x)).
Proof.
  intros. simpl. pose proof (Int.zero_ext_range 8 x ltac:(computable)) as H.
  change (two_p 8) with 256 in H. rep_lia.
Qed.

Lemma body_argumentList : semax_body Vprog Gprog f_argumentList argumentList_spec.
Proof.
  start_function.
  forward.
  forward_call (gv, vint 1). Intros r.
  forward_if (EX v : val, PROP (tc_val tuchar v) LOCAL (temp _argCount v; gvars gv) SEP (world gv)).
  - forward_loop (EX v : val, PROP (tc_val tuchar v) LOCAL (temp _argCount v; gvars gv) SEP (world gv))
      break: (EX v : val, PROP (tc_val tuchar v) LOCAL (temp _argCount v; gvars gv) SEP (world gv)).
    + Exists (Vint (Int.repr 0)). entailer!.
    + Intros v. int_val v tuchar.
      forward_call gv.
      forward_if (PROP () LOCAL (temp _argCount (Vint i); gvars gv) SEP (world gv)).
      * forward_call (gv, gv ___stringlit_17). entailer!.
      * forward. entailer!.
      * forward.
        forward_call (gv, vint 4). Intros r2.
        forward_if.
        -- forward. Exists (Vint (Int.zero_ext 8 (Int.add i (Int.repr 1)))).
           entailer!; try apply tc_uchar_zext.
        -- forward. Exists (Vint (Int.zero_ext 8 (Int.add i (Int.repr 1)))).
           entailer!; try apply tc_uchar_zext.
  - forward. Exists (Vint (Int.repr 0)). entailer!.
  - Intros v'. forward_call (gv, vint 1, gv ___stringlit_18). forward.
    match goal with |- _ |-- EX a : val, !! (?v = a) && _ => Exists v end.
    entailer!.
Qed.

Lemma body_dot : semax_body Vprog Gprog f_dot dot_spec.
Proof.
  start_function.
  forward_call (gv, vint 19, gv ___stringlit_19).
  open_world.
  assert_PROP (field_compatible tParser [] (gv _parser)) by entailer!.
  close_world.
  forward_call (gv, field_address tParser [StructField _previous] (gv _parser)).
  all: try fix_prev.
  Intros r1.
  match goal with |- context [temp _name ?nm] =>
  forward_if (EX b : bool, PROP () LOCAL (temp _t'4 (Val.of_bool b); temp _name nm; gvars gv) SEP (world gv));
  [ forward_call (gv, vint 13); Intros r2; forward;
    bool_val r2; [Exists false | Exists true]; entailer!
  | forward; Exists false; entailer!
  | Intros b; forward_if;
    [ forward_call gv; forward_call (gv, vint 13, nm); entailer!
    | forward_call (gv, vint 0); Intros r3; forward_if;
      [ forward_call gv; Intros r4;
        match goal with |- context [temp _argCount ?ac] =>
          forward_call (gv, vint 29, nm); forward_call (gv, ac); entailer! end
      | forward_call (gv, vint 12, nm); entailer! ] ] ]
  end.
Qed.

Lemma body_namedVariable : semax_body Vprog Gprog f_namedVariable namedVariable_spec.
Proof.
  start_function.
  open_world. forward. close_world.
  forward_call (gv, cur, t).
  Intros r1.
  assert_PROP (tc_val tint r1) as Hr1 by entailer!.
  destruct r1 as [|i1| | | |]; try contradiction.
  forward.
  forward_if (EX a : val, EX g : val, EX s : val,
     PROP () LOCAL (temp _arg a; temp _getOp g; temp _setOp s; gvars gv;
                    temp _name t; temp _canAssign ca) SEP (world gv)).
  - forward. forward. Exists (Vint i1) (vint 5) (vint 6). entailer!.
  - open_world. forward. close_world.
    forward_call (gv, cur0, t). Intros r2.
    assert_PROP (tc_val tint r2) as Hr2 by entailer!.
    destruct r2 as [|i2| | | |]; try contradiction.
    forward. forward.
    forward_if.
    + forward. forward. Exists (Vint i2) (vint 10) (vint 11). entailer!.
    + forward_call (gv, t). Intros r3.
      forward. forward.
      Exists r3 (vint 7) (vint 9). entailer!.
  - Intros a g s.
    forward_if (EX b : bool, PROP () LOCAL (temp _t'5 (Val.of_bool b); temp _arg a;
       temp _getOp g; temp _setOp s; gvars gv; temp _name t; temp _canAssign ca) SEP (world gv)).
    + forward_call (gv, vint 13). Intros r4. forward.
      bool_val r4; [Exists false | Exists true]; entailer!.
    + forward. Exists false. entailer!.
    + Intros b. forward_if.
      * forward_call gv.
        forward_call (gv, eval_cast tuchar tuchar s, eval_cast tuchar tuchar (eval_cast tint tuchar a)).
        entailer!.
      * forward_call (gv, eval_cast tuchar tuchar g, eval_cast tuchar tuchar (eval_cast tint tuchar a)).
        entailer!.
Qed.

Lemma body_compile : semax_body Vprog Gprog f_compile compile_spec.
Proof.
  start_function.
  rewrite (data_at__Tsh_split tCompiler).
  assert_PROP (isptr src) as Hsrc.
  { unfold cstringn. Intros. sep_apply data_at_local_facts. entailer!. }
  open_world.
  sep_apply (data_at_data_at_ Ews tScanner sc (gv _scanner)).
  forward_call (gv, src).
  close_world.
  forward_call (gv, v_compiler, vint 3).
  open_world. forward. forward. close_world.
  forward_call gv.
  forward_loop (PROP () LOCAL (gvars gv; lvar _compiler tCompiler v_compiler; temp _source src)
    SEP (world gv; cstringn sh s n src; data_at_ Ews tCompiler v_compiler;
         data_at_ (Share.comp Ews) tCompiler v_compiler))
   break: (PROP () LOCAL (gvars gv; lvar _compiler tCompiler v_compiler; temp _source src)
    SEP (world gv; cstringn sh s n src; data_at_ Ews tCompiler v_compiler;
         data_at_ (Share.comp Ews) tCompiler v_compiler)).
  - entailer!.
  - forward_call (gv, vint 39). Intros r.
    bool_val r;
    (forward_if; [ forward_call gv; entailer! | forward; entailer! ]).
  - forward_call gv. Intros f.
    open_world. forward.
    close_world.
    forward_if (EX v : val, PROP () LOCAL (temp _t'3 v; gvars gv;
        lvar _compiler tCompiler v_compiler; temp _source src)
      SEP (world gv; cstringn sh s n src; data_at_ Ews tCompiler v_compiler;
           data_at_ (Share.comp Ews) tCompiler v_compiler)).
    + forward. match goal with |- context [temp _t'3 ?v] => Exists v end. entailer!.
    + forward. match goal with |- context [temp _t'3 ?v] => Exists v end. entailer!.
    + Intros v. forward.
      sep_apply (data_at__Tsh_join tCompiler).
      match goal with |- _ |-- EX a : val, _ => Exists (eval_cast (tptr tvoid) (tptr tFunction) v) end.
      entailer!.
Qed.

Lemma vm_rep_fold' : forall gv fr fc stk st gl strs is ou ob objs,
  isptr st ->
  data_at Ews tVM (fr, (fc, (stk, (st, (gl, (strs, (is, (ou, ob)))))))) (gv _vm) *
  table_heap_of gl * table_heap_of strs * objlist objs ob |-- vm_rep gv.
Proof. intros. apply (vm_rep_fold gv (fr, (fc, (stk, (st, (gl, (strs, (is, (ou, ob)))))))) objs); auto. Qed.

Lemma body_pop : semax_body Vprog Gprog f_pop pop_spec.
Proof.
  start_function.
  open_world.
  rewrite vm_rep_unfold. Intros v objs.
  destruct v as [fr [fc [stk [st [gl [strs [is [ou ob]]]]]]]].
  match goal with H : isptr (vm_stackTop _) |- _ => unfold vm_stackTop in H; simpl in H end.
  destruct st; try contradiction.
  forward. forward. forward. forward.
  change (vm_globals (fr, (fc, (stk, (Vptr b i, (gl, (strs, (is, (ou, ob))))))))) with gl.
  change (vm_strings (fr, (fc, (stk, (Vptr b i, (gl, (strs, (is, (ou, ob))))))))) with strs.
  change (vm_objects (fr, (fc, (stk, (Vptr b i, (gl, (strs, (is, (ou, ob))))))))) with ob.
  sep_apply (vm_rep_fold' gv fr fc stk (Vptr b (Ptrofs.sub i (Ptrofs.repr 24)))
     gl strs is ou ob objs I).
  close_world.
  match goal with |- _ |-- EX a : val, _ => Exists (Vptr b (Ptrofs.sub i (Ptrofs.repr 24))) end.
  entailer!.
Qed.

Lemma body_arityError : semax_body Vprog Gprog f_arityError arityError_spec.
Proof.
  start_function.
  forward.
  forward_call (Ers, gv ___stringlit_85, bytes_of [69;120;112;101;99;116;101;100;32],
                gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream; auto. }
  forward.
  forward_call (gv, gv ___stderr_FILE, a).
  { unfold std_stream; auto. }
  forward.
  forward_call (Ers, gv ___stringlit_86,
     bytes_of [32;97;114;103;117;109;101;110;116;115;32;98;117;116;32;103;111;116;32],
     gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream; auto. }
  forward.
  forward_call (gv, gv ___stderr_FILE, n).
  { unfold std_stream; auto. }
  forward.
  forward_call (Ers, gv ___stringlit_87, bytes_of [46], gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream; auto. }
  forward_call gv.
  entailer!.
Qed.

Lemma body_nameError : semax_body Vprog Gprog f_nameError nameError_spec.
Proof.
  start_function.
  forward.
  forward_call (sh, m, s, gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream; auto. }
  forward. forward.
  forward_call (shn, c, sn, gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream; auto. }
  forward.
  forward_call (Ers, gv ___stringlit_84, bytes_of [39;46], gv ___stderr_FILE, false, gv).
  { simpl. entailer!. unfold std_stream; auto. }
  forward_call gv.
  entailer!.
Qed.

Lemma body_string : semax_body Vprog Gprog f_string string_spec.
Proof.
  start_function.
  rewrite (data_at__Tsh_split tValue).
  open_world.
  pose proof Hl2 as Hl2c. destruct Hl2c as [l2 [El2 Hl2r]]. rewrite El2.
  forward. forward.
  close_world.
  destruct st2; try contradiction.
  forward_call (gv, Vptr b (Ptrofs.add i (Ptrofs.repr 1)), Vint (Int.sub (Int.repr l2) (Int.repr 2))).
  Intros q.
  forward_call (v_value, 3, false, Float.of_int (Int.repr 0), q).
  forward_call (gv, v_value).
  sep_apply (data_at_data_at_ Ews tValue).
  sep_apply (data_at__Tsh_join tValue).
  entailer!.
Qed.

Lemma body_syntheticToken : semax_body Vprog Gprog f_syntheticToken syntheticToken_spec.
Proof.
  start_function.
  forward. forward.
  forward_call (sh, bs, s).
  forward.
  open_world. forward. close_world.
  forward.
  entailer!.
Qed.

Lemma body_valuesEqual : semax_body Vprog Gprog f_valuesEqual valuesEqual_spec.
Proof.
  start_function.
  forward. forward.
  forward_if.
  - forward. Exists (Vint Int.zero). entailer!.
  - forward.
    assert (ta = tb) by (first [lia | apply repr_inj_signed; auto; rep_lia]).
    subst tb.
    assert (ta = 0 \/ ta = 1 \/ ta = 2 \/ ta = 3) as Hta by lia.
    destruct Hta as [-> | [-> | [-> | ->]]]; simpl.
    all: forward_if.
    all: try (forward; forward; forward;
              match goal with |- _ |-- EX a : val, !! (?v = a) && _ => Exists v end; entailer!).
    all: try (forward; match goal with |- _ |-- EX a : val, !! (?v = a) && _ => Exists v end; entailer!).
    forward. { entailer!. destruct ba; simpl; auto. }
    forward. { entailer!. destruct bb; simpl; auto. }
    forward.
    match goal with |- _ |-- EX a : val, !! (?v = a) && _ => Exists v end; entailer!.
Qed.

Lemma body_printFunction : semax_body Vprog Gprog f_printFunction printFunction_spec.
Proof.
  start_function.
  destruct (eq_dec nm nullval) as [Hn | Hn].
  - subst nm. forward. forward_if.
    + forward.
      forward_call (Ers, gv ___stringlit_56, bytes_of [60;115;99;114;105;112;116;62],
                    gv ___stdout_FILE, false, gv).
      { simpl. entailer!. unfold std_stream; auto. }
      forward. unfold bytes_of; simpl map. cancel.
    + contradiction.
  - Intros. forward. forward_if.
    + subst nm. contradiction.
    + forward.
      forward_call (Ers, gv ___stringlit_57, bytes_of [60;102;110;32],
                    gv ___stdout_FILE, false, gv).
      { simpl. entailer!. unfold std_stream; auto. }
      forward. forward. forward.
      forward_call (shn, cs, s, gv ___stdout_FILE, false, gv).
      { simpl. entailer!. unfold std_stream; auto. }
      forward.
      forward_call (Ers, gv ___stringlit_58, bytes_of [62], gv ___stdout_FILE, false, gv).
      { simpl. entailer!. unfold std_stream; auto. }
      entailer!.
Qed.

Lemma objlist_null : forall l, objlist l nullval |-- emp.
Proof.
  intros [|[q k] l]; simpl.
  - entailer!.
  - Intros nxt. entailer!.
Qed.

Lemma objlist_valid : forall l p, objlist l p |-- valid_pointer p.
Proof.
  intros [|[q k] l] p; simpl.
  - entailer!.
  - Intros nxt. entailer!.
Qed.

Lemma objlist_ptr : forall l p, objlist l p |-- !! is_pointer_or_null p.
Proof.
  intros [|[q k] l] p; simpl.
  - entailer!.
  - Intros nxt. entailer!.
Qed.

Lemma body_freeObjects : semax_body Vprog Gprog f_freeObjects freeObjects_spec.
Proof.
  start_function.
  assert_PROP (is_pointer_or_null ob).
  { go_lowerx. sep_apply (objlist_ptr objs ob). entailer!. }
  forward.
  forward_while (EX l : list (val * Z), EX o : val,
    PROP () LOCAL (temp _object o; gvars gv)
    SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) ob (gv _vm); objlist l o))%assert.
  - Exists objs ob. entailer!.
  - entailer!.
    apply denote_tc_test_eq_split; [ | auto with valid_pointer].
    sep_apply (objlist_valid l o).
    first [ (apply sepcon_valid_pointer1; apply derives_refl)
          | (apply sepcon_valid_pointer2; apply derives_refl) ].
  - destruct l as [|[q k] l].
    + simpl objlist. Intros. subst o. contradiction.
    + simpl objlist. Intros nxt. subst o.
      assert_PROP (is_pointer_or_null nxt).
      { go_lowerx. sep_apply (objlist_ptr l nxt). entailer!. }
      forward.
      forward_call (gv, q, k, nxt).
      forward.
      Exists (l, nxt). entailer!.
      apply derives_refl.
  - subst o. sep_apply (objlist_null l). forward. entailer!.
Qed.

Lemma cstringn_data_at_ : forall sh s n p,
  cstringn sh s n p |-- data_at_ sh (tarray tschar n) p.
Proof. intros. unfold cstringn. normalize. apply data_at_data_at_. Qed.

Lemma cstringn_valid : forall sh s n p, readable_share sh -> 0 < n ->
  cstringn sh s n p |-- valid_pointer p.
Proof.
  intros. unfold cstringn. normalize. apply data_at_valid_ptr; auto.
  simpl. rewrite Z.max_r by lia. lia.
Qed.

Lemma body_repl : semax_body Vprog Gprog f_repl repl_spec.
Proof.
  start_function.
  rewrite (data_at__Tsh_split (tarray tschar 1024)).
  forward_loop (PROP () LOCAL (gvars gv; lvar _line (tarray tschar 1024) v_line)
    SEP (world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdout_FILE) (gv _stdout);
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdin_FILE) (gv _stdin);
        cstring Ers (bytes_of [62;32]) (gv ___stringlit_101);
        cstring Ers (bytes_of [10]) (gv ___stringlit_7);
        data_at_ Ews (tarray tschar 1024) v_line;
        data_at_ (Share.comp Ews) (tarray tschar 1024) v_line))
   break: (PROP () LOCAL (gvars gv; lvar _line (tarray tschar 1024) v_line)
    SEP (world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdout_FILE) (gv _stdout);
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdin_FILE) (gv _stdin);
        cstring Ers (bytes_of [62;32]) (gv ___stringlit_101);
        cstring Ers (bytes_of [10]) (gv ___stringlit_7);
        data_at_ Ews (tarray tschar 1024) v_line;
        data_at_ (Share.comp Ews) (tarray tschar 1024) v_line)).
  - entailer!.
  - forward.
    forward_call (Ers, gv ___stringlit_101, bytes_of [62;32], gv ___stdout_FILE, false, gv).
    { simpl. entailer!. unfold std_stream; auto. }
    forward.
    forward_call (v_line, 1024, gv ___stdin_FILE, false, gv).
    { simpl. entailer!. unfold std_stream; auto. }
    Intros r.
    destruct (eq_dec r nullval) as [Hr | Hr].
    + forward_if.
      * forward.
        forward_call (Ers, gv ___stringlit_7, bytes_of [10], gv ___stdout_FILE, false, gv).
        { simpl. entailer!. unfold std_stream; auto. }
        forward. entailer!.
      * subst r. contradiction.
    + Intros s. subst r.
      forward_if.
      * apply denote_tc_test_eq_split; [ | auto with valid_pointer].
        sep_apply (cstringn_valid Ews s 1024 v_line); auto.
        apply sepcon_valid_pointer1. apply derives_refl.
      * contradiction.
      * forward_call (gv, Ews, s, 1024, v_line).
        sep_apply (cstringn_data_at_ Ews s 1024 v_line).
        entailer!.
  - forward.
    sep_apply (data_at__Tsh_join (tarray tschar 1024)).
    entailer!.
Qed.
