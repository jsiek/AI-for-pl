Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.

(* ---------- memory.c ---------- *)

Lemma body_reallocate : semax_body Vprog Gprog f_reallocate reallocate_spec.
Proof.
  start_function.
  destruct told as [t old].
  change (projT1 (existT (fun t0 : type => list (reptype t0)) t old)) with t in *.
  change (projT2 (existT (fun t0 : type => list (reptype t0)) t old)) with old in *.
  forward_if.
  - assert (m = 0).
    { apply (f_equal Int64.unsigned) in H3.
      rewrite Int64.unsigned_repr in H3 by (unfold Ptrofs.max_unsigned in H1; simpl in H1; rep_lia).
      rewrite Int64.unsigned_zero in H3. nia. }
    subst m.
    forward_call (tarray t n, p, gv).
    { destruct (eq_dec p nullval). entailer!. sep_apply data_at_data_at_. cancel. }
    forward. Exists nullval. entailer!.
  - assert (m <> 0). { intro; subst m. rewrite Z.mul_0_r in H3. contradiction. }
    forward_call (existT (fun t0 : type => list (reptype t0)) t old, p, n, m, gv).
    { simpl. cancel. }
    Intros q.
    forward_if (PROP (q <> nullval) LOCAL (temp _result q)
      SEP (mem_mgr gv; malloc_token Ews (tarray t m) q *
             data_at Ews (tarray t m)
               (sublist 0 (Z.min n m) old ++ Zrepeat (default_val t) (m - Z.min n m)) q)).
    { destruct (eq_dec q nullval); entailer!. }
    + forward_call 1. entailer!.
    + forward. rewrite if_false by auto. entailer!.
    + Intros. forward. Exists q. rewrite if_false by auto.
      destruct (zeq m 0); [contradiction|]. entailer!.
Qed.

(* ---------- value.c ---------- *)

Lemma body_setValue : semax_body Vprog Gprog f_setValue setValue_spec.
Proof.
  start_function.
  forward. forward. forward. forward. entailer!. destruct b; apply derives_refl.
Qed.

Lemma body_copyValue : semax_body Vprog Gprog f_copyValue copyValue_spec.
Proof.
  start_function.
  destruct v as [t [b [n o]]]. destruct H as (Ht & Hb & Hn & Ho).
  destruct t; try contradiction. destruct b; try contradiction. destruct n; try contradiction.
  repeat forward. entailer!.
  destruct Hb as [-> | ->]; apply derives_refl.
Qed.

Lemma body_initValueArray : semax_body Vprog Gprog f_initValueArray initValueArray_spec.
Proof.
  start_function.
  repeat forward. entailer!.
Qed.

Lemma body_freeValueArray : semax_body Vprog Gprog f_freeValueArray freeValueArray_spec.
Proof.
  start_function.
  unfold varray_val, varray_heap. Intros.
  assert_PROP (arr = nullval -> cap = 0) as Hnull.
  { destruct (zeq cap 0). entailer!. entailer!.
    match goal with H : field_compatible _ _ arr, E : arr = nullval |- _ =>
      subst arr; destruct H as [Hp _]; contradiction end. }
  replace_SEP 2 (if eq_dec arr nullval then emp else (
     (malloc_token Ews (tarray tValue cap) arr *
      data_at Ews (tarray tValue cap)
        (vals ++ Zrepeat (default_val tValue) (cap - Zlength vals)) arr))%logic).
  { entailer!. apply zeq_heap_eqdec. entailer!. }
  assert_PROP (is_pointer_or_null arr) by (destruct (eq_dec arr nullval); entailer!).
  forward. forward.
  forward_call (existT (fun t => list (reptype t)) tValue
                  (vals ++ Zrepeat (default_val tValue) (cap - Zlength vals)),
                arr, cap, 0, (24 * cap)%Z, gv).
  { simpl. cancel. }
  { specialize (Hnull eq_refl); subst cap; split; [reflexivity|];
       assert (vals = []) by (apply Zlength_nil_inv; pose proof (Zlength_nonneg vals); lia);
       subst; reflexivity. }
  Intros vret. rewrite if_true by auto.
  forward_call p.
  entailer!.
Qed.

Lemma body_writeValueArray : semax_body Vprog Gprog f_writeValueArray writeValueArray_spec.
Proof.
  start_function.
  unfold varray_val, varray_heap. Intros.
  set (len := Zlength vals) in *.
  assert (0 <= len) by apply Zlength_nonneg.
  forward. forward.
  forward_if (EX cap' : Z, EX arr' : val,
    PROP (len < cap' <= Int.max_signed)
    LOCAL (temp _array p; temp _value vp; gvars gv)
    SEP (mem_mgr gv; data_at Ews tVArr (vint cap', (vint len, arr')) p;
         malloc_token Ews (tarray tValue cap') arr';
         data_at Ews (tarray tValue cap') (vals ++ Zrepeat (default_val tValue) (cap' - len)) arr';
         data_at sh tValue v vp))%assert.
  - assert (cap = len) by lia.
    assert_PROP (arr = nullval -> cap = 0) as Hnull.
    { destruct (zeq cap 0). entailer!. entailer!.
      match goal with H : field_compatible _ _ arr, E : arr = nullval |- _ =>
        subst arr; destruct H as [Hp _]; contradiction end. }
    replace_SEP 2 (if eq_dec arr nullval then emp else (
       (malloc_token Ews (tarray tValue cap) arr *
        data_at Ews (tarray tValue cap)
          (vals ++ Zrepeat (default_val tValue) (cap - len)) arr))%logic).
    { entailer!. apply zeq_heap_eqdec. entailer!. }
    assert_PROP (is_pointer_or_null arr) by (destruct (eq_dec arr nullval); entailer!).
    forward.
    set (ncap := if zlt cap 8 then 8 else cap * 2).
    assert (Hncap : len < ncap <= 536870912) by (unfold ncap; destruct (zlt cap 8); lia).
    forward_if (PROP () LOCAL (temp _t'1 (vint ncap); temp _oldCapacity (vint cap);
        temp _array p; temp _value vp; gvars gv)
      SEP (mem_mgr gv; data_at Ews tVArr (vint cap, (vint len, arr)) p;
        if eq_dec arr nullval then emp else (
         (malloc_token Ews (tarray tValue cap) arr *
          data_at Ews (tarray tValue cap)
            (vals ++ Zrepeat (default_val tValue) (cap - len)) arr))%logic;
        data_at sh tValue v vp)).
    + forward. entailer!. unfold ncap. rewrite if_true by lia. auto.
    + forward. entailer!. unfold ncap. rewrite if_false by lia. auto.
    + forward. forward. forward.
      forward_call (existT (fun t => list (reptype t)) tValue
                  (vals ++ Zrepeat (default_val tValue) (cap - len)),
                arr, cap, ncap, (24 * cap)%Z, gv).
      { simpl. cancel. }
      { simpl. split; [unfold Ptrofs.max_unsigned; simpl; lia|].
        intros E. specialize (Hnull E). split; [lia|].
        assert (vals = []) by (apply Zlength_nil_inv; unfold len in *; lia).
        subst vals. unfold len. rewrite Hnull. reflexivity. }
      Intros q. rewrite if_false by lia. Intros.
      forward.
      Exists ncap q. entailer!.
      cbn [projT1 projT2].
      rewrite Z.sub_diag. change (Zrepeat (default_val tValue) 0) with (@nil (reptype tValue)).
      rewrite app_nil_r. rewrite Z.min_l by lia. rewrite sublist_same by lia. apply derives_refl.
  - forward. Exists cap arr. rewrite if_false by lia. entailer!.
  - Intros cap' arr'.
    forward. forward.
    assert_PROP (field_compatible (tarray tValue cap') [] arr') by entailer!.
    assert (HL : Zlength (vals ++ Zrepeat (default_val tValue) (cap' - len)) = cap')
      by (rewrite Zlength_app, Zlength_Zrepeat by lia; unfold len; lia).
    rewrite (focus_elem Ews tValue cap' len _ arr') by (auto; lia).
    assert (HZ : Znth len (vals ++ Zrepeat (default_val tValue) (cap' - len)) = default_val tValue).
    { rewrite app_Znth2 by (unfold len; lia). unfold len. rewrite Z.sub_diag. apply Znth_Zrepeat. lia. }
    rewrite HZ. Intros.
    forward_call (sh, field_address (tarray tValue cap') [ArraySubsc len] arr', vp, v).
    forward. forward.
    Exists cap' arr'.
    assert (HU : upd_Znth len (vals ++ Zrepeat (default_val tValue) (cap' - len)) v =
                 (vals ++ [v]) ++ Zrepeat (default_val tValue) (cap' - Zlength (vals ++ [v]))).
    { unfold len in *. list_solve. }
    assert (HZL : Zlength (vals ++ [v]) = len + 1) by (unfold len; list_solve).
    unfold varray_val, varray_heap. rewrite if_false by lia.
    rewrite <- HU.
    rewrite <- (focus_elem_upd Ews tValue cap' len _ v arr') by (auto; lia).
    rewrite HZL.
    entailer!.
    apply Forall_app; split; [auto | constructor; auto].
Qed.
Lemma digit_char : forall u, 0 <= u -> exists c, c <> Byte.zero /\
  Int.sign_ext 8 (Int.sign_ext 8 (Int.repr (48 + u mod 10))) = Int.repr (Byte.signed c).
Proof.
  intros u Hu.
  assert (Hk : 0 <= u mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  exists (Byte.repr (48 + u mod 10)).
  destruct (u mod 10) as [|p|p] eqn:E; [| |lia].
  - split; [intro X; discriminate X | reflexivity].
  - assert (Zpos p = 1 \/ Zpos p = 2 \/ Zpos p = 3 \/ Zpos p = 4 \/ Zpos p = 5 \/
            Zpos p = 6 \/ Zpos p = 7 \/ Zpos p = 8 \/ Zpos p = 9) as D by lia.
    repeat destruct D as [D|D]; rewrite D; (split; [intro X; discriminate X | reflexivity]).
Qed.

Lemma divu_10 : forall u, 0 <= u <= Int.max_unsigned ->
  Int.divu (Int.repr u) (Int.repr 10) = Int.repr (u / 10).
Proof. intros. unfold Int.divu. rewrite !Int.unsigned_repr by rep_lia. reflexivity. Qed.

Lemma div_bound : forall u i, 2 <= i -> 0 <= u < 10 ^ (i - 1) -> 0 <= u / 10 < 10 ^ (i - 1 - 1).
Proof.
  intros u i Hi Hu. split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|].
  replace (i - 1) with (Z.succ (i - 1 - 1)) in Hu by lia.
  rewrite Z.pow_succ_r in Hu by lia. lia.
Qed.

Lemma pow_pos_ge : forall i u, 1 <= i -> 0 < u < 10 ^ (i - 1) -> 2 <= i.
Proof.
  intros i u Hi Hu. destruct (zeq i 1); [|lia]. subst. simpl in Hu. lia.
Qed.

Lemma body_printInt : semax_body Vprog Gprog f_printInt printInt_spec.
Proof.
  start_function.
  forward.
  forward_if (PROP () LOCAL (temp _t'1 (Vint (Int.repr (Z.abs n))); temp _i (vint 11);
      gvars gv; lvar _buf (tarray tschar 12) v_buf; temp _file f; temp _n (vint n))
    SEP (data_at_ Tsh (tarray tschar 12) v_buf)).
  - forward. entailer!. f_equal. f_equal. lia.
  - forward. entailer!. f_equal. f_equal. lia.
  - forward. forward.
    forward_loop (EX i : Z, EX u : Z, EX cs : list byte,
      PROP (2 <= i <= 11; Zlength cs = 11 - i; ~ In Byte.zero cs; 0 <= u < 10 ^ (i - 1); u <= Int.max_unsigned)
      LOCAL (temp _u (vint u); temp _i (vint i); gvars gv; lvar _buf (tarray tschar 12) v_buf;
             temp _file f; temp _n (vint n))
      SEP (data_at Tsh (tarray tschar 12) (Zrepeat Vundef i ++ map Vbyte (cs ++ [Byte.zero])) v_buf))
    continue: (EX i : Z, EX u : Z, EX cs : list byte,
      PROP (1 <= i <= 10; Zlength cs = 11 - i; ~ In Byte.zero cs; 0 <= u < 10 ^ (i - 1); u <= Int.max_unsigned)
      LOCAL (temp _u (vint u); temp _i (vint i); gvars gv; lvar _buf (tarray tschar 12) v_buf;
             temp _file f; temp _n (vint n))
      SEP (data_at Tsh (tarray tschar 12) (Zrepeat Vundef i ++ map Vbyte (cs ++ [Byte.zero])) v_buf))
    break: (EX i : Z, EX cs : list byte,
      PROP (1 <= i <= 10; Zlength cs = 11 - i; ~ In Byte.zero cs)
      LOCAL (temp _i (vint i); gvars gv; lvar _buf (tarray tschar 12) v_buf;
             temp _file f; temp _n (vint n))
      SEP (data_at Tsh (tarray tschar 12) (Zrepeat Vundef i ++ map Vbyte (cs ++ [Byte.zero])) v_buf)).
    + Exists 11 (Z.abs n) (@nil byte). entailer!.
      all: try (change (10 ^ (11 - 1)) with 10000000000; rep_lia).
    + Intros i u cs.
      forward. forward. forward.
      assert (HP : 10 ^ (i - 1) <= 10 ^ 10) by (apply Z.pow_le_mono_r; lia).
      change (10 ^ 10) with 10000000000 in HP.
      destruct (digit_char u) as [c [Hc Hv]]; [lia|].
      Exists (i - 1) (u / 10) (c :: cs).
      entailer!.
      * split; [list_solve|]. split; [intros [E|E]; [congruence | contradiction]|].
        pose proof (div_bound u i ltac:(lia) ltac:(lia)).
        assert (u / 10 <= u) by (apply Z.div_le_upper_bound; lia). lia.
      * rewrite Hv. change (Vint (Int.repr (Byte.signed c))) with (Vbyte c).
        apply derives_refl'. f_equal. simpl map. list_solve.
    + Intros i u cs.
      forward_if.
      * forward. Exists i u cs. entailer!.
        destruct (zeq u 0) as [U|U].
        { subst u. exfalso. first [congruence | match goal with H : _ |- _ => solve [inv H | discriminate H | contradiction] end]. }
        split; [apply (pow_pos_ge i u); lia | lia].
      * forward. Exists i cs. entailer!.
    + Intros i cs.
      forward_if (EX k : Z, EX ds : list byte,
        PROP (0 <= k <= 10; Zlength ds = 11 - k; ~ In Byte.zero ds)
        LOCAL (temp _i (vint k); gvars gv; lvar _buf (tarray tschar 12) v_buf; temp _file f)
        SEP (data_at Tsh (tarray tschar 12) (Zrepeat Vundef k ++ map Vbyte (ds ++ [Byte.zero])) v_buf)).
      * forward. forward. Exists (i - 1) (Byte.repr 45 :: cs). entailer!.
        -- split; [list_solve | intros [E|E]; [discriminate E | contradiction]].
        -- apply derives_refl'. f_equal. change (vint 45) with (Vbyte (Byte.repr 45)). simpl map. list_solve.
      * forward. Exists i cs. entailer!.
      * Intros k ds.
        assert_PROP (field_address0 (Tarray tschar 12 noattr) [ArraySubsc k] v_buf = offset_val k v_buf) as FA.
        { entailer!. rewrite field_address0_offset by auto with field_compatible. simpl. f_equal. lia. }
        unfold tarray.
        rewrite (split2_data_at_Tarray_tschar Tsh 12 k) by (autorewrite with sublist; lia).
        rewrite FA.
        replace (sublist k 12 (Zrepeat Vundef k ++ map Vbyte (ds ++ [Byte.zero]))) with (map Vbyte (ds ++ [Byte.zero])) by list_solve.
        replace (12 - k) with (Zlength ds + 1) by lia.
        Intros.
        replace_SEP 1 (cstring Tsh ds (offset_val k v_buf)).
        { unfold cstring. entailer!. }
        forward_call (Tsh, offset_val k v_buf, ds, f, false, gv).
        { entailer!. }
        unfold cstring. Intros.
        gather_SEP 0 2.
        replace_SEP 0 (data_at Tsh (Tarray tschar 12 noattr) (Zrepeat Vundef k ++ map Vbyte (ds ++ [Byte.zero])) v_buf).
        { entailer!.
          rewrite (split2_data_at_Tarray_tschar Tsh 12 k (Zrepeat Vundef k ++ map Vbyte (ds ++ [Byte.zero]))) by (autorewrite with sublist; lia).
          rewrite FA.
          replace (sublist k 12 (Zrepeat Vundef k ++ map Vbyte (ds ++ [Byte.zero]))) with (map Vbyte (ds ++ [Byte.zero])) by list_solve.
          replace (12 - k) with (Zlength ds + 1) by lia. cancel. }
        entailer!.
Qed.

(* ---------- chunk.c ---------- *)

Lemma body_initChunk : semax_body Vprog Gprog f_initChunk initChunk_spec.
Proof.
  start_function.
  forward. forward. forward. forward.
  assert_PROP (field_compatible tChunk (DOT _constants) p) by (entailer!; auto with field_compatible).
  unfold_data_at (data_at _ _ _ p).
  rewrite (field_at_data_at _ tChunk (DOT _constants)).
  forward_call (field_address tChunk (DOT _constants) p).
  entailer!.
  unfold_data_at (data_at _ tChunk _ p).
  rewrite (field_at_data_at _ tChunk (DOT _constants)).
  unfold varray_val. simpl. entailer!.
Qed.

Lemma body_freeChunk : semax_body Vprog Gprog f_freeChunk freeChunk_spec.
Proof.
  start_function.
  unfold chunk_val, chunk_heap. Intros.
  destruct (zeq cap 0) as [Z0|Z0].
  - Intros. subst cap code lines.
    forward. forward.
    forward_call (existT (fun t => list (reptype t)) tuchar [], nullval, 0, 0, 0, gv).
    { simpl. entailer!. }
    Intros q1.
    forward. forward.
    forward_call (existT (fun t => list (reptype t)) tint [], nullval, 0, 0, 0, gv).
    { simpl. entailer!. }
    Intros q2.
    rewrite !if_true by auto.
    assert_PROP (field_compatible tChunk [] p) by entailer!.
    assert (field_compatible tChunk [StructField _constants] p) by auto with field_compatible.
    unfold_data_at (data_at Ews tChunk _ p).
    rewrite (field_at_data_at Ews tChunk [StructField _constants]).
    forward_call (field_address tChunk [StructField _constants] p, vals, vcap, varr, gv).
    gather_SEP 1 2 3 4 5 6.
    replace_SEP 0 (data_at Ews tChunk (vint (Zlength bs), (vint 0, (nullval, (nullval,
                     varray_val [] 0 nullval)))) p).
    { entailer!. unfold_data_at (data_at Ews tChunk _ p).
      rewrite (field_at_data_at Ews tChunk (DOT _constants)). cancel. }
    forward_call p.
    entailer!.
  - Intros.
    assert_PROP (isptr code /\ isptr lines) as PcPl by entailer!.
    destruct PcPl as [Pc Pl].
    forward. forward.
    forward_call (existT (fun t => list (reptype t)) tuchar
       (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs)), code, cap, 0, cap, gv).
    { rewrite if_false by (destruct code; try contradiction; discriminate). simpl. cancel. }
    Intros q1. rewrite if_true by auto.
    forward. forward.
    forward_call (existT (fun t => list (reptype t)) tint
       (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap - Zlength ls)), lines, cap, 0, 4 * cap, gv).
    { rewrite if_false by (destruct lines; try contradiction; discriminate). simpl. cancel. }
    Intros q2. rewrite if_true by auto.
    assert_PROP (field_compatible tChunk [] p) by entailer!.
    assert (field_compatible tChunk [StructField _constants] p) by auto with field_compatible.
    unfold_data_at (data_at Ews tChunk _ p).
    rewrite (field_at_data_at Ews tChunk [StructField _constants]).
    forward_call (field_address tChunk [StructField _constants] p, vals, vcap, varr, gv).
    gather_SEP 1 2 3 4 5 6.
    replace_SEP 0 (data_at Ews tChunk (vint (Zlength bs), (vint cap, (code, (lines,
                     varray_val [] 0 nullval)))) p).
    { entailer!. unfold_data_at (data_at Ews tChunk _ p).
      rewrite (field_at_data_at Ews tChunk (DOT _constants)). cancel. }
    forward_call p.
    entailer!.
Qed.
Lemma body_writeChunk : semax_body Vprog Gprog f_writeChunk writeChunk_spec.
Proof.
  start_function.
  unfold chunk_val, chunk_heap. Intros.
  set (len := Zlength bs) in *.
  assert (0 <= len) by apply Zlength_nonneg.
  forward. forward.
  forward_if (EX cap' : Z, EX code' : val, EX lines' : val,
    PROP (len < cap' <= Int.max_signed)
    LOCAL (temp _chunk p; temp _byte (vint b); temp _line (vint l); gvars gv)
    SEP (mem_mgr gv;
         data_at Ews tChunk (vint len, (vint cap', (code', (lines', varray_val vals vcap varr)))) p;
         malloc_token Ews (tarray tuchar cap') code';
         data_at Ews (tarray tuchar cap') (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap' - len)) code';
         malloc_token Ews (tarray tint cap') lines';
         data_at Ews (tarray tint cap') (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap' - len)) lines';
         varray_heap vals vcap varr))%assert.
  - assert (Hc : cap = len) by lia.
    set (ncap := if zlt cap 8 then 8 else cap * 2).
    assert (Hncap : len < ncap <= 536870912) by (unfold ncap; destruct (zlt cap 8); lia).
    forward.
    forward_if (PROP () LOCAL (temp _t'1 (vint ncap); temp _oldCapacity (vint cap);
        temp _chunk p; temp _byte (vint b); temp _line (vint l); gvars gv)
      SEP (mem_mgr gv;
        data_at Ews tChunk (vint len, (vint cap, (code, (lines, varray_val vals vcap varr)))) p;
        if zeq cap 0 then !! (code = nullval /\ lines = nullval) && emp
        else (malloc_token Ews (tarray tuchar cap) code *
          data_at Ews (tarray tuchar cap)
            (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs)) code *
          malloc_token Ews (tarray tint cap) lines *
          data_at Ews (tarray tint cap)
            (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap - Zlength ls)) lines)%logic;
        varray_heap vals vcap varr)).
    + forward. entailer!. unfold ncap. rewrite if_true by lia. auto.
    + forward. entailer!. unfold ncap. rewrite if_false by lia. auto.
    + assert_PROP (is_pointer_or_null code /\ is_pointer_or_null lines) as PcPl
        by (destruct (zeq cap 0); entailer!).
      destruct PcPl as [Pc Pl].
      repeat forward.
      destruct (zeq cap 0) as [Z0|Z0].
      * Intros.
        forward_call (existT (fun t => list (reptype t)) tuchar [], nullval, 0, ncap, cap, gv).
        all: try solve [simpl; entailer! | simpl; repeat split; auto; unfold Ptrofs.max_unsigned; simpl; lia].
        Intros q1. rewrite if_false by lia. Intros.
        repeat forward.
        forward_call (existT (fun t => list (reptype t)) tint [], nullval, 0, ncap, 4 * cap, gv).
        all: try solve [simpl; entailer! | simpl; repeat split; auto; unfold Ptrofs.max_unsigned; simpl; lia].
        Intros q2. rewrite if_false by lia. Intros.
        repeat forward.
        assert (Hb0 : bs = []) by (apply Zlength_nil_inv; lia).
        assert (Hl0 : ls = []) by (apply Zlength_nil_inv; lia).
        Exists ncap q1 q2. entailer!.
      * assert_PROP (isptr code /\ isptr lines) as PcPl by entailer!.
        destruct PcPl as [Pc' Pl'].
        forward_call (existT (fun t => list (reptype t)) tuchar
           (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs)), code, cap, ncap, cap, gv).
        { rewrite if_false by (destruct code; try contradiction; discriminate). simpl. cancel. }
        all: try solve [simpl; repeat split; auto; unfold Ptrofs.max_unsigned; simpl; try lia;
                        intros; subst; contradiction].
        Intros q1. rewrite if_false by lia. Intros.
        repeat forward.
        forward_call (existT (fun t => list (reptype t)) tint
           (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap - Zlength ls)), lines, cap, ncap, 4 * cap, gv).
        { rewrite if_false by (destruct lines; try contradiction; discriminate). simpl. cancel. }
        all: try solve [simpl; repeat split; auto; unfold Ptrofs.max_unsigned; simpl; try lia;
                        intros; subst; contradiction].
        Intros q2. rewrite if_false by lia. Intros.
        repeat forward.
        Exists ncap q1 q2. entailer!.
        cbn [projT1 projT2].
        change (default_val tuchar) with Vundef. change (default_val tint) with Vundef.
        rewrite !Z.min_l by lia. autorewrite with sublist. cancel.
  - forward. Exists cap code lines. rewrite if_false by lia. entailer!. replace (Zlength ls) with (Zlength bs) by lia. cancel.
  - Intros cap' code' lines'.
    do 8 forward.
    Exists cap' code' lines'. unfold chunk_val, chunk_heap. rewrite if_false by lia.
    entailer!.
    + repeat split; try (autorewrite with sublist; lia); apply Forall_app; split; auto.
    + assert (E1 : upd_Znth (Zlength bs) (map (fun b0 : Z => Vint (Int.repr b0)) bs ++ Zrepeat Vundef (cap' - Zlength bs)) (Vint (Int.repr b))
                   = map (fun b0 : Z => Vint (Int.repr b0)) (bs ++ [b]) ++ Zrepeat Vundef (cap' - Zlength (bs ++ [b]))) by list_solve.
      assert (E2 : upd_Znth (Zlength bs) (map (fun b0 : Z => Vint (Int.repr b0)) ls ++ Zrepeat Vundef (cap' - Zlength bs)) (Vint (Int.repr l))
                   = map (fun b0 : Z => Vint (Int.repr b0)) (ls ++ [l]) ++ Zrepeat Vundef (cap' - Zlength (ls ++ [l]))) by list_solve.
      rewrite E1, E2.
      replace (Zlength (bs ++ [b])) with (Zlength bs + 1) by list_solve.
      cancel.
Qed.

(* ---------- table.c ---------- *)

Lemma body_initTable : semax_body Vprog Gprog f_initTable initTable_spec.
Proof.
  start_function.
  repeat forward. entailer!.
Qed.

Lemma body_freeTable : semax_body Vprog Gprog f_freeTable freeTable_spec.
Proof.
  start_function.
  unfold table_val, table_heap. Intros.
  assert_PROP (e = nullval -> cap = 0) as Hnull.
  { destruct (zeq cap 0). entailer!. entailer!.
    match goal with H : field_compatible _ _ e, E : e = nullval |- _ =>
      subst e; destruct H as [Hp _]; contradiction end. }
  replace_SEP 2 (if eq_dec e nullval then emp else (
     (malloc_token Ews (tarray tEntry cap) e * data_at Ews (tarray tEntry cap) es e))%logic).
  { entailer!. apply zeq_heap_eqdec. entailer!. }
  assert_PROP (is_pointer_or_null e) by (destruct (eq_dec e nullval); entailer!).
  forward. forward.
  forward_call (existT (fun t => list (reptype t)) tEntry es, e, cap, 0, (32 * cap)%Z, gv).
  { simpl. cancel. }
  { specialize (Hnull eq_refl). split; [lia|].
    simpl. apply Zlength_nil_inv. lia. }
  Intros vret. rewrite if_true by auto.
  forward_call p.
  entailer!.
Qed.

(* ---------- misc ---------- *)

Lemma body_hashString : semax_body Vprog Gprog f_hashString hashString_spec.
Proof.
  start_function.
  forward.
  forward_for_simple_bound len (EX k : Z, EX h : int,
    PROP () LOCAL (temp _hash (Vint h); temp _key key; temp _length (vint len))
    SEP (data_at sh (tarray tschar (Zlength bs)) (map Vbyte bs) key))%assert.
  - Exists (Int.repr (-2128831035)). entailer!.
  - forward. forward. forward.
    Exists (Int.mul (Int.xor h (Int.zero_ext 8 (Int.repr (Byte.signed (Znth i bs))))) (Int.repr 16777619)).
    entailer!.
  - Intros h. forward. Exists h. entailer!.
Qed.
Lemma body_isFalsey : semax_body Vprog Gprog f_isFalsey isFalsey_spec.
Proof.
  start_function.
  destruct v as [t [b [n o]]]. destruct H as (Ht & Hb & Hn & Ho).
  destruct t; try contradiction. destruct b; try contradiction.
  simpl in n, o.
  forward.
  forward_if (EX r : bool, PROP () LOCAL (temp _t'1 (Val.of_bool r); temp _value vp)
    SEP (data_at sh tValue (Vint i, (Vint i0, (n, o))) vp))%assert.
  - forward. Exists true. entailer!.
  - forward. forward_if.
    + forward. forward. forward. Exists (Int.eq i0 Int.zero). entailer!.
      destruct (Int.eq i0 Int.zero); reflexivity.
    + forward. Exists false. entailer!.
  - Intros r. forward. Exists r. entailer!. destruct r; reflexivity.
Qed.
Lemma body_clockNative : semax_body Vprog Gprog f_clockNative clockNative_spec. Proof. Admitted.
