(* Proofs of one group of a split run (ariadne/split.py). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.verif_object.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= fast_remove_localdef_temp.
Local Open Scope logic.

Lemma body_copyValue : semax_body Vprog Gprog f_copyValue copyValue_spec.
Proof.
  start_function.
  destruct v as [ty [b [n o]]]. unfold value_ok in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  destruct n; try contradiction.
  destruct ty; try contradiction. destruct b; try contradiction.
  match goal with H : tc_val tbool (Vint _) |- _ => simpl in H; destruct H as [-> | ->] end;
  (destruct al;
  [ match goal with H : true = true -> _ |- _ => destruct (H eq_refl) end; subst;
    repeat forward; entailer!
  | repeat match goal with |- context [if false then ?A else ?B] =>
        change (if false then A else B) with B end;
    Intros; repeat forward; entailer! ]).
Qed.

Lemma heap_null_cap0 : forall t cap (vs : list (reptype t)) (arr : val),
  (if zeq cap 0 then !! (arr = nullval) && emp
   else malloc_token Ews (tarray t cap) arr * data_at Ews (tarray t cap) vs arr)
  |-- !! (arr = nullval -> cap = 0).
Proof.
  intros. destruct (zeq cap 0).
  - Intros. apply prop_right. auto.
  - sep_apply data_at_local_facts. Intros. apply prop_right. intro E. subst arr.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    match goal with H : field_compatible _ _ nullval |- _ =>
      destruct H as [Hp _]; contradiction end.
Qed.

Lemma focus_upd_der {cs : compspecs} sh t n i (al : list (reptype t)) v p :
  0 <= i < n -> Zlength al = n ->
  field_compatible (tarray t n) [] p ->
  data_at sh (tarray t i) (sublist 0 i al) p *
  data_at sh t v (field_address (tarray t n) [ArraySubsc i] p) *
  data_at sh (tarray t (n - (i+1))) (sublist (i+1) n al)
    (field_address0 (tarray t n) [ArraySubsc (i+1)] p)
  |-- data_at sh (tarray t n) (upd_Znth i al v) p.
Proof. intros. rewrite focus_elem_upd; auto. Qed.

Lemma body_writeValueArray : semax_body Vprog Gprog f_writeValueArray writeValueArray_spec.
Proof.
  start_function.
  unfold varray_val, varray_heap. Intros.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : Forall value_ok vals |- _ => rename H into Hok end.
  pose proof (Zlength_nonneg vals) as Hvn.
  forward. forward.
  forward_if (EX c2 : Z, EX a2 : val,
    PROP (Zlength vals < c2 <= MAXCAP; cap <= c2)
    LOCAL (temp _array p; temp _value vp; gvars gv)
    SEP (mem_mgr gv; data_at Ews tVArr (vint c2, (vint (Zlength vals), a2)) p;
         malloc_token Ews (tarray tValue c2) a2;
         data_at Ews (tarray tValue c2) (vals ++ Zrepeat (default_val tValue) (c2 - Zlength vals)) a2;
         data_at sh tValue v vp))%assert.
  - apply prop_right; unfold MAXCAP in *; rep_lia.
  - assert (cap = Zlength vals) by lia. subst cap.
    assert_PROP (arr = nullval -> Zlength vals = 0) as Hnull.
    { destruct (zeq (Zlength vals) 0) as [Z|Z].
      - apply prop_right. auto.
      - assert_PROP (isptr arr) by entailer!. apply prop_right. intro E; subst; contradiction. }
    forward.
    forward_call (Zlength vals).
    Intros.
    set (c2 := (if Zlength vals <? 8 then 8 else 2 * Zlength vals)%Z).
    assert (Hc2 : Zlength vals < c2 <= MAXCAP).
    { subst c2. destruct (Zlength vals <? 8) eqn:E;
      [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; unfold MAXCAP in *; lia. }
    assert (Hc2' : 0 <= c2 <= 1073741824)
      by (unfold MAXCAP in Hc2; pose proof (Zlength_nonneg vals); lia).
    clearbody c2.
    assert_PROP (is_pointer_or_null arr) as Parr.
    { destruct (zeq (Zlength vals) 0); entailer!. }
    forward. forward. forward.
    replace_SEP 2 (if eq_dec arr nullval then emp else (
       (malloc_token Ews (tarray tValue (Zlength vals)) arr *
        data_at Ews (tarray tValue (Zlength vals))
          (vals ++ Zrepeat (default_val tValue) (Zlength vals - Zlength vals)) arr))%logic).
    { entailer!. apply zeq_heap_eqdec. entailer!. }
    forward_call (existT (fun t => list (reptype t)) tValue
                    (vals ++ Zrepeat (default_val tValue) (Zlength vals - Zlength vals)),
                  arr, Zlength vals, c2, (24 * Zlength vals)%Z, gv).
    { simpl. cancel. }
    { simpl. split; [rep_lia |].
      intros E. specialize (Hnull E). split; auto.
      rewrite Hnull. assert (vals = []) by (apply Zlength_nil_inv; lia). subst. reflexivity. }
    Intros q. destruct (zeq c2 0); [lia|].
    simpl projT1; simpl projT2. Intros.
    forward.
    Exists c2 q. entailer!.
    apply derives_refl'. f_equal.
    rewrite Z.sub_diag, Zrepeat_0, app_nil_r.
    rewrite (Z.min_l (Zlength vals) c2) by lia. rewrite sublist_same by lia. reflexivity.
  - forward. Exists cap arr.
    match goal with H : cap >= Int.signed _ |- _ =>
      rewrite Int.signed_repr in H by (unfold MAXCAP in *; rep_lia) end.
    destruct (zeq cap 0); [lia|].
    entailer!.
  - Intros c2 a2.
    forward. forward.
    assert_PROP (field_compatible (tarray tValue c2) [] a2) by entailer!.
    rewrite (focus_elem Ews tValue c2 (Zlength vals)
       (vals ++ Zrepeat (default_val tValue) (c2 - Zlength vals)) a2) by (auto; list_solve).
    Intros.
    forward_call (sh, field_address (tarray tValue c2) (SUB (Zlength vals)) a2, vp, v, false).
    { simpl. cancel. }
    repeat match goal with |- context [if false then ?A else ?B] =>
        change (if false then A else B) with B end.
    Intros.
    assert (Zlength vals + 1 <= Int.max_signed) by (unfold MAXCAP in *; rep_lia).
    forward. forward.
    Exists c2 a2.
    assert (Hu := focus_upd_der Ews tValue c2 (Zlength vals)
       (vals ++ Zrepeat (default_val tValue) (c2 - Zlength vals)) v a2
       ltac:(lia) ltac:(list_solve) ltac:(assumption)).
    sep_apply Hu. clear Hu.
    unfold varray_val, varray_heap.
    destruct (zeq c2 0); [lia|].
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    entailer!.
    all: try (split; [lia|]); try (apply Forall_app; split; auto); try lia.
    all: try (apply derives_refl'; f_equal; list_solve).
    split; [unfold MAXCAP in *; rep_lia | apply Forall_app; split; auto].
Qed.

Lemma grow_list : forall {A} (d : A) (xs : list A) c2,
  Zlength xs <= c2 ->
  sublist 0 (Z.min (Zlength xs) c2) (xs ++ Zrepeat d (Zlength xs - Zlength xs)) ++
  Zrepeat d (c2 - Z.min (Zlength xs) c2) = xs ++ Zrepeat d (c2 - Zlength xs).
Proof.
  intros. rewrite Z.sub_diag, Zrepeat_0, app_nil_r, (Z.min_l (Zlength xs) c2) by lia.
  rewrite sublist_same by lia. reflexivity.
Qed.

Lemma grow_list' : forall {A} (d : A) (xs : list A) n c2,
  Zlength xs = n -> n <= c2 ->
  sublist 0 (Z.min n c2) (xs ++ Zrepeat d (n - n)) ++
  Zrepeat d (c2 - Z.min n c2) = xs ++ Zrepeat d (c2 - n).
Proof. intros. subst n. apply grow_list. auto. Qed.

Lemma body_writeChunk : semax_body Vprog Gprog f_writeChunk writeChunk_spec.
Proof.
  start_function.
  unfold chunk_val, chunk_heap. Intros.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : Zlength ls = Zlength bs |- _ => rename H into Hcl end.
  pose proof (Zlength_nonneg bs) as Hbn.
  forward. forward.
  forward_if (EX c2 : Z, EX code2 : val, EX lines2 : val,
    PROP (Zlength bs < c2 <= MAXCAP; cap <= c2)
    LOCAL (temp _chunk p; temp _byte (vint b); temp _line (vint l); gvars gv)
    SEP (mem_mgr gv;
         data_at Ews tChunk (vint (Zlength bs), (vint c2, (code2, (lines2, varray_val vals vcap varr)))) p;
         malloc_token Ews (tarray tuchar c2) code2;
         data_at Ews (tarray tuchar c2)
           (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (c2 - Zlength bs)) code2;
         malloc_token Ews (tarray tint c2) lines2;
         data_at Ews (tarray tint c2)
           (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (c2 - Zlength bs)) lines2;
         varray_heap vals vcap varr))%assert.
  - apply prop_right; unfold MAXCAP in *; rep_lia.
  - assert (cap = Zlength bs) by lia. subst cap.
    rewrite Hcl.
    assert_PROP ((Zlength bs = 0 /\ code = nullval /\ lines = nullval) \/
                 (isptr code /\ isptr lines)) as Hcase.
    { destruct (zeq (Zlength bs) 0).
      - Intros. apply prop_right. left. tauto.
      - assert_PROP (isptr code /\ isptr lines) by entailer!. apply prop_right. right. tauto. }
    replace_SEP 2 ((if eq_dec code nullval then emp else
        (malloc_token Ews (tarray tuchar (Zlength bs)) code *
         data_at Ews (tarray tuchar (Zlength bs))
           (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (Zlength bs - Zlength bs)) code)) *
      (if eq_dec lines nullval then emp else
        (malloc_token Ews (tarray tint (Zlength bs)) lines *
         data_at Ews (tarray tint (Zlength bs))
           (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (Zlength bs - Zlength bs)) lines))).
    { destruct (zeq (Zlength bs) 0).
      - Intros. subst. rewrite !if_true by auto. entailer!.
      - destruct Hcase as [[? _] | [Pc Pl]]; [lia|].
        rewrite !if_false by (intro E; subst; contradiction). entailer!. }
    Intros.
    forward.
    forward_call (Zlength bs).
    Intros.
    set (c2 := (if Zlength bs <? 8 then 8 else 2 * Zlength bs)%Z).
    assert (Hc2 : Zlength bs < c2 <= MAXCAP).
    { subst c2. destruct (Zlength bs <? 8) eqn:E;
      [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; unfold MAXCAP in *; lia. }
    assert (Hc2' : 0 <= c2 <= 1073741824)
      by (unfold MAXCAP in Hc2; lia).
    clearbody c2.
    assert (is_pointer_or_null code /\ is_pointer_or_null lines) as [Pnc Pnl].
    { destruct Hcase as [[_ [E1 E2]] | [Pc Pl]].
      - rewrite E1, E2. split; simpl; auto.
      - split; [destruct code | destruct lines]; try contradiction; simpl; auto. }
    forward. forward. forward.
    forward_call (existT (fun t => list (reptype t)) tuchar
                    (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (Zlength bs - Zlength bs)),
                  code, Zlength bs, c2, (1 * Zlength bs)%Z, gv).
    { simpl. cancel. }
    { simpl. split; [rep_lia|].
      intros E. destruct Hcase as [[Z0 _] | [Pc _]]; [| subst; contradiction].
      split; [auto|]. assert (bs = []) by (apply Zlength_nil_inv; auto). subst; rewrite Z.sub_diag; reflexivity. }
    Intros q1. destruct (zeq c2 0); [lia|].
    simpl projT1; simpl projT2. Intros.
    forward. forward. forward.
    forward_call (existT (fun t => list (reptype t)) tint
                    (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (Zlength bs - Zlength bs)),
                  lines, Zlength bs, c2, (4 * Zlength bs)%Z, gv).
    { simpl. cancel. }
    { simpl. split; [rep_lia|].
      intros E. destruct Hcase as [[Z0 _] | [_ Pl]]; [| subst; contradiction].
      split; [auto|]. assert (ls = []) by (apply Zlength_nil_inv; lia). subst; rewrite Z.sub_diag; reflexivity. }
    Intros q2. destruct (zeq c2 0); [lia|].
    simpl projT1; simpl projT2. Intros.
    forward.
    Exists c2 q1 q2.
    change (default_val tuchar) with Vundef. change (default_val tint) with Vundef.
    rewrite (grow_list' _ _ (Zlength bs) c2) by (try rewrite Zlength_map; lia).
    rewrite (grow_list' _ _ (Zlength bs) c2) by (try rewrite Zlength_map; lia).
    entailer!.
  - forward. Exists cap code lines.
    match goal with H : cap >= Int.signed _ |- _ =>
      rewrite Int.signed_repr in H by (unfold MAXCAP in *; rep_lia) end.
    destruct (zeq cap 0); [lia|].
    rewrite Hcl. entailer!.
  - Intros c2 code2 lines2.
    assert (Zlength bs + 1 <= Int.max_signed) by (unfold MAXCAP in *; rep_lia).
    forward. forward. forward.
    forward. forward. forward.
    forward. forward.
    assert (Hz : Int.zero_ext 8 (Int.repr b) = Int.repr b).
    { apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia. simpl. rep_lia. }
    rewrite Hz.
    Exists c2 code2 lines2. unfold chunk_val, chunk_heap. destruct (zeq c2 0); [lia|].
    rewrite !Zlength_app, !Zlength_cons, !Zlength_nil.
    entailer!.
    all: try (repeat split; try lia; try (apply Forall_app; split; auto); unfold MAXCAP in *; rep_lia).
    rewrite Hcl.
    apply sepcon_derives; apply derives_refl'; f_equal; list_solve.
Qed.

Lemma prop_from (A B : mpred) (P : Prop) : (A |-- !! P) -> (P -> A |-- B) -> A |-- B.
Proof.
  intros H1 H2. apply derives_trans with (!! P && A).
  - apply andp_right; auto.
  - apply derives_extract_prop. auto.
Qed.

Lemma Ews_nonid : sepalg.nonidentity Ews.
Proof. apply readable_nonidentity. auto. Qed.

Lemma tObj_size : 0 < sizeof tObj.
Proof. vm_compute. reflexivity. Qed.

Lemma hdr_conflict : forall (h h' : reptype tObj) q R,
  data_at Ews tObj h q * data_at Ews tObj h' q * R |-- FF.
Proof.
  intros. sep_apply (data_at_conflict Ews tObj h h' q Ews_nonid tObj_size).
  rewrite ?FF_sepcon, ?sepcon_FF. apply derives_refl.
Qed.

(* ---------- freshness of a new header ---------- *)

Lemma open_chain_fresh : forall gv U os p q h,
  open_chain gv U os p * data_at Ews tObj h q |-- !! (~ In q (map fst os)).
Proof.
  induction os as [|[u i] os IH]; intros; simpl.
  - entailer!.
  - Intros c. destruct (Val.eq q u) as [E|E].
    + subst. eapply derives_trans; [|apply FF_left].
      sep_apply (data_at_conflict Ews tObj (vint 7, next_of u U) h u Ews_nonid tObj_size).
      rewrite ?FF_sepcon, ?sepcon_FF. apply derives_refl.
    + sep_apply (IH (head_ptr os) q h). Intros. apply prop_right. simpl.
      intros [X|X]; [congruence | contradiction].
Qed.

Lemma open_chain_nodup : forall gv U os p,
  open_chain gv U os p |-- !! NoDup (map fst os).
Proof.
  induction os as [|[u i] os IH]; intros; simpl.
  - entailer!. constructor.
  - Intros c.
    apply (prop_from _ _ (~ In u (map fst os))).
    { sep_apply (open_chain_fresh gv U os (head_ptr os) u (vint 7, next_of u U)). entailer!. }
    intros Hu.
    apply (prop_from _ _ (NoDup (map fst os))).
    { sep_apply (IH (head_ptr os)). entailer!. }
    intros Hn. entailer!. constructor; auto.
Qed.

Lemma open_chain_in : forall gv U os p,
  open_chain gv U os p |-- !! Forall (fun e => In (fst e, 7) U) os.
Proof.
  induction os as [|[u i] os IH]; intros; simpl.
  - entailer!.
  - Intros c.
    apply (prop_from _ _ (Forall (fun e => In (fst e, 7) U) os)).
    { sep_apply (IH (head_ptr os)). entailer!. }
    intros Hn. entailer!.
Qed.

Lemma objlist_fresh : forall gv U L l q h,
  objlist_l gv U L l * data_at Ews tObj h q |--
  !! (forall x k, In (x, k) l -> ~ In x L -> x <> q).
Proof.
  induction l as [|[x0 k0] l IH]; intros; simpl.
  - entailer!.
  - destruct (in_dec Val.eq x0 L) as [I|I].
    + rewrite emp_sepcon. sep_apply (IH q h). Intros. apply prop_right.
      intros x k [X|X] Hn; [inv X; contradiction | eauto].
    + destruct (Val.eq x0 q) as [E|E].
      * subst. unfold node. eapply derives_trans; [|apply FF_left].
        sep_apply (data_at_conflict Ews tObj (vint k0, head_ptr l) h q Ews_nonid tObj_size).
        rewrite ?FF_sepcon, ?sepcon_FF. apply derives_refl.
      * sep_apply (IH q h). Intros. apply prop_right.
        intros x k [X|X] Hn; [inv X; auto | eauto].
Qed.

Lemma lent_hdrs_fresh : forall hs q h,
  lent_hdrs hs * data_at Ews tObj h q |-- !! (~ In q (map fst hs)).
Proof.
  unfold lent_hdrs. induction hs as [|[x hx] hs IH]; intros; simpl.
  - entailer!.
  - destruct (Val.eq q x) as [E|E].
    + subst. eapply derives_trans; [|apply FF_left].
      sep_apply (data_at_conflict Ews tObj hx h x Ews_nonid tObj_size).
      rewrite ?FF_sepcon, ?sepcon_FF. apply derives_refl.
    + sep_apply (IH q h). Intros. apply prop_right. simpl.
      intros [X|X]; [congruence | contradiction].
Qed.

(* ---------- monotonicity ---------- *)

Lemma frame_in_mono : forall gv U U' fr j, incl U U' -> frame_in gv U fr j -> frame_in gv U' fr j.
Proof. intros gv U U' [cl [ip sl]] j H [H1 H2]. split; auto. Qed.

Lemma open_chain_mono : forall gv U U' os p, grows U U' -> NoDup (map fst U') ->
  open_chain gv U os p |-- open_chain gv U' os p.
Proof.
  induction os as [|[u i] os IH]; intros p Hg Hnd; simpl.
  - apply derives_refl.
  - Intros c. Exists c.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    rewrite (next_of_grows u U U') by (auto; apply (in_map fst) in H0; auto).
    sep_apply (IH (head_ptr os) Hg Hnd).
    entailer!.
    split; [apply (grows_incl U U' Hg); auto | eapply value_in_mono; [apply grows_incl; eauto | auto]].
Qed.

(* ---------- the VM struct's objects field, by ramification ---------- *)

Lemma vm_obj_ramif : forall (p : val) (frs : list (reptype tFrame)) (cnt : val)
    (stk : list (reptype tValue)) (sp : val) (gl st : reptype tTable) (ini ou ob : val),
  data_at Ews tVM (frs, (cnt, (stk, (sp, (gl, (st, (ini, (ou, ob)))))))) p |--
  field_at Ews tVM (DOT _objects) ob p *
  (ALL q : val, field_at Ews tVM (DOT _objects) q p -*
     data_at Ews tVM (frs, (cnt, (stk, (sp, (gl, (st, (ini, (ou, q)))))))) p).
Proof.
  intros.
  apply (prop_from _ _ (field_compatible tVM [] p)).
  { eapply derives_trans; [apply data_at_local_facts | apply prop_derives; tauto]. }
  intro Hfc.
  unfold data_at at 1.
  eapply derives_trans.
  { eapply (nested_field_ramif Ews tVM [] [StructField _objects] _ _ p).
    - apply JMeq_refl.
    - simpl app. apply field_compatible_cons. split; [|exact Hfc].
      unfold in_members. vm_compute. repeat (try (left; reflexivity); right). }
  apply sepcon_derives; [apply derives_refl|].
  apply allp_right; intro q. apply (allp_left _ q). apply (allp_left _ q).
  rewrite prop_imp by apply JMeq_refl.
  apply wand_derives; [apply derives_refl|].
  unfold data_at. apply derives_refl.
Qed.

Lemma wand_inst : forall (F G : val -> mpred) r,
  F r * (ALL q : val, F q -* G q) |-- G r.
Proof.
  intros. eapply derives_trans.
  - apply sepcon_derives; [apply derives_refl | apply (allp_left _ r); apply derives_refl].
  - rewrite sepcon_comm. apply wand_sepcon_adjoint. apply derives_refl.
Qed.

Definition vm_props (gv : globals) (U : universe) (L : list val) (js : list Z) (t : Z)
    (stk : list (reptype tValue)) (frs : list (reptype tFrame)) (ini : val)
    (os : list (val * Z)) : Prop :=
  Zlength frs = 64 /\ Zlength js <= 64 /\
  (forall a, 0 <= a < Zlength js -> frame_in gv U (Znth a frs) (Znth a js)) /\
  (forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) /\
  Forall (fun j => 0 <= j <= t) js /\
  Zlength stk = 16384 /\ Forall (value_in U) stk /\ 0 <= t <= 16384 /\
  In (ini, 6) U /\ U_ok U /\ lent_ok U L /\
  Forall (fun q => ~ In q (map fst os)) L.

Definition vm_data (gv : globals) (frs : list (reptype tFrame)) (js : list Z) (t : Z)
    (stk : list (reptype tValue)) (gl st : reptype tTable) (ini ou ob : val) : mpred :=
  data_at Ews tVM (frs, (vint (Zlength js), (stk, (stack_slot gv t, (gl, (st, (ini,
      (ou, ob)))))))) (gv _vm).

Lemma vm_state_unfold : forall gv U L js t stk,
  vm_state gv U L js t stk =
  EX frs : list (reptype tFrame), EX gl : reptype tTable, EX st : reptype tTable,
  EX ini : val, EX os : list (val * Z),
    !! vm_props gv U L js t stk frs ini os &&
    vm_data gv frs js t stk gl st ini (head_ptr os) (head_ptr U) *
     table_at U gl * table_at U st *
     open_chain gv U os (head_ptr os) *
     objlist_l gv U (L ++ map fst os) U.
Proof. intros. reflexivity. Qed.

Lemma vm_data_ramif : forall gv frs js t stk gl st ini ou (ob : val),
  vm_data gv frs js t stk gl st ini ou ob |--
  field_at Ews tVM (DOT _objects) ob (gv _vm) *
  (ALL q : val, field_at Ews tVM (DOT _objects) q (gv _vm) -*
     vm_data gv frs js t stk gl st ini ou q).
Proof. intros. unfold vm_data. apply vm_obj_ramif. Qed.

Lemma vm_data_back : forall gv frs js t stk gl st ini ou (r : val),
  field_at Ews tVM (DOT _objects) r (gv _vm) *
  (ALL q : val, field_at Ews tVM (DOT _objects) q (gv _vm) -*
     vm_data gv frs js t stk gl st ini ou q) |--
  vm_data gv frs js t stk gl st ini ou r.
Proof.
  intros. eapply derives_trans.
  - apply sepcon_derives; [apply derives_refl | apply (allp_left _ r); apply derives_refl].
  - rewrite sepcon_comm. apply wand_sepcon_adjoint. apply derives_refl.
Qed.

Lemma vm_alloc : forall gv U L js t stk q k frs gl st ini os,
  0 <= k <= 7 -> isptr q -> ~ In q L ->
  vm_props gv U L js t stk frs ini os ->
  vm_data gv frs js t stk gl st ini (head_ptr os) q *
  table_at U gl * table_at U st * open_chain gv U os (head_ptr os) *
  objlist_l gv U (L ++ map fst os) U *
  node gv ((q, k) :: U) q k (head_ptr U)
  |-- !! (~ In q (map fst U)) && vm_state gv ((q, k) :: U) L js t stk.
Proof.
  intros gv U L js t stk q k frs gl st ini os Hk Hq HqL Hp.
  apply (prop_from _ _ (~ In q (map fst os))).
  { unfold node. sep_apply (open_chain_fresh gv U os (head_ptr os) q (vint k, head_ptr U)).
    Intros. apply prop_right. auto. }
  intros Hqo.
  apply (prop_from _ _ (forall x k', In (x, k') U -> ~ In x (L ++ map fst os) -> x <> q)).
  { unfold node. sep_apply (objlist_fresh gv U (L ++ map fst os) U q (vint k, head_ptr U)).
    Intros. apply prop_right. auto. }
  intros Hqu.
  assert (Hfresh : ~ In q (map fst U)).
  { intros X. apply list_in_map_inv in X. destruct X as [[x k'] [E X]]. simpl in E. subst x.
    destruct (in_dec Val.eq q (L ++ map fst os)) as [I|I].
    - apply in_app_or in I. destruct I; contradiction.
    - exact (Hqu q k' X I eq_refl). }
  unfold vm_props in Hp.
  destruct Hp as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & [Hnd Hfa] & [HnL HfL] & H12).
  assert (Hg : grows U ((q, k) :: U)) by apply grows_cons.
  assert (Hi : incl U ((q, k) :: U)) by (apply grows_incl; auto).
  assert (Hnd' : NoDup (map fst ((q, k) :: U))) by (simpl; constructor; auto).
  apply andp_right; [apply prop_right; auto|].
  rewrite vm_state_unfold. Exists frs gl st ini os.
  rewrite (objlist_l_cons gv ((q, k) :: U) (L ++ map fst os) q k U).
  rewrite if_false by (intro I; apply in_app_or in I; destruct I; contradiction).
  sep_apply (objlist_l_mono gv U ((q, k) :: U) (L ++ map fst os) U Hi).
  sep_apply (open_chain_mono gv U ((q, k) :: U) os (head_ptr os) Hg Hnd').
  sep_apply (table_at_mono U ((q, k) :: U) gl Hi).
  sep_apply (table_at_mono U ((q, k) :: U) st Hi).
  change (head_ptr ((q, k) :: U)) with q.
  rewrite ?sepcon_andp_prop'. apply andp_right; [apply prop_right | cancel].
  unfold vm_props, U_ok, lent_ok.
  refine (conj H1 (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj _ (conj H8 (conj _
           (conj (conj Hnd' _) (conj (conj HnL _) H12))))))))))).
  - intros a Ha. eapply frame_in_mono; eauto.
  - eapply Forall_impl; [|exact H7]. intros. eapply value_in_mono; eauto.
  - apply Hi; auto.
  - constructor; try assumption. simpl. split; auto.
  - eapply Forall_impl; [|exact HfL]. intros x [k' [Hk' Hx]]. exists k'. split; auto.

Qed.


Lemma node_fold : forall gv U q k nx,
  malloc_token Ews (tarray (obj_type k) 1) q * data_at Ews tObj (vint k, nx) q *
  obj_body gv U k q |-- node gv U q k nx.
Proof. intros. unfold node. cancel. Qed.

Lemma head_ptr_pon : forall U, U_ok U -> is_pointer_or_null (head_ptr U).
Proof.
  intros U [_ Hf]. destruct U as [|[q k] U]; simpl; auto.
  inv Hf. destruct H1 as [Hq _]. simpl in Hq. destruct q; try contradiction; simpl; auto.
Qed.

Lemma vm_props_Uok : forall gv U L js t stk frs ini os,
  vm_props gv U L js t stk frs ini os -> U_ok U.
Proof. intros. unfold vm_props in H. tauto. Qed.

Lemma native_body : forall gv U r,
  field_at Ews tNative (DOT _function) (gv _clockNative) r |-- obj_body gv U 5 r.
Proof. intros. apply derives_refl. Qed.

Lemma body_newNative: semax_body Vprog Gprog f_newNative newNative_spec.
Proof.
  start_function. subst L.
  unfold vmw. rewrite vm_state_unfold. Intros frs gl st ini os.
  match goal with H : vm_props _ _ _ _ _ _ _ _ _ |- _ => rename H into Hp end.
  pose proof (head_ptr_pon U (vm_props_Uok _ _ _ _ _ _ _ _ _ Hp)) as Hh.
  sep_apply (vm_data_ramif gv frs js t stk gl st ini (head_ptr os) (head_ptr U)).
  forward_call (gv, 5, head_ptr U).
  { cancel. } Intros r.
  unfold obj_fields_.
  forward.
  forward.
  sep_apply (vm_data_back gv frs js t stk gl st ini (head_ptr os) r).
  Exists r. unfold new_post, vmw.
  sep_apply (native_body gv ((r, 5) :: U) r).
  sep_apply (node_fold gv ((r, 5) :: U) r 5 (head_ptr U)).
  sep_apply (vm_alloc gv U [] js t stk r 5 frs gl st ini os); auto.
  { lia. }
  entailer!.
Qed.

Lemma eq_der : forall P Q : mpred, P = Q -> Q |-- P.
Proof. intros. subst. apply derives_refl. Qed.

Lemma methods_back' : forall v o,
  data_at Ews tTable v (field_address tClass (DOT _methods) o) |-- field_at Ews tClass (DOT _methods) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma fields_back' : forall v o,
  data_at Ews tTable v (field_address tInstance (DOT _fields) o) |-- field_at Ews tInstance (DOT _fields) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma chunk_back' : forall v o,
  data_at Ews tChunk v (field_address tFunction (DOT _chunk) o) |-- field_at Ews tFunction (DOT _chunk) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

(* typed one-element lists: a witness whose type is syntactically
   list (reptype T) keeps forward_call from a long unification *)
Definition lst0 (h : reptype tObj) (r : reptype tValue) (m : val) : list (reptype tBound) := [(h, (r, m))].
Definition lst1 (h : reptype tObj) (n : val) (t : reptype tTable) : list (reptype tClass) := [(h, (n, t))].
Definition lst2 (h : reptype tObj) (f u n : val) : list (reptype tClosure) := [(h, (f, (u, n)))].
Definition lst3 (h : reptype tObj) (a u : val) (c : reptype tChunk) (n : val) : list (reptype tFunction) :=
  [(h, (a, (u, (c, n))))].
Definition lst4 (h : reptype tObj) (k : val) (t : reptype tTable) : list (reptype tInstance) := [(h, (k, t))].
Definition lst5 (h : reptype tObj) (f : val) : list (reptype tNative) := [(h, f)].
Definition lst6 (h : reptype tObj) (l c hs : val) : list (reptype tString) := [(h, (l, (c, hs)))].
Definition lst7 (h : reptype tObj) (l : val) (c : reptype tValue) (n : val) : list (reptype tUpvalue) :=
  [(h, (l, (c, n)))].

Ltac free_obj T v o gv Hfc :=
  forward_call (existT (fun t => list (reptype t)) T v, o, 1, 0, sizeof T, gv);
  [ assert (o <> nullval) by (intro; subst; destruct Hfc; contradiction);
    rewrite if_false by auto; cbn [projT1 projT2];
    unfold lst0, lst1, lst2, lst3, lst4, lst5, lst6, lst7; cancel | ];
  destruct (zeq 0 0); [|lia]; (let v := fresh "vret" in try Intros v); forward; entailer!.

Ltac no_default := exfalso; match goal with H : ?x <> ?x |- _ => apply H; reflexivity end.

Lemma body_freeObject: semax_body Vprog Gprog f_freeObject freeObject_spec.
Proof.
  start_function.
  assert (Hk8 : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  destruct Hk8 as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].
  - simpl obj_body. Intros r m.
    assert_PROP (field_compatible tBound [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    forward_if; try discriminate.
    + sep_apply (eq_der _ _ (blk0 (vint 0, nx) r m o Hfc)).
      free_obj constr:(tBound) constr:(lst0 (vint 0, nx) r m) o gv Hfc.
    + no_default.
  - simpl obj_body. Intros n tv. unfold meth_at. Intros cnt cap es e. subst tv.
    assert_PROP (field_compatible tClass [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    forward_if; try discriminate.
    + forward.
      rewrite (field_at_data_at Ews tClass (DOT _methods)).
      forward_call (field_address tClass (DOT _methods) o, cnt, cap, es, e, gv).
      sep_apply (methods_back' (table_val 0 0 nullval) o).
      sep_apply (eq_der _ _ (blk1 (vint 1, nx) n (table_val 0 0 nullval) o Hfc)).
      free_obj constr:(tClass) constr:(lst1 (vint 1, nx) n (table_val 0 0 nullval)) o gv Hfc.
    + no_default.
  - simpl obj_body. Intros f n ups us.
    assert_PROP (field_compatible tClosure [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    destruct (zeq n 0) as [Hn0|Hn0].
    + subst n. Intros. subst ups.
      assert (us = []) by (apply Zlength_nil_inv; auto). subst us.
      forward.
      forward_if; try discriminate.
      * forward. forward. forward.
        forward_call (existT (fun t => list (reptype t)) (tptr tUpvalue) [], nullval, 0, 0, 0, gv).
        { rewrite if_true by auto. cancel. }
        destruct (zeq 0 0); [|lia]. Intros vr.
        sep_apply (eq_der _ _ (blk2 (vint 2, nx) f (vint (Zlength (@nil val))) nullval o Hfc)).
        free_obj constr:(tClosure) constr:(lst2 (vint 2, nx) f nullval (vint (Zlength (@nil val)))) o gv Hfc.
      * no_default.
    + flatten_sepcon_in_SEP.
      assert_PROP (field_compatible (tarray (tptr tUpvalue) n) [] ups) as Hfu by entailer!.
      assert (ups <> nullval) by (intro; subst; destruct Hfu; contradiction).
      forward.
      forward_if; try discriminate.
      * forward. forward. forward.
        forward_call (existT (fun t => list (reptype t)) (tptr tUpvalue) us, ups, n, 0, (8 * n)%Z, gv).
        { rewrite if_false by auto. cancel. }
        destruct (zeq 0 0); [|lia]. Intros vr.
        sep_apply (eq_der _ _ (blk2 (vint 2, nx) f (vint n) ups o Hfc)).
        free_obj constr:(tClosure) constr:(lst2 (vint 2, nx) f ups (vint n)) o gv Hfc.
      * no_default.
  - simpl obj_body. Intros ar uc nm bs ls cap code lines. Intros vals vcap varr.
    unfold fun_body. Intros.
    assert_PROP (field_compatible tFunction [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    forward_if; try discriminate.
    + forward.
      rewrite (field_at_data_at Ews tFunction (DOT _chunk)).
      forward_call (field_address tFunction (DOT _chunk) o, bs, ls, cap, code, lines, vals, vcap, varr, gv).
      sep_apply (chunk_back' (chunk_val [] [] 0 nullval nullval [] 0 nullval) o).
      sep_apply (eq_der _ _ (blk3 (vint 3, nx) (vint ar) (vint uc) nm (chunk_val [] [] 0 nullval nullval [] 0 nullval) o Hfc)).
      free_obj constr:(tFunction) constr:(lst3 (vint 3, nx) (vint ar) (vint uc) (chunk_val [] [] 0 nullval nullval [] 0 nullval) nm) o gv Hfc.
    + no_default.
  - simpl obj_body. Intros kl tv. unfold table_at. Intros cnt cap es e. subst tv.
    assert_PROP (field_compatible tInstance [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    forward_if; try discriminate.
    + forward.
      rewrite (field_at_data_at Ews tInstance (DOT _fields)).
      forward_call (field_address tInstance (DOT _fields) o, cnt, cap, es, e, gv).
      sep_apply (fields_back' (table_val 0 0 nullval) o).
      sep_apply (eq_der _ _ (blk4 (vint 4, nx) kl (table_val 0 0 nullval) o Hfc)).
      free_obj constr:(tInstance) constr:(lst4 (vint 4, nx) kl (table_val 0 0 nullval)) o gv Hfc.
    + no_default.
  - simpl obj_body.
    assert_PROP (field_compatible tNative [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    forward_if; try discriminate.
    + sep_apply (eq_der _ _ (blk5 (vint 5, nx) (gv _clockNative) o Hfc)).
      free_obj constr:(tNative) constr:(lst5 (vint 5, nx) (gv _clockNative)) o gv Hfc.
    + no_default.
  - simpl obj_body. Intros s cp h.
    assert_PROP (field_compatible tString [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    forward_if; try discriminate.
    + forward. forward. forward.
      assert_PROP (field_compatible (tarray tschar (Zlength s + 1)) [] cp) as Hfu by entailer!.
      assert (cp <> nullval) by (intro; subst; destruct Hfu; contradiction).
      forward_call (existT (fun t => list (reptype t)) tschar (map Vbyte (s ++ [Byte.zero])), cp, Zlength s + 1, 0, Zlength s + 1, gv).
      { rewrite if_false by auto. cancel. }
      destruct (zeq 0 0); [|lia]. Intros vr.
      sep_apply (eq_der _ _ (blk6 (vint 6, nx) (vint (Zlength s)) cp (Vint h) o Hfc)).
      free_obj constr:(tString) constr:(lst6 (vint 6, nx) (vint (Zlength s)) cp (Vint h)) o gv Hfc.
    + no_default.
  - simpl obj_body. Intros loc c nx'.
    assert_PROP (field_compatible tUpvalue [] o) as Hfc by (entailer!; eapply fc_base; eauto).
    forward.
    forward_if; try discriminate.
    + sep_apply (eq_der _ _ (blk7 (vint 7, nx) loc c nx' o Hfc)).
      free_obj constr:(tUpvalue) constr:(lst7 (vint 7, nx) loc c nx') o gv Hfc.
    + no_default.
Qed.

Lemma fa_methods' : forall q,
  field_at_ Ews tClass (DOT _methods) q |-- data_at_ Ews tTable (field_address tClass (DOT _methods) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma methods_back'' : forall v o,
  data_at Ews tTable v (field_address tClass (DOT _methods) o) |-- field_at Ews tClass (DOT _methods) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma fa_fields' : forall q,
  field_at_ Ews tInstance (DOT _fields) q |-- data_at_ Ews tTable (field_address tInstance (DOT _fields) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma fields_back'' : forall v o,
  data_at Ews tTable v (field_address tInstance (DOT _fields) o) |-- field_at Ews tInstance (DOT _fields) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma fa_closed' : forall q,
  field_at_ Ews tUpvalue (DOT _closed) q |-- data_at_ Ews tValue (field_address tUpvalue (DOT _closed) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma closed_back' : forall v o,
  data_at Ews tValue v (field_address tUpvalue (DOT _closed) o) |-- field_at Ews tUpvalue (DOT _closed) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma fa_chunk' : forall q,
  field_at_ Ews tFunction (DOT _chunk) q |-- data_at_ Ews tChunk (field_address tFunction (DOT _chunk) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.
Lemma chunk_back'' : forall v o,
  data_at Ews tChunk v (field_address tFunction (DOT _chunk) o) |-- field_at Ews tFunction (DOT _chunk) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma table_at_empty : forall U, emp |-- table_at U (table_val 0 0 nullval).
Proof.
  intros. unfold table_at. Exists 0 0 (@nil (reptype tEntry)) nullval.
  unfold table_heap, table_in. rewrite if_true by auto.
  entailer!.
Qed.

Lemma meth_at_empty : forall U, emp |-- meth_at U (table_val 0 0 nullval).
Proof.
  intros. unfold meth_at. Exists 0 0 (@nil (reptype tEntry)) nullval.
  unfold table_heap, table_in. rewrite if_true by auto.
  entailer!.
  all: repeat split; try rep_lia; try constructor.
Qed.

Lemma class_body : forall gv U n r, In (n, 6) U ->
  field_at Ews tClass (DOT _name) n r *
  field_at Ews tClass (DOT _methods) (table_val 0 0 nullval) r |-- obj_body gv U 1 r.
Proof.
  intros. unfold obj_body. Exists n (table_val 0 0 nullval).
  sep_apply (meth_at_empty U). entailer!.
Qed.

Lemma inst_body : forall gv U kl r, In (kl, 1) U ->
  field_at Ews tInstance (DOT _klass) kl r *
  field_at Ews tInstance (DOT _fields) (table_val 0 0 nullval) r |-- obj_body gv U 4 r.
Proof.
  intros. unfold obj_body. Exists kl (table_val 0 0 nullval).
  sep_apply (table_at_empty U). entailer!.
Qed.

Lemma upv_body : forall gv U r k f, 0 <= k < 16384 ->
  field_at Ews tUpvalue (DOT _location) (stack_slot gv k) r *
  field_at Ews tUpvalue (DOT _closed) (vint 1, (Val.of_bool false, (Vfloat f, nullval))) r *
  field_at Ews tUpvalue (DOT _next) nullval r |-- obj_body gv U 7 r.
Proof.
  intros. unfold obj_body.
  Exists (stack_slot gv k) (vint 1, (Val.of_bool false, (Vfloat f, nullval))) nullval.
  entailer!.
  split; [| right; exists k; auto].
  unfold value_in. split; [exists 1; split; auto; lia|].
  simpl. repeat split; auto. intro X. inv X.
Qed.

Lemma fun_body_new : forall gv U r,
  field_at Ews tFunction (DOT _arity) (vint 0) r *
  field_at Ews tFunction (DOT _upvalueCount) (vint 0) r *
  field_at Ews tFunction (DOT _name) nullval r *
  field_at Ews tFunction (DOT _chunk) (chunk_val [] [] 0 nullval nullval [] 0 nullval) r
  |-- obj_body gv U 3 r.
Proof.
  intros. unfold obj_body.
  Exists 0 0 nullval (@nil Z) (@nil Z) 0 nullval nullval.
  Exists (@nil (reptype tValue)) 0 nullval.
  unfold fun_body, chunk_heap, varray_heap. rewrite !if_true by auto.
  entailer!. split; [left; auto | rewrite !Zlength_nil; rep_lia].
Qed.

Ltac vm_open :=
  unfold vmw; rewrite vm_state_unfold;
  Intros frs gl st ini os;
  match goal with H : vm_props _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof (head_ptr_pon _ (vm_props_Uok _ _ _ _ _ _ _ _ _ H)) as Hh end;
  match goal with |- context [vm_data ?g ?f ?j ?t ?s ?a ?b ?c ?d ?e] =>
    sep_apply (vm_data_ramif g f j t s a b c d e) end.

Lemma body_newClass : semax_body Vprog Gprog f_newClass newClass_spec.
Proof.
  start_function. subst L. vm_open.
  forward_call (gv, 1, head_ptr U).
  { cancel. } Intros r.
  unfold obj_fields_. repeat flatten_sepcon_in_SEP.
  forward.
  assert_PROP (field_compatible tClass (DOT _methods) r) by entailer!. sep_apply (fa_methods' r).
  forward_call (field_address tClass (DOT _methods) r).
  sep_apply (methods_back'' (table_val 0 0 nullval) r).
  forward.
  sep_apply (vm_data_back gv frs js t stk gl st ini (head_ptr os) r).
  Exists r. unfold new_post, vmw.
  sep_apply (class_body gv ((r, 1) :: U) n r); [right; auto|].
  sep_apply (node_fold gv ((r, 1) :: U) r 1 (head_ptr U)).
  sep_apply (vm_alloc gv U [] js t stk r 1 frs gl st ini os); auto.
  { lia. }
  entailer!.
Qed.

Lemma body_newInstance : semax_body Vprog Gprog f_newInstance newInstance_spec.
Proof.
  start_function. subst L. vm_open.
  forward_call (gv, 4, head_ptr U).
  { cancel. } Intros r.
  unfold obj_fields_. repeat flatten_sepcon_in_SEP.
  forward.
  assert_PROP (field_compatible tInstance (DOT _fields) r) by entailer!. sep_apply (fa_fields' r).
  forward_call (field_address tInstance (DOT _fields) r).
  sep_apply (fields_back'' (table_val 0 0 nullval) r).
  forward.
  sep_apply (vm_data_back gv frs js t stk gl st ini (head_ptr os) r).
  Exists r. unfold new_post, vmw.
  sep_apply (inst_body gv ((r, 4) :: U) kl r); [right; auto|].
  sep_apply (node_fold gv ((r, 4) :: U) r 4 (head_ptr U)).
  sep_apply (vm_alloc gv U [] js t stk r 4 frs gl st ini os); auto.
  { lia. }
  entailer!.
Qed.

(* a new header q is not an object of U *)
Lemma vm_hdr_fresh : forall gv U os q h,
  open_chain gv U os (head_ptr os) * objlist_l gv U ([] ++ map fst os) U *
  data_at Ews tObj h q |-- !! (~ In q (map fst U)).
Proof.
  intros.
  apply (prop_from _ _ (~ In q (map fst os))).
  { sep_apply (open_chain_fresh gv U os (head_ptr os) q h). Intros. apply prop_right. auto. }
  intros Hqo.
  apply (prop_from _ _ (forall x k, In (x, k) U -> ~ In x ([] ++ map fst os) -> x <> q)).
  { sep_apply (objlist_fresh gv U ([] ++ map fst os) U q h). Intros. apply prop_right. auto. }
  intros Hqu. apply prop_right. intros X.
  apply list_in_map_inv in X. destruct X as [[x k'] [E X]]. simpl in E. subst x.
  destruct (in_dec Val.eq q (map fst os)) as [I|I];
    [exact (Hqo I) | exact (Hqu q k' X I eq_refl)].
Qed.

Lemma vm_state_os_unfold : forall gv U L js t stk os,
  vm_state_os gv U L js t stk os =
  EX frs : list (reptype tFrame), EX gl : reptype tTable, EX st : reptype tTable,
  EX ini : val,
    !! vm_props gv U L js t stk frs ini os &&
    vm_data gv frs js t stk gl st ini (head_ptr os) (head_ptr U) *
     table_at U gl * table_at U st *
     open_chain gv U os (head_ptr os) *
     objlist_l gv U (L ++ map fst os) U.
Proof. intros. reflexivity. Qed.

(* the new upvalue q at the head of the list, lent out (L = [q]) *)
Lemma vm_lend : forall gv U js t stk q frs gl st ini os,
  isptr q -> ~ In q (map fst U) ->
  vm_props gv U [] js t stk frs ini os ->
  vm_data gv frs js t stk gl st ini (head_ptr os) q *
  table_at U gl * table_at U st * open_chain gv U os (head_ptr os) *
  objlist_l gv U ([] ++ map fst os) U
  |-- vm_state_os gv ((q, 7) :: U) [q] js t stk os.
Proof.
  intros gv U js t stk q frs gl st ini os Hq Hfresh Hp.
  apply (prop_from _ _ (Forall (fun e => In (fst e, 7) U) os)).
  { sep_apply (open_chain_in gv U os (head_ptr os)). Intros. apply prop_right. auto. }
  intros Hos.
  assert (Hqo : ~ In q (map fst os)).
  { intros X. apply list_in_map_inv in X. destruct X as [[x i] [E X]]. simpl in E. subst x.
    pose proof (proj1 (Forall_forall _ _) Hos _ X) as H. simpl in H.
    apply Hfresh. apply (in_map fst) in H. exact H. }
  unfold vm_props in Hp.
  destruct Hp as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & [Hnd Hfa] & _ & _).
  assert (Hg : grows U ((q, 7) :: U)) by apply grows_cons.
  assert (Hi : incl U ((q, 7) :: U)) by (apply grows_incl; auto).
  assert (Hnd' : NoDup (map fst ((q, 7) :: U))) by (simpl; constructor; auto).
  rewrite vm_state_os_unfold. Exists frs gl st ini.
  rewrite (objlist_l_cons gv ((q, 7) :: U) ([q] ++ map fst os) q 7 U).
  rewrite if_true by (left; reflexivity).
  change ([q] ++ map fst os) with (q :: map fst os).
  rewrite (objlist_l_notin gv ((q, 7) :: U) (map fst os) U q Hfresh).
  change ([] ++ map fst os) with (map fst os).
  sep_apply (objlist_l_mono gv U ((q, 7) :: U) (map fst os) U Hi).
  sep_apply (open_chain_mono gv U ((q, 7) :: U) os (head_ptr os) Hg Hnd').
  sep_apply (table_at_mono U ((q, 7) :: U) gl Hi).
  sep_apply (table_at_mono U ((q, 7) :: U) st Hi).
  change (head_ptr ((q, 7) :: U)) with q.
  rewrite emp_sepcon.
  rewrite ?sepcon_andp_prop'. apply andp_right; [apply prop_right | cancel].
  unfold vm_props, U_ok, lent_ok.
  refine (conj H1 (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj _ (conj H8 (conj _
           (conj (conj Hnd' _) (conj (conj _ _) _))))))))))).
  - intros a Ha. eapply frame_in_mono; eauto.
  - eapply Forall_impl; [|exact H7]. intros. eapply value_in_mono; eauto.
  - apply Hi; auto.
  - constructor; try assumption. simpl. split; auto. lia.
  - constructor; [intro X; inv X | constructor].
  - constructor; [exists 7; split; [lia | left; reflexivity] | constructor].
  - constructor; auto.
Qed.

(* a new header q, not one of the lent L, is not an object of U *)
Lemma vm_hdr_fresh_L : forall gv U L os q h, ~ In q L ->
  open_chain gv U os (head_ptr os) * objlist_l gv U (L ++ map fst os) U *
  data_at Ews tObj h q |-- !! (~ In q (map fst U)).
Proof.
  intros gv U L os q h HqL.
  apply (prop_from _ _ (~ In q (map fst os))).
  { sep_apply (open_chain_fresh gv U os (head_ptr os) q h). Intros. apply prop_right. auto. }
  intros Hqo.
  apply (prop_from _ _ (forall x k, In (x, k) U -> ~ In x (L ++ map fst os) -> x <> q)).
  { sep_apply (objlist_fresh gv U (L ++ map fst os) U q h). Intros. apply prop_right. auto. }
  intros Hqu. apply prop_right. intros X.
  apply list_in_map_inv in X. destruct X as [[x k'] [E X]]. simpl in E. subst x.
  destruct (in_dec Val.eq q (L ++ map fst os)) as [I|I].
  - apply in_app_or in I. destruct I; contradiction.
  - exact (Hqu q k' X I eq_refl).
Qed.

(* the new upvalue q at the head of the list, lent out with L *)
Lemma vm_lend_L : forall gv U L js t stk q frs gl st ini os,
  isptr q -> ~ In q (map fst U) -> ~ In q L ->
  vm_props gv U L js t stk frs ini os ->
  vm_data gv frs js t stk gl st ini (head_ptr os) q *
  table_at U gl * table_at U st * open_chain gv U os (head_ptr os) *
  objlist_l gv U (L ++ map fst os) U
  |-- vm_state_os gv ((q, 7) :: U) (q :: L) js t stk os.
Proof.
  intros gv U L js t stk q frs gl st ini os Hq Hfresh HqL Hp.
  apply (prop_from _ _ (Forall (fun e => In (fst e, 7) U) os)).
  { sep_apply (open_chain_in gv U os (head_ptr os)). Intros. apply prop_right. auto. }
  intros Hos.
  assert (Hqo : ~ In q (map fst os)).
  { intros X. apply list_in_map_inv in X. destruct X as [[x i] [E X]]. simpl in E. subst x.
    pose proof (proj1 (Forall_forall _ _) Hos _ X) as H. simpl in H.
    apply Hfresh. apply (in_map fst) in H. exact H. }
  unfold vm_props in Hp.
  destruct Hp as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & [Hnd Hfa] & [HnL HfL] & H12).
  assert (Hg : grows U ((q, 7) :: U)) by apply grows_cons.
  assert (Hi : incl U ((q, 7) :: U)) by (apply grows_incl; auto).
  assert (Hnd' : NoDup (map fst ((q, 7) :: U))) by (simpl; constructor; auto).
  rewrite vm_state_os_unfold. Exists frs gl st ini.
  change ((q :: L) ++ map fst os) with (q :: (L ++ map fst os)).
  rewrite (objlist_l_cons gv ((q, 7) :: U) (q :: L ++ map fst os) q 7 U).
  rewrite if_true by (left; reflexivity).
  rewrite (objlist_l_notin gv ((q, 7) :: U) (L ++ map fst os) U q Hfresh).
  sep_apply (objlist_l_mono gv U ((q, 7) :: U) (L ++ map fst os) U Hi).
  sep_apply (open_chain_mono gv U ((q, 7) :: U) os (head_ptr os) Hg Hnd').
  sep_apply (table_at_mono U ((q, 7) :: U) gl Hi).
  sep_apply (table_at_mono U ((q, 7) :: U) st Hi).
  change (head_ptr ((q, 7) :: U)) with q.
  rewrite emp_sepcon.
  rewrite ?sepcon_andp_prop'. apply andp_right; [apply prop_right | cancel].
  unfold vm_props, U_ok, lent_ok.
  refine (conj H1 (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj _ (conj H8 (conj _
           (conj (conj Hnd' _) (conj (conj _ _) _))))))))))).
  - intros a Ha. eapply frame_in_mono; eauto.
  - eapply Forall_impl; [|exact H7]. intros. eapply value_in_mono; eauto.
  - apply Hi; auto.
  - constructor; try assumption. simpl. split; auto. lia.
  - constructor; auto.
  - constructor; [exists 7; split; [lia | left; reflexivity]|].
    eapply Forall_impl; [|exact HfL]. intros x [k' [Hk' Hx]]. exists k'. split; [auto | right; auto].
  - constructor; auto.
Qed.

Lemma body_newUpvalue : semax_body Vprog Gprog f_newUpvalue newUpvalue_spec.
Proof.
  start_function.
  rewrite vm_state_os_unfold. Intros frs gl st ini.
  match goal with H : vm_props _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof (head_ptr_pon _ (vm_props_Uok _ _ _ _ _ _ _ _ _ H)) as Hh end.
  sep_apply (vm_data_ramif gv frs js t stk gl st ini (head_ptr os) (head_ptr U)).
  forward_call (gv, 7, head_ptr U).
  { cancel. } Intros r.
  unfold obj_fields_. repeat flatten_sepcon_in_SEP.
  assert_PROP (~ In r (map fst hs)) as Hrh
    by (sep_apply (lent_hdrs_fresh hs r (vint 7, head_ptr U)); entailer!).
  assert (HrL : ~ In r L) by auto.
  assert_PROP (~ In r (map fst U)) as Hfr.
  { sep_apply (vm_hdr_fresh_L gv U L os r (vint 7, head_ptr U) HrL). entailer!. }
  assert_PROP (field_compatible tUpvalue (DOT _closed) r) by entailer!. sep_apply (fa_closed' r).
  forward_call (field_address tUpvalue (DOT _closed) r, 1, false, Float.zero, nullval).
  sep_apply (closed_back' (vint 1, (Val.of_bool false, (Vfloat Float.zero, nullval))) r).
  forward.
  forward.
  forward.
  sep_apply (vm_data_back gv frs js t stk gl st ini (head_ptr os) r).
  Exists r (vint 1, (Val.of_bool false, (Vfloat Float.zero, nullval))).
  sep_apply (vm_lend_L gv U L js t stk r frs gl st ini os); auto.
  entailer!.
  unfold value_in. split; [exists 1; split; auto; lia|].
  simpl. repeat split; auto. intro X. inv X.
Qed.

Lemma vm_stack_ramif : forall (p : val) (frs : list (reptype tFrame)) (cnt : val)
    (stk : list (reptype tValue)) (sp : val) (gl st : reptype tTable) (ini ou ob : val),
  data_at Ews tVM (frs, (cnt, (stk, (sp, (gl, (st, (ini, (ou, ob)))))))) p |--
  field_at Ews tVM (DOT _stack) stk p *
  (field_at Ews tVM (DOT _stack) stk p -*
     data_at Ews tVM (frs, (cnt, (stk, (sp, (gl, (st, (ini, (ou, ob)))))))) p).
Proof.
  intros.
  apply (prop_from _ _ (field_compatible tVM [] p)).
  { eapply derives_trans; [apply data_at_local_facts | apply prop_derives; tauto]. }
  intro Hfc.
  unfold data_at at 1.
  eapply derives_trans.
  { eapply (nested_field_ramif Ews tVM [] [StructField _stack] _ _ p).
    - apply JMeq_refl.
    - simpl app. apply field_compatible_cons. split; [|exact Hfc].
      unfold in_members. vm_compute. repeat (try (left; reflexivity); right). }
  apply sepcon_derives; [apply derives_refl|].
  apply (allp_left _ stk). apply (allp_left _ stk).
  rewrite prop_imp by apply JMeq_refl.
  apply wand_derives; [apply derives_refl|].
  unfold data_at. apply derives_refl.
Qed.

Lemma ramif_focus : forall (W A B C : mpred),
  (A * B * C) * (A * B * C -* W) |-- B * (B -* W).
Proof.
  intros.
  apply derives_trans with (B * ((A * C) * (A * B * C -* W))).
  - cancel.
  - apply sepcon_derives; [apply derives_refl|].
    rewrite <- wand_sepcon_adjoint.
    apply derives_trans with ((A * B * C) * (A * B * C -* W)).
    + cancel.
    + apply modus_ponens_wand.
Qed.

Lemma vm_slot_focus: forall gv frs js t stk gl st ini ou (ob : val) k,
  0 <= k < 16384 -> Zlength stk = 16384 ->
  vm_data gv frs js t stk gl st ini ou ob |--
  data_at Ews tValue (Znth k stk) (stack_slot gv k) *
  (data_at Ews tValue (Znth k stk) (stack_slot gv k) -* vm_data gv frs js t stk gl st ini ou ob).
Proof.
  intros gv frs js t stk gl st ini ou ob k Hk Hl.
  unfold vm_data.
  sep_apply vm_stack_ramif.
  rewrite field_at_data_at.
  set (q := field_address tVM (DOT _stack) (gv _vm)).
  change (nested_field_type tVM (DOT _stack)) with (tarray tValue 16384).
  apply (prop_from _ _ (field_compatible (tarray tValue 16384) [] q)).
  { sep_apply (data_at_local_facts Ews (tarray tValue 16384) stk q). Intros. apply prop_right. tauto. }
  intro Hfc.
  assert (Hs : field_address (tarray tValue 16384) [ArraySubsc k] q = stack_slot gv k).
  { rewrite field_address_offset by auto with field_compatible. unfold stack_slot. fold q.
    simpl. f_equal. }
  rewrite (focus_elem Ews tValue 16384 k stk q Hk Hl Hfc). rewrite Hs.
  apply ramif_focus.
Qed.

Lemma value_in_ok : forall U v, value_in U v -> value_ok v.
Proof.
  intros U [ty [b [n o]]] [[z [E Hz]] [Hb [Hn [Ho _]]]]. subst ty.
  unfold value_ok. repeat split; auto.
  all: simpl; rewrite Int.signed_repr by rep_lia; rep_lia.
Qed.

Lemma fa_receiver' : forall q,
  field_at_ Ews tBound (DOT _receiver) q |-- data_at_ Ews tValue (field_address tBound (DOT _receiver) q).
Proof. intros. unfold field_at_. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma receiver_back' : forall v o,
  data_at Ews tValue v (field_address tBound (DOT _receiver) o) |-- field_at Ews tBound (DOT _receiver) v o.
Proof. intros. rewrite field_at_data_at. apply derives_refl. Qed.

Lemma bound_body : forall gv U v m q, value_in U v -> In (m, 2) U ->
  field_at Ews tBound (DOT _receiver) v q * field_at Ews tBound (DOT _method) m q
  |-- obj_body gv U 0 q.
Proof. intros. unfold obj_body. Exists v m. entailer!. Qed.

Lemma body_newBoundMethod : semax_body Vprog Gprog f_newBoundMethod newBoundMethod_spec.
Proof.
  start_function. subst L. vm_open.
  match goal with H : vm_props _ _ _ _ _ _ _ _ _ |- _ => rename H into Hp end.
  pose proof Hp as Hp'. unfold vm_props in Hp'.
  destruct Hp' as (_ & _ & _ & _ & _ & Hstk & Hvin & _).
  forward_call (gv, 0, head_ptr U).
  { cancel. } Intros q.
  sep_apply (vm_data_back gv frs js t stk gl st ini (head_ptr os) q).
  unfold obj_fields_. repeat flatten_sepcon_in_SEP.
  assert_PROP (field_compatible tBound (DOT _receiver) q) by entailer!.
  sep_apply (fa_receiver' q).
  assert (Hok : value_ok v) by (eapply value_in_ok; eauto).
  destruct src as [k|]; unfold val_arg; Intros.
    subst r v. match goal with H : 0 <= k < 16384 |- _ => rename H into Hk end.
    sep_apply (vm_slot_focus gv frs js t stk gl st ini (head_ptr os) q k Hk Hstk).
    forward_call (Ews, field_address tBound (DOT _receiver) q, stack_slot gv k, Znth k stk, false).
    all: try (simpl; cancel).
    sep_apply (modus_ponens_wand (data_at Ews tValue (Znth k stk) (stack_slot gv k))
                 (vm_data gv frs js t stk gl st ini (head_ptr os) q)).
    sep_apply (receiver_back' (Znth k stk) q).
    forward. forward.
    Exists q. unfold new_post, vmw.
    sep_apply (bound_body gv ((q, 0) :: U) (Znth k stk) m q); [eapply value_in_mono; [apply grows_incl, grows_cons | auto] | right; auto |].
    sep_apply (node_fold gv ((q, 0) :: U) q 0 (head_ptr U)).
    sep_apply (vm_alloc gv U [] js t stk q 0 frs gl st ini os); auto.
    { lia. }
    entailer!. unfold val_arg. entailer!.
  - forward_call (sh, field_address tBound (DOT _receiver) q, r, v, false).
    all: try (simpl; cancel).
    sep_apply (receiver_back' v q).
    forward. forward.
    Exists q. unfold new_post, vmw.
    sep_apply (bound_body gv ((q, 0) :: U) v m q); [eapply value_in_mono; [apply grows_incl, grows_cons | auto] | right; auto |].
    sep_apply (node_fold gv ((q, 0) :: U) q 0 (head_ptr U)).
    sep_apply (vm_alloc gv U [] js t stk q 0 frs gl st ini os); auto.
    { lia. }
    entailer!.
Qed.

Definition ups_heap (n : Z) (ups : val) (i : Z) : mpred :=
  if zeq n 0 then emp
  else malloc_token Ews (tarray (tptr tUpvalue) n) ups *
       data_at Ews (tarray (tptr tUpvalue) n) (Zrepeat nullval i ++ Zrepeat Vundef (n - i)) ups.

Lemma Forall_null_or_Zrepeat : forall U n, Forall (null_or U 7) (Zrepeat nullval n).
Proof.
  intros. apply Forall_forall. intros x Hx. unfold Zrepeat in Hx.
  apply repeat_spec in Hx. subst. left. auto.
Qed.

Lemma closure_body : forall gv U f n ups q, In (f, 3) U -> 0 <= n <= 256 ->
  (n = 0 -> ups = nullval) ->
  field_at Ews tClosure (DOT _function) f q *
  field_at Ews tClosure (DOT _upvalueCount) (vint n) q *
  field_at Ews tClosure (DOT _upvalues) ups q * spacer Ews 36 40 q *
  ups_heap n ups n
  |-- obj_body gv U 2 q.
Proof.
  intros gv U f n ups q Hf Hn Hz. unfold obj_body, ups_heap.
  Exists f n ups (Zrepeat nullval n).
  replace (n - n) with 0 by lia. rewrite Zrepeat_0, app_nil_r.
  destruct (zeq n 0).
  - rewrite Hz by auto. entailer!. all: try split; try (rewrite Zlength_Zrepeat; lia); try apply Forall_null_or_Zrepeat.
  - entailer!. all: try split; try (rewrite Zlength_Zrepeat; lia); try apply Forall_null_or_Zrepeat.
Qed.

Lemma body_newClosure : semax_body Vprog Gprog f_newClosure newClosure_spec.
Proof.
  start_function.
  unfold vmw. repeat flatten_sepcon_in_SEP.
  forward.
  forward_call (existT (fun t => list (reptype t)) (tptr tUpvalue) [], nullval, 0, n, 0, gv).
  all: try (rewrite if_true by auto; cancel).
  all: try (simpl; rep_lia).
  Intros ups.
  match goal with H : (if zeq n 0 then _ else _) |- _ => rename H into Hups end.
  assert (Hz : n = 0 -> ups = nullval).
  { intros E. subst n. rewrite if_true in Hups by auto. auto. }
  forward.
  forward.
  forward_loop
    (EX i : Z,
     PROP (0 <= i <= n)
     LOCAL (temp _i (vint i); temp _upvalues ups; temp _function__1 f; gvars gv)
     SEP (mem_mgr gv; ups_heap n ups i;
          vm_state gv U L js t stk; lits gv; stdio gv;
          field_at sh tFunction (DOT _upvalueCount) (vint n) f; lent_hdrs hs))%assert
  continue:
    (EX i : Z,
     PROP (0 <= i < n)
     LOCAL (temp _i (vint i); temp _upvalues ups; temp _function__1 f; gvars gv)
     SEP (mem_mgr gv; ups_heap n ups (i + 1);
          vm_state gv U L js t stk; lits gv; stdio gv;
          field_at sh tFunction (DOT _upvalueCount) (vint n) f; lent_hdrs hs))%assert
  break:
    (PROP ()
     LOCAL (temp _upvalues ups; temp _function__1 f; gvars gv)
     SEP (mem_mgr gv; ups_heap n ups n;
          vm_state gv U L js t stk; lits gv; stdio gv;
          field_at sh tFunction (DOT _upvalueCount) (vint n) f; lent_hdrs hs)).
  { Exists 0. unfold ups_heap. simpl projT1. simpl projT2.
    destruct (zeq n 0).
    - entailer!.
    - replace (Z.min 0 n) with 0 by lia. entailer!. }
  { Intros i. forward. forward_if.
    - unfold ups_heap. rewrite if_false by lia. flatten_sepcon_in_SEP.
      forward.
      Exists i. unfold ups_heap. rewrite if_false by lia. entailer!.
      apply derives_refl'. f_equal. list_solve.
    - forward. replace i with n by lia. entailer!. }
  { Intros i. forward. Exists (i + 1). entailer!. }
  rewrite vm_state_unfold. Intros frs gl st ini os.
  match goal with H : vm_props _ _ _ _ _ _ _ _ _ |- _ => rename H into Hp end.
  pose proof (head_ptr_pon _ (vm_props_Uok _ _ _ _ _ _ _ _ _ Hp)) as Hh.
  sep_apply (vm_data_ramif gv frs js t stk gl st ini (head_ptr os) (head_ptr U)).
  forward_call (gv, 2, head_ptr U).
  { cancel. } Intros q.
  sep_apply (vm_data_back gv frs js t stk gl st ini (head_ptr os) q).
  assert_PROP (~ In q (map fst hs)) as Hqh
    by (sep_apply (lent_hdrs_fresh hs q (vint 2, head_ptr U)); entailer!).
  assert (HqL : ~ In q L) by auto.
  unfold obj_fields_. repeat flatten_sepcon_in_SEP.
  forward. forward. forward. forward. forward.
  Exists q. unfold new_post, vmw.
  sep_apply (closure_body gv ((q, 2) :: U) f n ups q (in_cons (q, 2) (f, 3) U H) H0 Hz).
  sep_apply (node_fold gv ((q, 2) :: U) q 2 (head_ptr U)).
  sep_apply (vm_alloc gv U L js t stk q 2 frs gl st ini os); auto.
  { lia. }
  entailer!.
Qed.

Lemma objlist_head_valid : forall gv U l,
  objlist_l gv U [] l |-- valid_pointer (head_ptr l).
Proof.
  intros. destruct l as [|[q k] l]; simpl.
  - apply valid_pointer_null.
  - apply sepcon_valid_pointer1. apply node_valid.
Qed.

Lemma head_pon : forall l : list (val * Z),
  Forall (fun e : val * Z => isptr (fst e) /\ 0 <= snd e <= 7) l -> is_pointer_or_null (head_ptr l).
Proof.
  intros [|[q k] l] Hf; simpl; auto. inv Hf. destruct H1 as [Hq _]. simpl in Hq.
  destruct q; try contradiction; simpl; auto.
Qed.

Lemma body_freeObjects: semax_body Vprog Gprog f_freeObjects freeObjects_spec.
Proof.
  start_function.
  destruct H as [Hnd Hfa].
  assert (Hh : is_pointer_or_null (head_ptr U)).
  { destruct U as [|[q k] U']; simpl; auto. inv Hfa. destruct H1 as [Hq _]. simpl in Hq.
    destruct q; try contradiction; simpl; auto. }
  forward.
  forward_while
    (EX l : list (val * Z), EX pre : list (val * Z),
     PROP (U = pre ++ l)
     LOCAL (temp _object (head_ptr l); gvars gv)
     SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) (head_ptr U) (gv _vm);
          objlist_l gv U [] l))%assert.
  - Exists U (@nil (val * Z)). entailer!.
  - entailer!. sep_apply (objlist_head_valid gv (pre ++ l) l). entailer!.
  - destruct l as [|[q k] l']; [simpl in HRE; contradiction|].
    assert (Hk : 0 <= k <= 7 /\ isptr q).
    { subst U. rewrite Forall_app in Hfa. destruct Hfa as [_ Hfa]. inv Hfa. simpl in *. tauto. }
    assert (Hl' : is_pointer_or_null (head_ptr l')).
    { apply head_pon. subst U. rewrite Forall_app in Hfa. destruct Hfa as [_ Hfa]. inv Hfa. auto. }
    rewrite objlist_l_cons. rewrite if_false by (intro X; inv X).
    unfold node. Intros. simpl head_ptr.
    forward.
    forward_call (gv, U, q, k, head_ptr l').
    forward.
    Exists (l', pre ++ [(q, k)]). entailer!.
    + rewrite <- app_assoc. reflexivity.
    + apply derives_refl.
  - destruct l as [|[q k] l'].
    + simpl. forward. entailer!.
    + exfalso. subst U. rewrite Forall_app in Hfa. destruct Hfa as [_ Hfa]. inv Hfa.
      simpl in *. destruct H1 as [Hq _]. rewrite HRE in Hq. contradiction.
Qed.

