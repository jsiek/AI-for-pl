(* General lemmas used by the clox proofs. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds.
Local Open Scope logic.

(* Focus on element i of an array. *)
Lemma focus_elem {cs : compspecs} sh t n i (al : list (reptype t)) p :
  0 <= i < n -> Zlength al = n ->
  field_compatible (tarray t n) [] p ->
  data_at sh (tarray t n) al p =
  data_at sh (tarray t i) (sublist 0 i al) p *
  data_at sh t (Znth i al) (field_address (tarray t n) [ArraySubsc i] p) *
  data_at sh (tarray t (n - (i+1))) (sublist (i+1) n al)
    (field_address0 (tarray t n) [ArraySubsc (i+1)] p).
Proof.
  intros Hi Hl Hc.
  assert (E : al = sublist 0 (i+1) al ++ sublist (i+1) n al).
  { rewrite sublist_rejoin by lia. rewrite sublist_same by lia. reflexivity. }
  rewrite E at 1.
  rewrite (split2_data_at_Tarray_app (i+1) n sh t)
    by (rewrite Zlength_sublist by lia; lia).
  assert (E2 : sublist 0 (i+1) al = sublist 0 i al ++ [Znth i al]).
  { rewrite (sublist_split 0 i (i+1)) by lia. rewrite sublist_len_1 by lia. reflexivity. }
  rewrite E2.
  rewrite (split2_data_at_Tarray_app i (i+1) sh t)
    by (try rewrite Zlength_sublist by lia; try rewrite Zlength_cons, Zlength_nil; lia).
  replace (i + 1 - i) with 1 by lia.
  rewrite (data_at_singleton_array_eq sh t (Znth i al)) by reflexivity.
  f_equal. f_equal.
  assert (Hc' : field_compatible (tarray t (i+1)) [] p)
    by (eapply field_compatible_array_smaller0; [exact Hc | lia]).
  rewrite field_address0_offset by auto with field_compatible.
  rewrite field_address_offset by auto with field_compatible.
  reflexivity.
Qed.

(* Updating one element. *)
Lemma focus_elem_upd {cs : compspecs} sh t n i (al : list (reptype t)) v p :
  0 <= i < n -> Zlength al = n ->
  field_compatible (tarray t n) [] p ->
  data_at sh (tarray t i) (sublist 0 i al) p *
  data_at sh t v (field_address (tarray t n) [ArraySubsc i] p) *
  data_at sh (tarray t (n - (i+1))) (sublist (i+1) n al)
    (field_address0 (tarray t n) [ArraySubsc (i+1)] p) =
  data_at sh (tarray t n) (upd_Znth i al v) p.
Proof.
  intros Hi Hl Hc.
  rewrite (focus_elem sh t n i (upd_Znth i al v) p)
    by (try rewrite Zlength_upd_Znth; auto; lia).
  rewrite upd_Znth_same by lia.
  rewrite sublist_upd_Znth_l by lia.
  rewrite sublist_upd_Znth_r by lia.
  reflexivity.
Qed.

(* A heap block owned only when cap <> 0, in the form realloc wants. *)
Lemma zeq_heap_eqdec (cap : Z) (arr : val) (P : mpred) :
  (P |-- !! isptr arr) ->
  (if zeq cap 0 then !! (arr = nullval) && emp else P) |--
  (if eq_dec arr nullval then emp else P).
Proof.
  intros HP. destruct (zeq cap 0).
  - Intros. subst. rewrite if_true by auto. auto.
  - destruct (eq_dec arr nullval); auto.
    subst. eapply derives_trans; [apply andp_right; [exact HP | apply derives_refl] |].
    Intros. contradiction.
Qed.

(* vm_state and vm_state0 (initVM's, initString maybe NULL) as one
   predicate, for the proofs of push, allocateString and copyString that
   serve both *)
Definition ini_ok (ni : bool) (U : universe) (ini : val) : Prop :=
  if ni then null_or U 6 ini else In (ini, 6) U.

Definition vm_state_ni (ni : bool) : globals -> universe -> list val -> list Z -> Z ->
    list (reptype tValue) -> mpred :=
  if ni then vm_state0 else vm_state.

Lemma vm_state_ni_eq : forall ni gv U L js t stk,
  vm_state_ni ni gv U L js t stk =
  EX frs : list (reptype tFrame), EX gl : reptype tTable, EX st : reptype tTable,
  EX ini : val, EX os : list (val * Z),
    !! (Zlength frs = 64 /\ Zlength js <= 64 /\
        (forall a, 0 <= a < Zlength js -> frame_in gv U (Znth a frs) (Znth a js)) /\
        (forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) /\
        Forall (fun j => 0 <= j <= t) js /\
        Zlength stk = 16384 /\ Forall (value_in U) stk /\ 0 <= t <= 16384 /\
        ini_ok ni U ini /\ U_ok U /\ lent_ok U L /\
        Forall (fun q => ~ In q (map fst os)) L) &&
    data_at Ews tVM (frs, (vint (Zlength js), (stk, (stack_slot gv t, (gl, (st, (ini,
      (head_ptr os, head_ptr U)))))))) (gv _vm) *
    table_at U gl * table_at U st *
    open_chain gv U os (head_ptr os) *
    objlist_l gv U (L ++ map fst os) U.
Proof. intros. destruct ni; reflexivity. Qed.

Lemma ini_ok_mono : forall ni U U' ini, incl U U' -> ini_ok ni U ini -> ini_ok ni U' ini.
Proof.
  intros [|] U U' ini Hi H; simpl in *; auto.
  destruct H as [H|H]; [left | right; apply Hi]; auto.
Qed.
