Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs.
Require Export Huffman.huff_globs.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Ltac ext_ret_tac :=
  intros; repeat (rewrite exp_unfold; let p := fresh "p" in Intros p);
  rewrite <- insert_local; rewrite lower_andp;
  apply derives_extract_prop; let HH := fresh "HH" in intro HH;
  destruct HH as [HH1 HH2]; unfold_lift in HH1; unfold_lift in HH2;
  match goal with r : option val |- _ => destruct r end; try contradiction;
  unfold eval_id in HH1; simpl in HH1; subst.

Ltac ext_side :=
  solve [ext_ret_tac; simpl force_val; apply prop_right; simpl; auto].

Lemma Vptrofs_long : forall z, Vptrofs (Ptrofs.repr z) = Vlong (Int64.repr z).
Proof.
  intros. unfold Vptrofs. simpl. rewrite ptrofs_to_int64_repr; auto.
Qed.

Lemma ucast_eq : forall c,
  Vint (Int.zero_ext 8 (Int.repr c)) = Vubyte (Byte.repr c).
Proof.
  intros. unfold Vubyte. f_equal.
  rewrite <- (Int.repr_unsigned (Int.zero_ext 8 (Int.repr c))). f_equal.
  rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia).
  rewrite Byte.unsigned_repr_eq.
  rewrite Int.unsigned_repr_eq.
  change Byte.modulus with (2^8).
  change Int.modulus with (2^32).
  change (two_p 8) with (2^8).
  symmetry. apply Znumtheory.Zmod_div_mod; try lia.
  exists (2^24). reflexivity.
Qed.

Lemma zext_ubyte : forall y,
  Vint (Int.zero_ext 8 y) = Vubyte (Byte.repr (Int.unsigned y)).
Proof.
  intros. rewrite <- ucast_eq. rewrite Int.repr_unsigned. auto.
Qed.

Lemma zext8_repr : forall s, 0 <= s <= 255 -> Int.zero_ext 8 (Int.repr s) = Int.repr s.
Proof.
  intros. apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia. simpl. lia.
Qed.

Ltac dead_branch :=
  first [ discriminate | contradiction
        | (exfalso; match goal with H : ~ _ |- _ => apply H; reflexivity end)
        | (exfalso; match goal with H : _ = _ |- _ => vm_compute in H; discriminate H end) ].

Lemma isptr_not_null : forall p, isptr p -> p <> nullval.
Proof. intros. destruct p; try contradiction; discriminate. Qed.

Ltac nullv := first [ assumption | (apply isptr_not_null; assumption) |
  match goal with H : _ <> nullval |- _ <> nullval => exact H end |
  match goal with H : _ = nullval |- _ = nullval => exact H end ].

Lemma tc_test_null : forall (P : mpred) x, x = nullval -> P |-- denote_tc_test_eq x nullval.
Proof. intros. subst. entailer!. Qed.

Ltac ptr_test_tac :=
  repeat match goal with v := _ |- _ => subst v end;
  first [ solve [entailer!]
        | solve [ apply tc_test_null; assumption ]
        | apply denote_tc_test_eq_split;
          first [ apply valid_pointer_null | auto 50 with valid_pointer ] ].

Lemma modu8 : forall nb, 0 <= nb <= Int64.max_unsigned ->
  Int64.modu (Int64.repr nb) (Int64.repr 8) = Int64.repr (nb mod 8).
Proof. intros. unfold Int64.modu. rewrite !Int64.unsigned_repr by rep_lia. auto. Qed.

Lemma divu8 : forall nb, 0 <= nb <= Int64.max_unsigned ->
  Int64.divu (Int64.repr nb) (Int64.repr 8) = Int64.repr (nb / 8).
Proof. intros. unfold Int64.divu. rewrite !Int64.unsigned_repr by rep_lia. auto. Qed.

Lemma tc_Znth_ubyte : forall i l, 0 <= i < Zlength l -> tc_val tuchar (Znth i (map Vubyte l)).
Proof.
  intros. rewrite Znth_map by lia. apply tc_val_Vubyte.
Qed.

Ltac fwd := forward; try solve [entailer!; first
  [ rep_lia | apply tc_Znth_ubyte; list_solve | apply tc_val_Vubyte
  | (simpl; apply tc_val_Vubyte) | (rewrite Znth_map by list_solve; apply tc_val_Vubyte) ]].

Lemma sizeof_t_node : sizeof t_node = 48.
Proof. reflexivity. Qed.
Lemma sizeof_t_code : sizeof t_code = 16.
Proof. reflexivity. Qed.
Lemma sizeof_t_enc : sizeof t_enc = 2048.
Proof. reflexivity. Qed.

Ltac malloc_side :=
  rewrite ?sizeof_t_node, ?sizeof_t_code, ?sizeof_t_enc;
  repeat split; try reflexivity; try rep_lia.

Lemma numbytes_bound : forall i nb, 0 <= i < nb -> i / 8 < numbytes nb.
Proof.
  intros. unfold numbytes.
  pose proof (Z.div_mod nb 8 ltac:(lia)). pose proof (Z.mod_pos_bound nb 8 ltac:(lia)).
  pose proof (Z.div_mod i 8 ltac:(lia)). pose proof (Z.mod_pos_bound i 8 ltac:(lia)).
  destruct (Z.eq_dec (nb mod 8) 0); nia.
Qed.

Lemma numbytes_range : forall nb, 0 <= nb -> 0 <= numbytes nb <= nb.
Proof.
  intros. unfold numbytes.
  pose proof (Z.div_mod nb 8 ltac:(lia)). pose proof (Z.mod_pos_bound nb 8 ltac:(lia)).
  destruct (Z.eq_dec (nb mod 8) 0); nia.
Qed.

Lemma zext8_unsigned : forall x, 0 <= Int.unsigned (Int.zero_ext 8 x) <= 255.
Proof.
  intros. pose proof (Int.zero_ext_range 8 x ltac:(rep_lia)).
  change (two_p 8) with 256 in H. lia.
Qed.

(* ---------- streams ---------- *)

Lemma fh_pre : forall gv own f, fok gv own f ->
  fh own f |-- (if own then FILE_handle f else !! std_stream gv f && emp).
Proof.
  intros. unfold fh. destruct own. auto. rewrite prop_true_andp by (apply H; auto). auto.
Qed.

(* ---------- the frequency array ---------- *)

Lemma sf_from_app : forall l1 l2 i,
  sf_from i (l1 ++ l2) = sf_from i l1 * sf_from (i + Zlength l1) l2.
Proof.
  induction l1; intros; simpl.
  - rewrite Zlength_nil, Z.add_0_r, emp_sepcon; auto.
  - rewrite IHl1, Zlength_cons, sepcon_assoc.
    replace (i + 1 + Zlength l1) with (i + Z.succ (Zlength l1)) by lia. auto.
Qed.

Lemma sf_rep_nulls : sf_rep (Zrepeat nullval 256) = emp.
Proof.
  unfold sf_rep, Zrepeat. generalize 0. generalize (Z.to_nat 256).
  induction n; intros; simpl; auto.
  rewrite IHn. unfold leaf_or_null. rewrite if_true by auto. rewrite emp_sepcon. auto.
Qed.

Lemma sf_split : forall l r, 0 <= r < Zlength l ->
  sf_rep l = sf_from 0 (sublist 0 r l) * leaf_or_null r (Znth r l) *
             sf_from (r+1) (sublist (r+1) (Zlength l) l).
Proof.
  intros. unfold sf_rep.
  assert (HL : l = sublist 0 r l ++ Znth r l :: sublist (r+1) (Zlength l) l) by list_solve.
  rewrite HL at 1.
  rewrite sf_from_app. simpl sf_from.
  rewrite Zlength_sublist by lia. replace (0 + (r - 0)) with r by lia.
  rewrite sepcon_assoc. auto.
Qed.

Lemma sf_upd : forall l r q, 0 <= r < Zlength l ->
  sf_rep (upd_Znth r l q) = sf_from 0 (sublist 0 r l) * leaf_or_null r q *
             sf_from (r+1) (sublist (r+1) (Zlength l) l).
Proof.
  intros. rewrite (sf_split (upd_Znth r l q) r) by (rewrite Zlength_upd_Znth; lia).
  rewrite Zlength_upd_Znth. rewrite upd_Znth_same by lia.
  replace (sublist 0 r (upd_Znth r l q)) with (sublist 0 r l) by list_solve.
  replace (sublist (r + 1) (Zlength l) (upd_Znth r l q))
    with (sublist (r + 1) (Zlength l) l) by list_solve.
  auto.
Qed.

(* ---------- trees ---------- *)

Lemma tree_rep_local_facts : forall t par p,
  tree_rep t par p |-- !! (is_pointer_or_null p /\ (p = nullval <-> t = HNil)).
Proof.
  intros. destruct t; simpl.
  - entailer!. split; auto.
  - Intros c. entailer!. split; intro; try discriminate.
    subst; contradiction.
  - Intros c sym pl pr. entailer!. split; intro; try discriminate.
    subst; contradiction.
Qed.
#[export] Hint Resolve tree_rep_local_facts : saturate_local.

Lemma tree_rep_valid_pointer : forall t par p,
  tree_rep t par p |-- valid_pointer p.
Proof.
  intros. destruct t; simpl.
  - entailer!.
  - Intros c. entailer!.
  - Intros c sym pl pr. entailer!.
Qed.
#[export] Hint Resolve tree_rep_valid_pointer : valid_pointer.

Lemma leaf_or_null_local_facts : forall i p, leaf_or_null i p |-- !! is_pointer_or_null p.
Proof.
  intros. unfold leaf_or_null. if_tac. entailer!.
  sep_apply tree_rep_local_facts. entailer!.
Qed.
#[export] Hint Resolve leaf_or_null_local_facts : saturate_local.

Lemma leaf_or_null_valid_pointer : forall i p, leaf_or_null i p |-- valid_pointer p.
Proof.
  intros. unfold leaf_or_null. if_tac. subst. entailer!. apply tree_rep_valid_pointer.
Qed.
#[export] Hint Resolve leaf_or_null_valid_pointer : valid_pointer.

Lemma code_rep_local_facts : forall q, code_rep q |-- !! isptr q.
Proof.
  intros. unfold code_rep. Intros nb bits bl. entailer!.
Qed.
#[export] Hint Resolve code_rep_local_facts : saturate_local.

Lemma code_rep_valid_pointer : forall q, code_rep q |-- valid_pointer q.
Proof.
  intros. unfold code_rep. Intros nb bits bl. entailer!.
Qed.
#[export] Hint Resolve code_rep_valid_pointer : valid_pointer.

Lemma code_or_null_local_facts : forall q, code_or_null q |-- !! is_pointer_or_null q.
Proof.
  intros. unfold code_or_null. if_tac. entailer!. sep_apply code_rep_local_facts.
  entailer!.
Qed.
#[export] Hint Resolve code_or_null_local_facts : saturate_local.

Lemma code_or_null_valid_pointer : forall q, code_or_null q |-- valid_pointer q.
Proof.
  intros. unfold code_or_null. if_tac. subst. entailer!. apply code_rep_valid_pointer.
Qed.
#[export] Hint Resolve code_or_null_valid_pointer : valid_pointer.

Lemma fh_valid : forall own f, own = true -> fh own f |-- valid_pointer f.
Proof. intros. subst. apply FILE_handle_valid. Qed.

Lemma sublist_next' {A} {d : Inhabitant A} : forall i n (l : list A),
  0 <= i < n -> n <= Zlength l ->
  sublist i n l = Znth i l :: sublist (i+1) n l.
Proof. intros. list_solve. Qed.
