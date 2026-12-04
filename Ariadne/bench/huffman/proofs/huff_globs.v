Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Lemma data_at_init_tuchar sh gv b : forall xs i,
  Ptrofs.unsigned i + Zlength xs < Ptrofs.modulus ->
  Forall (fun a => Int.unsigned a <= Byte.max_unsigned) xs ->
  data_at sh (tarray tuchar (Zlength xs)) (map Vint xs) (Vptr b i)
  |-- init_data_list2pred gv (map Init_int8 xs) sh (Vptr b i).
Proof.
  induction xs; intros.
  - simpl. rewrite Zlength_nil. rewrite data_at_zero_array_eq;
      [apply derives_refl | reflexivity | simpl; auto | reflexivity].
  - inv H0. rewrite Zlength_cons in *. simpl map. simpl init_data_list2pred.
    pose proof (Zlength_nonneg xs).
    pose proof (Ptrofs.unsigned_range i).
    change (Vint a :: map Vint xs) with ([Vint a] ++ map Vint xs).
    rewrite (split2_data_at_Tarray_app 1 (Z.succ (Zlength xs)))
      by (try reflexivity; rewrite Zlength_map; lia).
    apply sepcon_derives.
    + rewrite (data_at_singleton_array_eq _ tuchar (Vint a)) by auto.
      assert_PROP (field_compatible tuchar nil (Vptr b i)) by entailer!.
      rewrite <- (mapsto_data_at' sh tuchar (Vint a) (Vint a)) by auto.
      rewrite zero_ext_inrange by (simpl; rep_lia). apply derives_refl.
    + replace (Z.succ (Zlength xs) - 1) with (Zlength xs) by lia.
      replace (field_address0 (tarray tuchar (Z.succ (Zlength xs))) [ArraySubsc 1] (Vptr b i))
        with (Vptr b (Ptrofs.add i (Ptrofs.repr 1))).
      2: { unfold field_address0. rewrite if_true; simpl; trivial.
           red; intuition auto with *.
           -- reflexivity.
           -- red. simpl. rewrite Z.max_r by lia. lia.
           -- eapply align_compatible_rec_Tarray; intros.
              econstructor. reflexivity.
              simpl. apply Z.divide_1_l. }
      eapply derives_trans; [apply IHxs | ].
      { assert (Ptrofs.max_unsigned = Ptrofs.modulus - 1) by reflexivity.
        unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr 1) by lia.
        rewrite Ptrofs.unsigned_repr; lia. }
      auto.
      simpl. apply derives_refl.
Qed.

Lemma globvar_lit_eq gv i v xs :
  headptr (gv i) -> gvar_volatile v = false -> gvar_readonly v = true ->
  gvar_init v = map Init_int8 xs ->
  forallb (fun a => Z.leb (Int.unsigned a) Byte.max_unsigned) xs = true ->
  Z.ltb (Zlength xs) Ptrofs.modulus = true ->
  map Vint xs = map Vubyte (lit_bytes v ++ [Byte.zero]) ->
  forallb (fun b => negb (Byte.eq b Byte.zero)) (lit_bytes v) = true ->
  globvar2pred gv (i, v) = lit gv i v.
Proof.
  intros Hh Hvol Hro Hinit Hr Hlen Hmap Hz.
  apply Z.ltb_lt in Hlen.
  assert (Hr' : Forall (fun a => Int.unsigned a <= Byte.max_unsigned) xs).
  { rewrite Forall_forall. rewrite forallb_forall in Hr. intros x Hx.
    specialize (Hr x Hx). apply Z.leb_le in Hr. auto. }
  clear Hr. rename Hr' into Hr.
  unfold globvar2pred, lit, cstring. simpl fst. simpl snd.
  rewrite Hvol, Hro, Hinit.
  assert (~ In Byte.zero (lit_bytes v)).
  { intro HI. rewrite forallb_forall in Hz. specialize (Hz _ HI).
    rewrite Byte.eq_true in Hz. discriminate. }
  assert (HL : Zlength (lit_bytes v) + 1 = Zlength xs).
  { apply (f_equal (@Zlength val)) in Hmap. rewrite !Zlength_map, Zlength_app in Hmap.
    rewrite Hmap. reflexivity. }
  rewrite prop_true_andp by auto.
  rewrite data_at_tarray_tschar_tuchar. rewrite HL, <- Hmap.
  destruct Hh as [b Hb]. rewrite Hb. simpl readonly2share.
  pose proof (Zlength_nonneg xs).
  apply pred_ext.
  - apply init_data_tarray_tuchar; auto; rewrite Ptrofs.unsigned_zero; lia.
  - apply data_at_init_tuchar; auto; rewrite Ptrofs.unsigned_zero; lia.
Qed.

Lemma globvar_ptr_eq gv i v s :
  headptr (gv i) -> headptr (gv s) ->
  gvar_init v = [Init_addrof s (Ptrofs.repr 0)] ->
  gvar_volatile v = false -> gvar_readonly v = true ->
  globvar2pred gv (i, v) = data_at Ers (tptr FILEt) (gv s) (gv i).
Proof.
  intros Hi Hs Hinit Hvol Hro.
  unfold globvar2pred. simpl fst. simpl snd. rewrite Hvol, Hinit, Hro.
  destruct Hs as [b Hb]. simpl. rewrite Hb. rewrite sepcon_emp.
  rewrite Ptrofs.add_zero.
  transitivity (mapsto Ers (tptr FILEt) (gv i) (Vptr b Ptrofs.zero)).
  { unfold mapsto. simpl. reflexivity. }
  apply mapsto_data_at''; auto; reflexivity.
Qed.

Lemma globvars2pred_iter gv l :
  globvars2pred gv l = iter_sepcon (globvar2pred gv) l.
Proof.
  induction l; simpl; auto. unfold globvars2pred in *. simpl. f_equal. auto.
Qed.

Lemma perm_filter {A} (p : A -> bool) l :
  Permutation l (filter p l ++ filter (fun x => negb (p x)) l).
Proof.
  induction l; simpl; auto.
  destruct (p a); simpl.
  - constructor; auto.
  - apply Permutation_cons_app. auto.
Qed.

Definition needed_ids : list ident :=
  [___stringlit_1; ___stringlit_13; ___stringlit_14; ___stringlit_15;
   ___stringlit_16; ___stringlit_17; ___stringlit_18; ___stringlit_19;
   ___stringlit_20; ___stringlit_21; ___stringlit_22; ___stringlit_23;
   ___stringlit_24; ___stringlit_25; ___stringlit_26; ___stringlit_27;
   _stdin; _stdout; _stderr].

Definition is_needed (x : ident * globvar type) : bool :=
  existsb (Pos.eqb (fst x)) needed_ids.

Definition globs_other (gv : globals) : mpred :=
  iter_sepcon (globvar2pred gv)
    (filter (fun x => negb (is_needed x)) (prog_vars prog)).

Definition hp_ok (gv : globals) : Prop :=
  Forall (fun i => headptr (gv i))
    (needed_ids ++ [___stdin_FILE; ___stdout_FILE; ___stderr_FILE]).

(* the needed globals, in the order of prog_vars *)
Definition globs_needed (gv : globals) : mpred :=
  lit gv ___stringlit_14 v___stringlit_14 * lit gv ___stringlit_23 v___stringlit_23 *
  lit gv ___stringlit_25 v___stringlit_25 * lit gv ___stringlit_1 v___stringlit_1 *
  lit gv ___stringlit_24 v___stringlit_24 * lit gv ___stringlit_21 v___stringlit_21 *
  lit gv ___stringlit_19 v___stringlit_19 * lit gv ___stringlit_26 v___stringlit_26 *
  lit gv ___stringlit_27 v___stringlit_27 * lit gv ___stringlit_15 v___stringlit_15 *
  lit gv ___stringlit_16 v___stringlit_16 * lit gv ___stringlit_20 v___stringlit_20 *
  lit gv ___stringlit_18 v___stringlit_18 * lit gv ___stringlit_17 v___stringlit_17 *
  lit gv ___stringlit_13 v___stringlit_13 * lit gv ___stringlit_22 v___stringlit_22 *
  stdin_cell gv * stdout_cell gv * stderr_cell gv.

Definition int8s (v : globvar type) : list int :=
  map (fun d => match d with Init_int8 i => i | _ => Int.zero end) (gvar_init v).

Ltac lit_tac :=
  match goal with |- globvar2pred _ (_, ?v) = _ =>
  apply globvar_lit_eq with (xs := int8s v) end;
  [ assumption | reflexivity | reflexivity | reflexivity
  | reflexivity | reflexivity | reflexivity | reflexivity ].

Lemma sep_cong (A A' B B' : mpred) : A = A' -> B = B' -> A * B = A' * B'.
Proof. intros; subst; auto. Qed.

Lemma t14 gv : headptr (gv ___stringlit_14) ->
  globvar2pred gv (___stringlit_14, v___stringlit_14) = lit gv ___stringlit_14 v___stringlit_14.
Proof.
  intro.
  apply globvar_lit_eq with (xs := int8s v___stringlit_14).
  assumption. reflexivity. reflexivity. reflexivity.
  reflexivity. reflexivity. reflexivity. reflexivity.
Qed.

Lemma needed_list : filter is_needed (prog_vars prog) =
  [(___stringlit_14, v___stringlit_14); (___stringlit_23, v___stringlit_23);
   (___stringlit_25, v___stringlit_25); (___stringlit_1, v___stringlit_1);
   (___stringlit_24, v___stringlit_24); (___stringlit_21, v___stringlit_21);
   (___stringlit_19, v___stringlit_19); (___stringlit_26, v___stringlit_26);
   (___stringlit_27, v___stringlit_27); (___stringlit_15, v___stringlit_15);
   (___stringlit_16, v___stringlit_16); (___stringlit_20, v___stringlit_20);
   (___stringlit_18, v___stringlit_18); (___stringlit_17, v___stringlit_17);
   (___stringlit_13, v___stringlit_13); (___stringlit_22, v___stringlit_22);
   (_stdin, v_stdin); (_stdout, v_stdout); (_stderr, v_stderr)].
Proof. reflexivity. Qed.

Lemma globs_split gv : hp_ok gv -> globs gv = globs_needed gv * globs_other gv.
Proof.
  intro H. unfold hp_ok in H. simpl in H.
  repeat match goal with H : Forall _ (_ :: _) |- _ => inv H end.
  unfold globs. rewrite globvars2pred_iter.
  rewrite (iter_sepcon_permutation _ (perm_filter is_needed (prog_vars prog))).
  rewrite iter_sepcon_app. unfold globs_other. f_equal.
  rewrite needed_list.
  cbn [iter_sepcon]. rewrite sepcon_emp.
  unfold globs_needed, stdin_cell, stdout_cell, stderr_cell. rewrite !sepcon_assoc.
  repeat (apply f_equal2; [ first [ lit_tac | apply globvar_ptr_eq; auto ] | ]).
  apply globvar_ptr_eq; auto.
Qed.

Lemma hp_ok_intro : forall Delta P Q R gv,
  In (gvars gv) Q ->
  (forall i, In i (needed_ids ++ [___stdin_FILE; ___stdout_FILE; ___stderr_FILE]) ->
     isSome (Maps.PTree.get i (glob_types Delta))) ->
  ENTAIL Delta, PROPx P (LOCALx Q (SEPx R)) |-- !! hp_ok gv.
Proof.
  intros. unfold hp_ok. revert H0.
  generalize (needed_ids ++ [___stdin_FILE; ___stdout_FILE; ___stderr_FILE]).
  induction l; intros.
  - apply prop_right. constructor.
  - apply derives_trans with (!! headptr (gv a) && !! Forall (fun i => headptr (gv i)) l).
    + apply andp_right.
      * apply gvars_denote_HP'; auto. apply H0; left; auto.
      * apply IHl. intros; apply H0; right; auto.
    + normalize.
Qed.

Ltac get_hp_ok gv :=
  assert_PROP (hp_ok gv) as HPOK
    by (apply hp_ok_intro; [ auto with datatypes
                            | intros ii Hii; simpl in Hii;
                              repeat (destruct Hii as [Hii|Hii]; [subst ii; reflexivity|]);
                              contradiction ]).
