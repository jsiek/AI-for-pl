(* The universe and the object list: monotonicity as U grows, lending an
   object out of the list and back, the literals. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds.
Local Open Scope logic.

(* ---------- grows ---------- *)

Lemma grows_refl : forall U, grows U U.
Proof. intros. exists nil. reflexivity. Qed.

Lemma grows_trans : forall U1 U2 U3, grows U1 U2 -> grows U2 U3 -> grows U1 U3.
Proof.
  intros U1 U2 U3 [l1 E1] [l2 E2]. exists (l2 ++ l1). subst. rewrite app_assoc. reflexivity.
Qed.

Lemma grows_cons : forall U q k, grows U ((q, k) :: U).
Proof. intros. exists [(q, k)]. reflexivity. Qed.

Lemma grows_incl : forall U U', grows U U' -> incl U U'.
Proof. intros U U' [l E]. subst. intros x H. apply in_or_app. right. exact H. Qed.

(* ---------- facts are monotone in U ---------- *)

Lemma null_or_mono : forall U U' k p, incl U U' -> null_or U k p -> null_or U' k p.
Proof. intros U U' k p H [E | E]; [left | right; apply H]; auto. Qed.

Lemma value_in_mono : forall U U' (v : reptype tValue), incl U U' -> value_in U v -> value_in U' v.
Proof.
  intros U U' [t [b [n o]]] H [H1 [H2 [H3 [H4 H5]]]].
  repeat split; auto.
  intros E. destruct (H5 E) as [k Hk]. exists k. apply H. exact Hk.
Qed.

Lemma entry_in_mono : forall U U' (e : reptype tEntry), incl U U' -> entry_in U e -> entry_in U' e.
Proof.
  intros U U' e H [H1 H2]. split; [eapply null_or_mono | eapply value_in_mono]; eauto.
Qed.

Lemma table_in_mono : forall U U' cnt cap es, incl U U' ->
  table_in U cnt cap es -> table_in U' cnt cap es.
Proof.
  intros U U' cnt cap es H [H1 [H2 H3]]. split; [|split]; auto.
  eapply Forall_impl; [|exact H3]. intros. eapply entry_in_mono; eauto.
Qed.

Lemma table_at_mono : forall U U' tv, incl U U' -> table_at U tv |-- table_at U' tv.
Proof.
  intros. unfold table_at. Intros cnt cap es e. Exists cnt cap es e.
  entailer!. eapply table_in_mono; eauto.
Qed.

Lemma meth_ok_mono : forall U U' (e : reptype tEntry), incl U U' -> meth_ok U e -> meth_ok U' e.
Proof.
  intros U U' e H M Hk. destruct (M Hk) as [b [n [o [E Ho]]]].
  exists b, n, o. split; auto.
Qed.

Lemma meth_at_mono : forall U U' tv, incl U U' -> meth_at U tv |-- meth_at U' tv.
Proof.
  intros. unfold meth_at.
  apply exp_derives; intro cnt. apply exp_derives; intro cap.
  apply exp_derives; intro es. apply exp_derives; intro e.
  apply andp_derives; [|apply derives_refl]. apply prop_derives.
  intros [E [T F]]. split; [exact E|]. split; [eapply table_in_mono; eauto|].
  eapply Forall_impl; [|exact F]. intros. eapply meth_ok_mono; eauto.
Qed.

Lemma fun_body_mono : forall U U' p ar uc nm bs ls cap code lines vals vcap varr,
  incl U U' ->
  fun_body U p ar uc nm bs ls cap code lines vals vcap varr |--
  fun_body U' p ar uc nm bs ls cap code lines vals vcap varr.
Proof.
  intros. unfold fun_body. Intros. entailer!.
  repeat split; auto.
  - eapply null_or_mono; eauto.
  - eapply Forall_impl; [|eassumption]. intros. eapply value_in_mono; eauto.
Qed.

Ltac mono_facts H :=
  let HH := fresh "HH" in intro HH; decompose [and] HH;
  repeat match goal with |- _ /\ _ => split end;
  first [ assumption
        | apply H; assumption
        | eapply value_in_mono; [exact H | eassumption]
        | eapply null_or_mono; [exact H | eassumption]
        | eapply Forall_impl; [ | eassumption]; intros;
          first [eapply null_or_mono; [exact H | eassumption]
                | eapply value_in_mono; [exact H | eassumption]] ].

Ltac mono_go H :=
  repeat first
    [ match goal with |- table_at _ _ |-- table_at _ _ =>
        apply table_at_mono; exact H end
    | match goal with |- meth_at _ _ |-- meth_at _ _ =>
        apply meth_at_mono; exact H end
    | match goal with |- fun_body _ _ _ _ _ _ _ _ _ _ _ _ _ |-- _ =>
        apply fun_body_mono; exact H end
    | match goal with |- exp _ |-- exp _ => apply exp_derives; intro end
    | apply andp_derives; [ apply prop_derives; mono_facts H | ]
    | apply derives_refl
    | apply sepcon_derives ].

Lemma obj_body_mono : forall gv U U' k p, incl U U' ->
  obj_body gv U k p |-- obj_body gv U' k p.
Proof.
  intros gv U U' k p H.
  destruct k as [|k|k];
  [ | destruct k as [k|k|];
      [ destruct k as [k|k|]; [destruct k as [k|k|] | destruct k as [k|k|] | ]
      | destruct k as [k|k|]; [destruct k as [k|k|] | destruct k as [k|k|] | ]
      | ]
  | ];
  simpl obj_body; mono_go H.
Qed.

Lemma node_mono : forall gv U U' q k nx, incl U U' -> node gv U q k nx |-- node gv U' q k nx.
Proof.
  intros. unfold node. apply sepcon_derives; [apply derives_refl|]. apply obj_body_mono; auto.
Qed.

Lemma objlist_l_mono : forall gv U U' L l, incl U U' ->
  objlist_l gv U L l |-- objlist_l gv U' L l.
Proof.
  intros gv U U' L l H. induction l as [|[q k] l IH]; simpl; [apply derives_refl|].
  apply sepcon_derives; [|exact IH].
  destruct (in_dec Val.eq q L); [apply derives_refl|]. apply node_mono; auto.
Qed.

(* ---------- next_of ---------- *)

Lemma next_of_app : forall q l U, ~ In q (map fst l) -> next_of q (l ++ U) = next_of q U.
Proof.
  intros q l U. induction l as [|[q' k'] l IH]; intros H; simpl; [reflexivity|].
  simpl in H. destruct (Val.eq q q'); [subst; exfalso; apply H; left; reflexivity|].
  apply IH. intros E. apply H. right. exact E.
Qed.

Lemma nodup_app_disj : forall (A : Type) (xs ys : list A) a,
  NoDup (xs ++ ys) -> In a xs -> In a ys -> False.
Proof.
  intros A xs. induction xs as [|x xs IH]; simpl; intros ys a Hn Hx Hy; [contradiction|].
  inversion Hn as [|? ? Hnin Hn']; subst.
  destruct Hx as [<-|Hx].
  - apply Hnin. apply in_or_app. right. exact Hy.
  - eapply IH; eauto.
Qed.

Lemma next_of_grows : forall q U U', grows U U' -> NoDup (map fst U') ->
  In q (map fst U) -> next_of q U' = next_of q U.
Proof.
  intros q U U' [l E] Hnd Hin. subst. apply next_of_app.
  rewrite map_app in Hnd. intros Hl.
  eapply nodup_app_disj; eauto.
Qed.

(* ---------- lending ---------- *)

Lemma objlist_l_notin : forall gv U L l q, ~ In q (map fst l) ->
  objlist_l gv U (q :: L) l = objlist_l gv U L l.
Proof.
  intros gv U L l q. induction l as [|[q' k'] l IH]; intros H; simpl; [reflexivity|].
  simpl in H. rewrite IH by tauto. f_equal.
  assert (Hq : q' <> q) by (intro; apply H; left; auto).
  destruct (in_dec Val.eq q' L) as [I2|I2].
  - rewrite !if_true by (first [exact I2 | right; exact I2]). reflexivity.
  - rewrite !if_false by (first [exact I2 | intros [E|E]; [congruence | contradiction]]).
    reflexivity.
Qed.

Lemma objlist_l_cons : forall gv U L q k l,
  objlist_l gv U L ((q, k) :: l) =
  (if in_dec Val.eq q L then emp else node gv U q k (head_ptr l)) * objlist_l gv U L l.
Proof. reflexivity. Qed.

Lemma next_of_cons : forall q q0 k0 l,
  next_of q ((q0, k0) :: l) = if Val.eq q q0 then head_ptr l else next_of q l.
Proof. reflexivity. Qed.

(* lend object q (kind k) out of the list, or take it back *)
Lemma objlist_l_lend : forall gv U L l q k,
  In (q, k) l -> ~ In q L -> NoDup (map fst l) ->
  objlist_l gv U L l = node gv U q k (next_of q l) * objlist_l gv U (q :: L) l.
Proof.
  intros gv U L l q k. induction l as [|[q0 k0] l IH]; intros Hin HL Hnd; [destruct Hin|].
  simpl in Hnd. inversion Hnd as [|? ? Hn0 Hnd']; subst.
  rewrite !objlist_l_cons, next_of_cons.
  destruct (Val.eq q q0) as [E|E].
  - subst q0.
    assert (k0 = k).
    { destruct Hin as [Hin|Hin]; [inversion Hin; auto|].
      exfalso. apply Hn0. apply (in_map fst) in Hin. exact Hin. }
    subst k0.
    rewrite (objlist_l_notin gv U L l q Hn0).
    rewrite (if_false (In q L)) by exact HL.
    rewrite (if_true (In q (q :: L))) by (left; reflexivity).
    rewrite emp_sepcon. reflexivity.
  - assert (Hin' : In (q, k) l).
    { destruct Hin as [Hin|Hin]; [inversion Hin; subst; contradiction | exact Hin]. }
    rewrite (IH Hin' HL Hnd').
    destruct (in_dec Val.eq q0 L) as [I2|I2].
    + rewrite !if_true by (first [exact I2 | right; exact I2]).
      apply pred_ext; cancel.
    + rewrite !if_false by (first [exact I2 | intros [E'|E']; [congruence | contradiction]]).
      apply pred_ext; cancel.
Qed.

Lemma node_valid : forall gv U q k nx, node gv U q k nx |-- valid_pointer q.
Proof.
  intros. unfold node.
  apply sepcon_valid_pointer1. apply sepcon_valid_pointer2.
  apply data_at_valid_ptr; [auto | simpl; computable].
Qed.

Lemma objlist_l_valid : forall gv U L l q k,
  In (q, k) l -> ~ In q L -> NoDup (map fst l) -> objlist_l gv U L l |-- valid_pointer q.
Proof.
  intros. rewrite (objlist_l_lend gv U L l q k) by auto.
  apply sepcon_valid_pointer1. apply node_valid.
Qed.

(* ---------- the literals ---------- *)

Lemma wand_frame_l : forall (A B C : mpred), A * (B -* C) |-- B -* (A * C).
Proof.
  intros. rewrite <- wand_sepcon_adjoint.
  rewrite sepcon_assoc. apply sepcon_derives; [apply derives_refl|].
  rewrite sepcon_comm. apply modus_ponens_wand.
Qed.

Lemma fold_focus {A : Type} (f : A -> mpred) (l : list A) (a : A) : In a l ->
  fold_right sepcon emp (map f l) |-- f a * (f a -* fold_right sepcon emp (map f l)).
Proof.
  induction l as [|a0 l IH]; intros H; [destruct H|]. simpl.
  destruct H as [<-|H].
  - apply sepcon_derives; [apply derives_refl|].
    rewrite <- wand_sepcon_adjoint. rewrite sepcon_comm. apply derives_refl.
  - eapply derives_trans; [apply sepcon_derives; [apply derives_refl | apply (IH H)]|].
    rewrite <- sepcon_assoc, (sepcon_comm (f a0) (f a)), sepcon_assoc.
    apply sepcon_derives; [apply derives_refl | apply wand_frame_l].
Qed.

Lemma lits_focus : forall gv id s, In (id, s) lit_table ->
  lits gv |-- cstring Ers s (gv id) * (cstring Ers s (gv id) -* lits gv).
Proof.
  intros. unfold lits.
  apply (fold_focus (fun e => cstring Ers (snd e) (gv (fst e))) lit_table (id, s)). auto.
Qed.
