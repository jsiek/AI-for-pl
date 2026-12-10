(* Focusing on one object of the list vm.objects. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds.
Local Open Scope logic.

Definition obj_node (q : val) (k : Z) (nxt : val) : mpred :=
  malloc_token Ews (tarray (obj_type k) 1) q *
  data_at Ews tObj (vint k, nxt) q * obj_body k q.

Lemma wand_frame_l : forall (A B C : mpred), A * (B -* C) |-- B -* (A * C).
Proof.
  intros. rewrite <- wand_sepcon_adjoint.
  rewrite sepcon_assoc. apply sepcon_derives; [apply derives_refl|].
  rewrite sepcon_comm. apply modus_ponens_wand.
Qed.

Lemma objlist_focus : forall objs p q k, In (q, k) objs ->
  objlist objs p |-- EX nxt : val, obj_node q k nxt * (obj_node q k nxt -* objlist objs p).
Proof.
  induction objs as [|[q0 k0] l IH]; intros p q k Hin; [destruct Hin|].
  simpl objlist. Intros nxt. subst p.
  destruct Hin as [Heq | Hin].
  - inv Heq. Exists nxt. unfold obj_node.
    apply sepcon_derives; [apply derives_refl|].
    rewrite <- wand_sepcon_adjoint. Exists nxt. entailer!.
  - sep_apply (IH nxt q k Hin). Intros n2. Exists n2.
    eapply derives_trans.
    2: { apply sepcon_derives; [apply derives_refl|].
         apply wand_derives; [apply derives_refl|].
         instantiate (1 := obj_node q0 k0 nxt * objlist l nxt).
         unfold obj_node. Exists nxt. entailer!. }
    eapply derives_trans.
    2: { apply sepcon_derives; [apply derives_refl|].
         apply (wand_frame_l (obj_node q0 k0 nxt)). }
    unfold obj_node. cancel.
Qed.

Lemma objlist_In_valid : forall objs p q k, In (q, k) objs ->
  objlist objs p |-- valid_pointer q.
Proof.
  induction objs as [|[q0 k0] l IH]; intros p q k Hin; [destruct Hin|].
  simpl objlist. Intros nxt. subst p.
  destruct Hin as [Heq | Hin].
  - inv Heq. entailer!.
  - apply sepcon_valid_pointer2. apply (IH nxt q k Hin).
Qed.
