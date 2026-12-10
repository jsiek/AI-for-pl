Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_lemmas.
Require Import Clox.obj_lemmas Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.verif_table.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.


Definition str_fields (q : val) (s : list byte) (cp : val) (hh : int) : mpred :=
  field_at Ews tString (DOT _length) (vint (Zlength s)) q *
  field_at Ews tString (DOT _chars) cp q *
  field_at Ews tString (DOT _hash) (Vint hh) q *
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp.

Lemma str_close : forall q s cp hh L,
  field_at Ews tString (DOT _length) (vint (Zlength s)) q *
  field_at Ews tString (DOT _chars) cp q *
  field_at Ews tString (DOT _hash) (Vint hh) q *
  data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp *
  (str_fields q s cp hh -* L) |-- L.
Proof.
  intros. apply (derives_trans _ (str_fields q s cp hh * (str_fields q s cp hh -* L))).
  - apply derives_refl.
  - apply modus_ponens_wand.
Qed.

Lemma objlist_string_open : forall objs p q, In (q, 6) objs ->
  objlist objs p |-- EX s : list byte, EX cp : val, EX hh : int,
    !! (~ In Byte.zero s /\ Zlength s < Int.max_signed) &&
    (str_fields q s cp hh * (str_fields q s cp hh -* objlist objs p)).
Proof.
  intros. sep_apply (objlist_focus objs p q 6 H). Intros nxt.
  set (N := obj_node q 6 nxt).
  assert (HN : N = obj_node q 6 nxt) by reflexivity. clearbody N.
  rewrite HN at 1. unfold obj_node. simpl obj_body. Intros s cp hh. Exists s cp hh.
  rewrite prop_true_andp by tauto.
  unfold str_fields at 1. cancel.
  rewrite <- wand_sepcon_adjoint.
  eapply derives_trans; [| apply (modus_ponens_wand N)].
  rewrite HN. unfold obj_node, str_fields. simpl obj_body. Exists s cp hh. entailer!.
  try apply derives_refl.
Qed.

Lemma body_tableFindString : semax_body Vprog Gprog f_tableFindString tableFindString_spec.
Proof.
  start_function. unfold table_val.
  assert_PROP (0 <= cap) by (unfold table_heap; entailer!).
  forward.
  forward_if (PROP (cnt <> 0)
    LOCAL (temp _table t; temp _chars c; temp _length (vint (Zlength b)); temp _hash (Vint h); gvars gv)
    SEP (data_at sht tTable (vint cnt, (vint cap, e)) t; table_heap cap es e; objlist objs ob;
         data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c)).
  - forward. Exists nullval. entailer!.
  - forward. entailer!; intro Hc; subst cnt; contradiction.
  - Intros.
    assert (Hcap : cap <> 0) by (intro Hz; auto).
    unfold table_heap. Intros. destruct (zeq cap 0) as [Hz|Hz]; [lia|]. Intros.
    assert_PROP (isptr e) as He by entailer!.
    forward. forward.
    set (i0 := Int.unsigned (Int.and h (Int.repr (cap - 1)))).
    assert (Hi0 : 0 <= i0 <= cap - 1) by (apply and_bound; rep_lia).
    forward_loop (EX idx : Z,
      PROP (0 <= idx < cap)
      LOCAL (temp _index (Vint (Int.repr idx)); temp _table t; temp _chars c;
             temp _length (vint (Zlength b)); temp _hash (Vint h); gvars gv)
      SEP (data_at sht tTable (vint cnt, (vint cap, e)) t;
           malloc_token Ews (tarray tEntry cap) e; data_at Ews (tarray tEntry cap) es e;
           objlist objs ob; data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert.
    { Exists i0. entailer!. unfold i0. rewrite Int.repr_unsigned. rewrite ?sub_repr. reflexivity. }
    Intros idx.
    match goal with H : 0 <= idx < cap |- _ => rename H into Hidx end.
    assert_PROP (field_compatible (tarray tEntry cap) [] e) as Hfc by entailer!.
    forward. forward.
    assert_PROP (force_val (sem_binary_operation' Oadd (tptr tEntry) tuint e (vint idx)) =
                 field_address (tarray tEntry cap) (SUB idx) e) as Hent.
    { entailer!. rewrite field_address_offset by auto with field_compatible.
      destruct e; try contradiction. simpl. f_equal. }
    rewrite Hent. clear Hent.
    idtac "AT_KEY".
    forward.
    { entailer!.
      match goal with |- context [@Znth ?A ?d idx es] =>
        assert (HH : entry_ok (@Znth A d idx es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
        destruct (entry_split (@Znth A d idx es)) as (k & vt & vb & vn & vo & Ez);
        rewrite Ez in *; destruct HH; auto end. }
    match goal with |- context [@Znth ?A ?d idx es] =>
      assert (Hk : key_ok objs (@Znth A d idx es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
      assert (Ho : entry_ok (@Znth A d idx es)) by (eapply (proj1 (@Forall_Znth A d es _)); [eassumption | match goal with |- 0 <= _ < ?z => replace z with (Zlength es) by reflexivity end; lia]);
      destruct (entry_split (@Znth A d idx es)) as (k & vt & vb & vn & vo & Ez);
      rewrite Ez in *
    end.
    destruct Ho as [Hk1 [Hvt [Hvb [Hvn Hvo]]]]. simpl in Hk1.
    idtac "AT_IF1".
    forward_if (PROP ()
      LOCAL (temp _index (Vint (Int.repr idx)); temp _table t; temp _chars c;
             temp _length (vint (Zlength b)); temp _hash (Vint h); gvars gv)
      SEP (data_at sht tTable (vint cnt, (vint cap, e)) t;
           malloc_token Ews (tarray tEntry cap) e; data_at Ews (tarray tEntry cap) es e;
           objlist objs ob; data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c)).
    { destruct Hk as [Hk | Hk]; simpl in Hk.
      - subst k. entailer!.
      - sep_apply (objlist_In_valid objs ob k 6 Hk). entailer!. }
    + subst k.
      forward.
      { rewrite Ez. entailer!. }
      rewrite Ez.
      forward_if.
      * forward. Exists nullval. entailer!. unfold table_heap. rewrite if_false by auto. entailer!.
      * forward. entailer!.
    + destruct Hk as [Hk | Hk]; [simpl in Hk; contradiction | simpl in Hk].
      idtac "AT_ELSE".
      forward.
      { rewrite Ez. entailer!. }
      rewrite Ez.
      sep_apply (objlist_string_open objs ob k Hk). Intros s cp hh.
      unfold str_fields at 1. Intros.
      idtac "AT_LEN".
      forward.
      forward_if (EX b1 : bool, PROP (b1 = true -> Zlength s = Zlength b)
        LOCAL (temp _t'1 (Val.of_bool b1); temp _entry (field_address (tarray tEntry cap) (SUB idx) e);
               temp _index (Vint (Int.repr idx)); temp _table t; temp _chars c;
               temp _length (vint (Zlength b)); temp _hash (Vint h); gvars gv)
        SEP (data_at sht tTable (vint cnt, (vint cap, e)) t;
             malloc_token Ews (tarray tEntry cap) e; data_at Ews (tarray tEntry cap) es e;
             field_at Ews tString (DOT _length) (vint (Zlength s)) k;
             field_at Ews tString (DOT _chars) cp k;
             field_at Ews tString (DOT _hash) (Vint hh) k;
             data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp;
             str_fields k s cp hh -* objlist objs ob;
             data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert.
      * forward. { rewrite Ez. entailer!. } rewrite Ez.
        forward. forward.
        Exists (Int.eq hh h). entailer!.
       
        all: try (intros _; match goal with H : Int.repr _ = Int.repr _ |- _ =>
               apply repr_inj_signed in H; [lia | unfold repable_signed; rep_lia | unfold repable_signed; rep_lia] end).
        all: try (first [reflexivity | (unfold Int.eq; destruct (zeq _ _); reflexivity) | (destruct (Int.eq hh h); reflexivity)]).
      * forward. Exists false. entailer!.
      * idtac "AT_B1".
        Intros b1.
        forward_if (EX b2 : bool, PROP ()
          LOCAL (temp _t'2 (Val.of_bool b2); temp _entry (field_address (tarray tEntry cap) (SUB idx) e);
                 temp _index (Vint (Int.repr idx)); temp _table t; temp _chars c;
                 temp _length (vint (Zlength b)); temp _hash (Vint h); gvars gv)
          SEP (data_at sht tTable (vint cnt, (vint cap, e)) t;
               malloc_token Ews (tarray tEntry cap) e; data_at Ews (tarray tEntry cap) es e;
               field_at Ews tString (DOT _length) (vint (Zlength s)) k;
               field_at Ews tString (DOT _chars) cp k;
               field_at Ews tString (DOT _hash) (Vint hh) k;
               data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp;
               str_fields k s cp hh -* objlist objs ob;
               data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c))%assert.
        -- destruct b1.
           2: { idtac "DEAD1". exfalso; repeat match goal with H : typed_true _ _ |- _ => unfold typed_true in H; simpl in H end;
                first [discriminate | congruence | contradiction |
                       (match goal with H : ?x <> ?x |- _ => apply H; reflexivity end)]. }
           match goal with H : true = true -> _ |- _ => assert (Hls : Zlength s = Zlength b) by (apply H; reflexivity) end.
           forward. { rewrite Ez. entailer!. } rewrite Ez.
           forward.
           idtac "AT_SPLIT".
           rewrite map_app.
           rewrite (split2_data_at_Tarray_app (Zlength s) (Zlength s + 1) Ews tschar (map Vbyte s) [Vbyte Byte.zero] cp) by list_solve.
           replace (data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp)
             with (data_at Ews (tarray tschar (Zlength b)) (map Vbyte s) cp) by (rewrite Hls; reflexivity).
           idtac "AT_CALL".
           forward_call (Ews, shc, cp, c, Zlength b, s, b).
           all: lazymatch goal with |- semax _ _ _ _ => idtac | _ =>
                  first [solve [entailer!] | solve [rep_lia] | solve [split; rep_lia]] end.
           idtac "AT_AFTERCALL".
           Intros r.
           forward.
           replace (data_at Ews (tarray tschar (Zlength b)) (map Vbyte s) cp)
             with (data_at Ews (tarray tschar (Zlength s)) (map Vbyte s) cp) by (rewrite Hls; reflexivity).
           assert (Hj := split2_data_at_Tarray_app (Zlength s) (Zlength s + 1) Ews tschar (map Vbyte s) [Vbyte Byte.zero] cp ltac:(list_solve) ltac:(list_solve)).
           sep_apply (derives_refl' _ _ (eq_sym Hj)). clear Hj.
           replace (map Vbyte s ++ [Vbyte Byte.zero]) with (map Vbyte (s ++ [Byte.zero])) by (rewrite map_app; reflexivity).
           Exists (Int.eq r Int.zero). entailer!.
           all: try (first [reflexivity | (unfold Int.eq; destruct (zeq _ _); reflexivity) | (destruct (Int.eq r Int.zero); reflexivity)]).
           all: rewrite map_app; apply derives_refl.
        -- forward. Exists false. entailer!.
        -- Intros b2.
           idtac "AT_B2".
           sep_apply (str_close k s cp hh (objlist objs ob)).
           forward_if (PROP ()
             LOCAL (temp _index (Vint (Int.repr idx)); temp _table t; temp _chars c;
                    temp _length (vint (Zlength b)); temp _hash (Vint h); gvars gv)
             SEP (data_at sht tTable (vint cnt, (vint cap, e)) t;
                  malloc_token Ews (tarray tEntry cap) e; data_at Ews (tarray tEntry cap) es e;
                  objlist objs ob; data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c)).
           ++ forward. { rewrite Ez. entailer!. } rewrite Ez.
              forward. Exists k. idtac "AT_RET".
              entailer!. unfold table_heap. rewrite if_false by auto. entailer!.
           ++ forward. entailer!.
    + idtac "AT_NEXT".
      forward. forward.
      assert (Hb := and_bound (Int.add (Int.repr idx) (Int.repr 1)) (cap - 1) ltac:(rep_lia)).
      rewrite sub_repr.
      Exists (Int.unsigned (Int.and (Int.add (Int.repr idx) (Int.repr 1)) (Int.repr (cap - 1)))).
      entailer!. rewrite Int.repr_unsigned. auto.
Qed.
