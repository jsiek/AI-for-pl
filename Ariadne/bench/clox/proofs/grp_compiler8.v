(* declareVariable and resolveLocal, from the compiler group: the loops
   over a compiler's locals that compare a name with each local's name. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner.
Require Import Clox.ariadne_tactics.
Require Import Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* ---------- the text of a local's name ---------- *)

Lemma tok_chars_text : forall gv shs shl s base t o, Zlength s < Int.max_signed ->
  tok_text gv s base t o ->
  exists l bs shx, tok_len t = vint l /\ Zlength bs = l /\ 0 <= l < Int.max_signed /\
    (shx = shs \/ shx = shl) /\
    (cstring shs s base * lits_sh shl gv |--
     data_at shx (tarray tschar l) (map Vbyte bs) (tok_start t) *
     (data_at shx (tarray tschar l) (map Vbyte bs) (tok_start t) -* cstring shs s base * lits_sh shl gv)).
Proof.
  intros gv shs shl s base [ty [st [len ln]]] o Hs Ht.
  apply (tok_chars gv shs shl s base (vint 0, (st, (len, vint 0))) o Hs).
  unfold tok_src. split; [exists 0; split; [reflexivity | lia] |].
  split; [simpl; auto | exact Ht].
Qed.

Lemma local_facts : forall gv s base (l : reptype tLocal), local_in gv s base l ->
  (exists o, tok_text gv s base (fst l) o) /\ (exists x, fst (snd l) = Vint x).
Proof.
  intros gv s base [nm [d cp]] [Ht [Hd _]]. split; [exact Ht |]. simpl.
  destruct d; simpl in Hd; try contradiction; eauto.
Qed.

(* ---------- a local of a compiler, and its name ---------- *)

Lemma loc_focus : forall (en f ty : val) (locs : list (reptype tLocal)) (lc : val)
    (ups : list (reptype tUpv)) (sd c : val) (k : Z),
  0 <= k < 256 -> Zlength locs = 256 ->
  data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c |--
  data_at Tsh tLocal (Znth k locs) (loc_addr c k) *
  (data_at Tsh tLocal (Znth k locs) (loc_addr c k) -*
   data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c).
Proof.
  intros. unfold loc_addr.
  assert_PROP (field_compatible tCompiler [] c) as FC by entailer!.
  unfold_data_at (data_at Tsh tCompiler (cvalv en f ty locs lc ups sd) c).
  rewrite (field_at_data_at Tsh tCompiler (DOT _locals)).
  assert_PROP (field_compatible (tarray tLocal 256) [] (field_address tCompiler (DOT _locals) c))
    as FCl by entailer!.
  rewrite (focus_elem Tsh tLocal 256 k locs) by (auto; lia).
  cancel.
  repeat rewrite <- wand_sepcon_adjoint.
  cancel.
Qed.

Lemma name_focus : forall sh (l : reptype tLocal) p,
  data_at sh tLocal l p |--
  data_at sh tToken (fst l) p * (data_at sh tToken (fst l) p -* data_at sh tLocal l p).
Proof.
  intros.
  assert_PROP (field_compatible tLocal [] p) as FC by entailer!.
  assert (HN : field_address tLocal (DOT _name) p = p).
  { rewrite field_address_offset by auto with field_compatible. simpl.
    apply isptr_offset_val_zero. destruct FC; auto. }
  unfold_data_at (data_at sh tLocal l p).
  rewrite (field_at_data_at sh tLocal (DOT _name)). simpl nested_field_type. rewrite HN.
  cancel.
  rewrite <- wand_sepcon_adjoint.
  cancel.
Qed.

(* ---------- the pieces of the state the comparison reads ---------- *)

Lemma vmw_lits : forall gv U L js t stk,
  vmw gv U L js t stk |-- lits gv * (lits gv -* vmw gv U L js t stk).
Proof.
  intros. unfold vmw. cancel. rewrite <- wand_sepcon_adjoint. cancel.
Qed.

Lemma cfocus_open : forall gv U sh s base cs1 c h f n cs2 ccs L i j line ps t stk,
  cfocus gv U sh s base cs1 c h f n cs2 ccs L i j line ps t stk |--
  data_at Ews tParser ps (gv _parser) * cstring sh s base * lits gv *
  (data_at Ews tParser ps (gv _parser) * cstring sh s base * lits gv -*
   cfocus gv U sh s base cs1 c h f n cs2 ccs L i j line ps t stk).
Proof.
  intros. unfold cfocus, vmw. cancel. rewrite <- wand_sepcon_adjoint. cancel.
Qed.

Lemma tok_arg_prev : forall gv s base (ps : reptype tParser),
  data_at Ews tParser ps (gv _parser) |--
  data_at Ews tParser ps (gv _parser) *
  tok_arg gv s base (field_address tParser (DOT _previous) (gv _parser)) None.
Proof. intros. unfold tok_arg. entailer!. Qed.

(* the two tokens identifiersEqual compares and their texts, with the
   rest of the state back by a wand *)
Lemma ident_core : forall gv s base sh (ps : reptype tParser) i j t ot
    (nb : reptype tToken) q ob,
  readable_share sh -> Zlength s < Int.max_signed -> parser_in gv s base true true i j ps ->
  isptr base -> (forall id s', In (id, s') lit_table -> isptr (gv id)) ->
  tok_text gv s base nb ob ->
  tok_arg gv s base t ot * data_at Ews tParser ps (gv _parser) * cstring sh s base * lits gv *
  data_at Tsh tToken nb q
  |-- EX sha : share, EX ta : val, EX sa : val, EX lna : val, EX ba : list byte,
      EX bb : list byte, EX sca : share, EX scb : share,
   !! (readable_share sha /\ readable_share sca /\ readable_share scb /\
       Zlength ba <= Int.max_signed /\ Zlength bb <= Int.max_signed) &&
   (data_at sha tToken (ta, (sa, (vint (Zlength ba), lna))) t *
    data_at Tsh tToken (fst nb, (fst (snd nb), (vint (Zlength bb), snd (snd (snd nb))))) q *
    data_at sca (tarray tschar (Zlength ba)) (map Vbyte ba) sa *
    data_at scb (tarray tschar (Zlength bb)) (map Vbyte bb) (fst (snd nb)) *
    (data_at sha tToken (ta, (sa, (vint (Zlength ba), lna))) t *
     data_at Tsh tToken (fst nb, (fst (snd nb), (vint (Zlength bb), snd (snd (snd nb))))) q *
     data_at sca (tarray tschar (Zlength ba)) (map Vbyte ba) sa *
     data_at scb (tarray tschar (Zlength bb)) (map Vbyte bb) (fst (snd nb)) -*
     tok_arg gv s base t ot * data_at Ews tParser ps (gv _parser) * cstring sh s base * lits gv *
     data_at Tsh tToken nb q)).
Proof.
  intros gv s base sh ps i j t ot nb q ob Hsh Hs Hp Hb Hl Hnb.
  sep_apply (tok_arg_open gv s base t ot ps i j Hp Hb Hl).
  Intros sha tv.
  match goal with H : exists o, tok_src _ _ _ tv o |- _ => destruct H as [o Ho] end.
  destruct (VST.veric.slice.split_readable_share sh Hsh) as [sh1 [sh2 [R1 [R2 J]]]].
  destruct (VST.veric.slice.split_readable_share Ers readable_Ers) as [l1 [l2 [Q1 [Q2 K]]]].
  rewrite <- (cstring_share_join sh1 sh2 sh s base J).
  change (lits gv) with (lits_sh Ers gv).
  rewrite <- (lits_sh_join l1 l2 Ers gv K).
  destruct (tok_chars gv sh1 l1 s base tv o Hs Ho) as [la [ba [shx [Hla [Hba [Hlar [Hshx Hent1]]]]]]].
  destruct (tok_chars_text gv sh2 l2 s base nb ob Hs Hnb) as [lb [bb [shy [Hlb [Hbb [Hlbr [Hshy Hent2]]]]]]].
  destruct tv as [ta [sa [lena lna]]]. destruct nb as [tb [sb [lenb lnb]]].
  unfold tok_len, tok_start in *. cbn [fst snd] in *. subst lena lenb la lb.
  sep_apply Hent1. sep_apply Hent2.
  Exists sha ta sa lna ba bb shx shy.
  rewrite prop_true_andp
    by (split; [auto | split; [destruct Hshx as [-> | ->]; auto |
         split; [destruct Hshy as [-> | ->]; auto | split; lia]]]).
  cancel.
  rewrite <- wand_sepcon_adjoint.
  sep_apply (modus_ponens_wand (data_at shx (tarray tschar (Zlength ba)) (map Vbyte ba) sa)).
  sep_apply (modus_ponens_wand (data_at shy (tarray tschar (Zlength bb)) (map Vbyte bb) sb)).
  sep_apply (modus_ponens_wand (data_at sha tToken (ta, (sa, (vint (Zlength ba), lna))) t)).
  cancel.
Qed.

Lemma cstate_lits_ptr : forall gv U sh s base cs ccs L pv cv i,
  cstate gv U sh s base cs ccs L pv cv i |--
  !! (forall id s', In (id, s') lit_table -> isptr (gv id)).
Proof.
  intros. unfold cstate. Intros j line ps t stk. sep_apply vmw_lits_isptr. entailer!.
Qed.

(* ---------- tactics ---------- *)

Ltac lfocus k :=
  match goal with |- context [@data_at _ Tsh tCompiler (?en, (?f0, (?ty0, (?locs0, (?lc0, (?ups0, ?sd0)))))) ?cp] =>
    sep_apply (loc_focus en f0 ty0 locs0 lc0 ups0 sd0 cp k ltac:(lia) ltac:(assumption)) end; Intros.

Ltac use_wand := match goal with |- context [(?P -* ?Q)] => sep_apply (modus_ponens_wand P Q) end; Intros.

Ltac rfocus_tac :=
  sep_apply cstate_focus;
  let j := fresh "j" in let line := fresh "line" in let ps := fresh "ps" in
  let t := fresh "t" in let stk := fresh "stk" in let ty := fresh "ty" in
  let locs := fresh "locs" in let lc := fresh "lc" in let ups := fresh "ups" in
  let sd := fresh "sd" in let ar := fresh "ar" in let uc := fresh "uc" in
  let nm := fresh "nm" in let bs := fresh "bs" in let ls := fresh "ls" in
  let cap := fresh "cap" in let code := fresh "code" in let lines := fresh "lines" in
  let vals := fresh "vals" in let vcap := fresh "vcap" in let varr := fresh "varr" in
  Intros j line ps t stk ty locs lc ups sd; Intros ar uc nm bs ls cap code lines vals vcap varr;
  unfold cvalv; chead_facts; hinfo_eq.

Ltac depth_tc := match goal with H : fst (snd ?l) = Vint _ |- _ =>
  solve [entailer!; destruct l as [? [? ?]]; simpl in *; subst; simpl; auto] end.
Ltac fwd_depth := forward; [ try depth_tc .. ].

Ltac rupre := split; [eassumption | split; [eassumption | split; [eassumption | eassumption]]].

Ltac runfocus_tac :=
  match goal with |- context [cfocus ?gv ?U ?sh ?s ?base ?cs1 ?c ?h ?f ?n ?cs2 ?ccs ?L ?i ?j ?line ?ps ?t ?stk] =>
  match goal with |- context [fun_node gv U f ?ar ?uc ?nm ?bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
  match goal with |- context [data_at Tsh tCompiler (_, (_, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) c] =>
    sep_apply (cstate_unfocus gv U sh s base cs1 c h f n cs2 ccs L i j line ps t stk
      ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr ltac:(rupre))
  end end end.

(* ---------- resolveLocal ---------- *)

Lemma body_resolveLocal : semax_body Vprog Gprog f_resolveLocal resolveLocal_spec.
Proof.
  start_function.
  destruct (in_cs_split c cs H) as [cs1 [h [f [n [cs2 ->]]]]].
  destruct h as [hd [hlc ha]].
  rfocus_tac.
  forward. forward.
  runfocus_tac.
  forward_loop (EX k : Z,
      PROP (-1 <= k < hlc)
      LOCAL (temp _i (vint k); temp _compiler c; temp _name t; gvars gv)
      SEP (cstate gv U sh s base (cs1 ++ ((c, (hd, (hlc, ha))), (f, n)) :: cs2) ccs L true true i;
           tok_arg gv s base t ot))
    continue: (EX k : Z,
      PROP (0 <= k < hlc)
      LOCAL (temp _i (vint k); temp _compiler c; temp _name t; gvars gv)
      SEP (cstate gv U sh s base (cs1 ++ ((c, (hd, (hlc, ha))), (f, n)) :: cs2) ccs L true true i;
           tok_arg gv s base t ot))
    break: (PROP ()
      LOCAL (temp _compiler c; temp _name t; gvars gv)
      SEP (cstate gv U sh s base (cs1 ++ ((c, (hd, (hlc, ha))), (f, n)) :: cs2) ccs L true true i;
           tok_arg gv s base t ot)).
  { Exists (hlc - 1). entailer!. }
  { Intros k.
    forward_if (PROP (0 <= k)
      LOCAL (temp _i (vint k); temp _compiler c; temp _name t; gvars gv)
      SEP (cstate gv U sh s base (cs1 ++ ((c, (hd, (hlc, ha))), (f, n)) :: cs2) ccs L true true i;
           tok_arg gv s base t ot)).
    { forward. entailer!. }
    { forward. entailer!. }
    Intros.
    assert_PROP (forall id s', In (id, s') lit_table -> isptr (gv id)) as Hlits
      by (sep_apply cstate_lits_ptr; entailer!).
    rfocus_tac.
    match goal with |- context [@data_at _ Tsh tCompiler (_, (_, (_, (?l0, _)))) c] => rename l0 into lk end.
    assert_PROP (field_compatible tCompiler [] c /\
        field_compatible (tarray tLocal 256) [] (field_address tCompiler (DOT _locals) c)) as FCs.
    { match goal with |- context [@data_at _ Tsh tCompiler ?v c] =>
        sep_apply (comp_fc v c) end. entailer!. }
    destruct FCs as [FCc FCl].
    forward.
    match goal with |- context [temp _local ?v] => assert_PROP (v = loc_addr c k) as Eloc end.
    { entailer!. unfold loc_addr. rewrite arr_field_address by (auto; lia).
      rewrite field_address_offset by auto with field_compatible.
      destruct c; try contradiction. simpl. f_equal. rewrite Ptrofs.add_assoc. f_equal.
      rewrite ptrofs_add_repr. reflexivity. }
    rewrite Eloc.
    match goal with Hl : forall a, 0 <= a < hlc -> local_in _ _ _ (Znth a lk) |- _ =>
      destruct (local_facts _ _ _ _ (Hl k ltac:(lia))) as [[ob Hob] [x Hx]] end.
    lfocus k.
    sep_apply (name_focus Tsh (Znth k lk) (loc_addr c k)). Intros.
    sep_apply cfocus_open. Intros.
    assert_PROP (isptr base) as Hb.
    { unfold cstring. Intros.
      sep_apply (data_at_local_facts sh (tarray tschar (Zlength s + 1))). Intros.
      match goal with H : field_compatible _ _ base |- _ => destruct H end.
      entailer!. }
    match goal with Hs : scanner_ok _ _ _ _ |- _ =>
      assert (Hsl : Zlength s < Int.max_signed) by (unfold scanner_ok in Hs; tauto) end.
    match goal with |- context [data_at Ews tParser ?ps (gv _parser)] =>
    match goal with Hp : parser_in _ _ _ true true _ _ ps |- _ =>
      sep_apply (ident_core gv s base sh ps i _ t ot (fst (Znth k lk)) (loc_addr c k) ob
                   ltac:(assumption) Hsl Hp Hb Hlits Hob) end end.
    Intros sha ta sa lna ba bb sca scb.
    forward_call (sha, Tsh, t, loc_addr c k, ta, fst (fst (Znth k lk)), sa,
                  fst (snd (fst (Znth k lk))), lna, snd (snd (snd (fst (Znth k lk)))),
                  ba, bb, sca, scb).
    { entailer!.
      assert (Hl : isptr (loc_addr c k))
        by (match goal with H : field_compatible tToken _ (loc_addr c k) |- _ => destruct H; auto end).
      destruct (loc_addr c k); try contradiction.
      simpl. rewrite ?Ptrofs.add_zero. reflexivity. }
    use_wand. use_wand. use_wand. use_wand.
    unfold cvalv.
    runfocus_tac.
    forward_if.
    - rfocus_tac.
      match goal with |- context [@data_at _ Tsh tCompiler (_, (_, (_, (?l0, _)))) c] => rename l0 into lk2 end.
      match goal with Hl : forall a, 0 <= a < hlc -> local_in _ _ _ (Znth a lk2) |- _ =>
        destruct (local_facts _ _ _ _ (Hl k ltac:(lia))) as [_ [x2 Hx2]] end.
      lfocus k.
      fwd_depth.
      use_wand. unfold cvalv.
      runfocus_tac.
      forward_if (PROP ()
        LOCAL (temp _i (vint k); temp _compiler c; temp _name t; gvars gv)
        SEP (cstate gv U sh s base (cs1 ++ ((c, (hd, (hlc, ha))), (f, n)) :: cs2) ccs L true true i;
             tok_arg gv s base t ot)).
      + call_error. entailer!.
      + forward. entailer!.
      + forward. Exists k. entailer!.
    - forward. Exists k. entailer!. }
  { Intros k. forward. Exists (k - 1). entailer!. }
  forward. Exists (-1). entailer!.
Qed.

(* ---------- declareVariable ---------- *)

(* the opened head, its hinfo matched to the fields (as open_h, close_h
   of grp_compiler4.v) *)
Ltac hopen := open_head; chead_facts; hinfo_eq; simpl fst in *.

Ltac hclose :=
  match goal with |- context [@data_at _ Tsh tCompiler (?enc, (?f, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) ?cp] =>
  match goal with H : chead_ok ?gv ?U ?s ?base ?i ?n f ?c ty locs lc ups sd ?ar ?uc ?bs |- _ =>
  match goal with |- context [data_at Ews tParser ?ps (gv _parser)] =>
  match goal with |- context [scanner_at gv base i ?j ?line] =>
  match goal with |- context [cstring ?sh s base] =>
  match goal with |- context [compilers gv U s base i ?cs _] =>
  match goal with |- context [classes ?ccs _] =>
  match goal with |- context [vmw gv U (f :: fns cs ++ ?L) [] ?t ?stk] =>
  match goal with |- context [fun_node gv U f ar uc ?nm bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
  match goal with Hp : parser_in gv s base ?pv ?cv i j ps |- _ =>
    sep_apply (cstate_close1p gv U sh s base c f n cs ccs L pv cv i
      j line ps t stk ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr); auto
  end end end end end end end end end end.

Lemma body_declareVariable : semax_body Vprog Gprog f_declareVariable declareVariable_spec.
Proof.
  start_function.
  hopen.
  forward. forward.
  forward_if.
  {
    assert (Hd0 : d = 0).
    { match goal with Hs : scanner_ok _ _ _ _ |- _ => pose proof Hs as Hs'; unfold scanner_ok in Hs' end.
      match goal with H : Int.repr d = Int.repr 0 |- _ =>
        apply repr_inj_signed in H; [exact H | rep_lia | rep_lia] end. }
    hclose. forward. Exists lc. entailer!. all: intros; lia. }
  forward. forward. forward. forward.
  match goal with |- context [data_at Ews tParser ?ps (gv _parser)] =>
    sep_apply (tok_arg_prev gv s base ps) end. Intros.
  hclose.
  forward_loop (EX k : Z,
      PROP (-1 <= k < lc)
      LOCAL (temp _i (vint k); temp _name (field_address tParser (DOT _previous) (gv _parser)); gvars gv)
      SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i;
           tok_arg gv s base (field_address tParser (DOT _previous) (gv _parser)) None))
    continue: (EX k : Z,
      PROP (0 <= k < lc)
      LOCAL (temp _i (vint k); temp _name (field_address tParser (DOT _previous) (gv _parser)); gvars gv)
      SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i;
           tok_arg gv s base (field_address tParser (DOT _previous) (gv _parser)) None))
    break: (PROP ()
      LOCAL (temp _name (field_address tParser (DOT _previous) (gv _parser)); gvars gv)
      SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i;
           tok_arg gv s base (field_address tParser (DOT _previous) (gv _parser)) None)).
  { Exists (lc - 1). entailer!. }
  { Intros k.
    forward_if (PROP (0 <= k)
      LOCAL (temp _i (vint k); temp _name (field_address tParser (DOT _previous) (gv _parser)); gvars gv)
      SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i;
           tok_arg gv s base (field_address tParser (DOT _previous) (gv _parser)) None)).
    { forward. entailer!. }
    { forward. entailer!. }
    Intros.
    assert_PROP (forall id s', In (id, s') lit_table -> isptr (gv id)) as Hlits
      by (sep_apply cstate_lits_ptr; entailer!).
    hopen.
    match goal with |- context [@data_at _ Tsh tCompiler (_, (_, (_, (?l0, _)))) c] => rename l0 into lk end.
    assert_PROP (field_compatible tCompiler [] c /\
        field_compatible (tarray tLocal 256) [] (field_address tCompiler (DOT _locals) c)) as FCs.
    { match goal with |- context [@data_at _ Tsh tCompiler ?v c] =>
        sep_apply (comp_fc v c) end. entailer!. }
    destruct FCs as [FCc FCl].
    forward. forward.
    match goal with |- context [temp _local ?v] => assert_PROP (v = loc_addr c k) as Eloc end.
    { entailer!. unfold loc_addr. rewrite arr_field_address by (auto; lia).
      rewrite field_address_offset by auto with field_compatible.
      destruct c; try contradiction. simpl. f_equal. rewrite Ptrofs.add_assoc. f_equal.
      rewrite ptrofs_add_repr. reflexivity. }
    rewrite Eloc.
    match goal with Hl : forall a, 0 <= a < lc -> local_in _ _ _ (Znth a lk) |- _ =>
      destruct (local_facts _ _ _ _ (Hl k ltac:(lia))) as [[ob Hob] [x Hx]] end.
    lfocus k. fwd_depth. use_wand. unfold cvalv.
    match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
      forward_if (EX v : val, PROPx (tc_val tint v :: P) (LOCALx (temp _t'1 v :: Q) (SEPx R))) end.
    { lfocus k. fwd_depth. use_wand. unfold cvalv.
      forward. forward. forward.
      match goal with |- context [temp _t'1 ?v] => Exists v end.
      entailer!.
      all: destruct (Int.lt _ _); simpl; auto. }
    { forward. Exists (Vint Int.zero). entailer!. }
    Intros v.
    match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
      forward_if (PROPx P (LOCALx Q (SEPx R))) end.
    { hclose. forward. entailer!. }
    { forward. entailer!. }
    lfocus k.
    sep_apply (name_focus Tsh (Znth k lk) (loc_addr c k)). Intros.
    match goal with |- context [vmw ?gv ?U ?L ?js ?t ?stk] => sep_apply (vmw_lits gv U L js t stk) end. Intros.
    assert_PROP (isptr base) as Hb.
    { unfold cstring. Intros.
      sep_apply (data_at_local_facts sh (tarray tschar (Zlength s + 1))). Intros.
      match goal with H : field_compatible _ _ base |- _ => destruct H end.
      entailer!. }
    match goal with Hs : scanner_ok _ _ _ _ |- _ =>
      assert (Hsl : Zlength s < Int.max_signed) by (unfold scanner_ok in Hs; tauto) end.
    match goal with |- context [data_at Ews tParser ?ps (gv _parser)] =>
    match goal with Hp : parser_in _ _ _ true true _ _ ps |- _ =>
      sep_apply (ident_core gv s base sh ps i _ (field_address tParser (DOT _previous) (gv _parser))
                   None (fst (Znth k lk)) (loc_addr c k) ob
                   ltac:(assumption) Hsl Hp Hb Hlits Hob) end end.
    Intros sha ta sa lna ba bb sca scb.
    forward_call (sha, Tsh, field_address tParser (DOT _previous) (gv _parser), loc_addr c k,
                  ta, fst (fst (Znth k lk)), sa,
                  fst (snd (fst (Znth k lk))), lna, snd (snd (snd (fst (Znth k lk)))),
                  ba, bb, sca, scb).
    { entailer!.
      assert (Hl : isptr (loc_addr c k))
        by (match goal with H : field_compatible tToken _ (loc_addr c k) |- _ => destruct H; auto end).
      destruct (loc_addr c k); try contradiction.
      simpl. rewrite ?Ptrofs.add_zero. reflexivity. }
    use_wand. use_wand. use_wand. use_wand.
    unfold cvalv. fold (fns cs ++ L).
    hclose.
    forward_if.
    - call_error. Exists k. entailer!.
    - forward. Exists k. entailer!. }
  { Intros k. forward. Exists (k - 1). entailer!. }
  forward_call (gv, U, sh, s, base, c, d, lc, a, f, n, cs, ccs, L, i,
                field_address tParser (DOT _previous) (gv _parser), @None (reptype tToken)).
  Intros lc'. Exists lc'. unfold tok_arg. entailer!.
Qed.
