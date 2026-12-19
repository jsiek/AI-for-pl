(* resolveUpvalue, from the compiler group (split for the build's time limit). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.clox_lemmas Clox.objl_lemmas Clox.verif_scanner Clox.grp_compiler Clox.grp_compiler1b Clox.grp_compiler1c Clox.grp_compiler2.
Require Import Clox.ariadne_tactics.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

Lemma cfocus_cons_facts : forall gv U sh s base cs1 c h f n (c2 : val) h2 f2 n2 cs3 ccs L i j line ps t stk,
  cfocus gv U sh s base cs1 c h f n (((c2, h2), (f2, n2)) :: cs3) ccs L i j line ps t stk |-- !! isptr c2.
Proof.
  intros. unfold cfocus. change (cur_ptr (((c2, h2), (f2, n2)) :: cs3)) with c2.
  rewrite compilers_cons_open.
  Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
  sep_apply (comp_fc (cvalv (cur_ptr cs3) f2 (vint ty) locs (vint lc) ups (vint sd)) c2).
  Intros. apply prop_right.
  match goal with H : field_compatible tCompiler [] c2 |- _ => destruct H; auto end.
Qed.

Ltac vp := first [ apply data_at_valid_ptr; [apply top_share_nonidentity | simpl; lia]
  | apply sepcon_valid_pointer1; vp | apply sepcon_valid_pointer2; vp ].

Lemma cfocus_cons_valid : forall gv U sh s base cs1 c h f n (c2 : val) h2 f2 n2 cs3 ccs L i j line ps t stk,
  cfocus gv U sh s base cs1 c h f n (((c2, h2), (f2, n2)) :: cs3) ccs L i j line ps t stk |-- valid_pointer c2.
Proof.
  intros. unfold cfocus. change (cur_ptr (((c2, h2), (f2, n2)) :: cs3)) with c2.
  rewrite compilers_cons_open.
  Intros ty locs lc ups sd ar uc nm. Intros bs ls cap code lines vals vcap varr.
  vp.
Qed.

#[local] Hint Resolve cfocus_cons_valid : valid_pointer.

Ltac unfocus_tac :=
  match goal with |- context [cfocus ?gv ?U ?sh ?s ?base ?cs1 ?c ?h ?f ?n ?cs2 ?ccs ?L ?i ?j ?line ?ps ?t ?stk] =>
  match goal with |- context [fun_node gv U f ?ar ?uc ?nm ?bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
  match goal with |- context [data_at Tsh tCompiler (_, (_, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) c] =>
    sep_apply (cstate_unfocus gv U sh s base cs1 c h f n cs2 ccs L i j line ps t stk
      ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr ltac:(upre))
  end end end.

Lemma app_two {A : Type} (l1 l3 : list A) (x y : A) :
  l1 ++ x :: y :: l3 = (l1 ++ [x]) ++ y :: l3.
Proof. rewrite <- app_assoc. reflexivity. Qed.

Ltac focus_with E :=
  sep_apply E;
  let j := fresh "j" in let line := fresh "line" in let ps := fresh "ps" in
  let t := fresh "t" in let stk := fresh "stk" in let ty := fresh "ty" in
  let locs := fresh "locs" in let lc := fresh "lc" in let ups := fresh "ups" in
  let sd := fresh "sd" in let ar := fresh "ar" in let uc := fresh "uc" in
  let nm := fresh "nm" in let bs := fresh "bs" in let ls := fresh "ls" in
  let cap := fresh "cap" in let code := fresh "code" in let lines := fresh "lines" in
  let vals := fresh "vals" in let vcap := fresh "vcap" in let varr := fresh "varr" in
  Intros j line ps t stk ty locs lc ups sd; Intros ar uc nm bs ls cap code lines vals vcap varr;
  unfold cvalv.

Ltac focus_tac := focus_with cstate_focus.

Lemma chead_ok_upd_loc : forall gv U s base i n f c ty (locs : list (reptype tLocal)) lc ups sd ar uc bs
    r (x : reptype tLocal),
  chead_ok gv U s base i n f c ty locs lc ups sd ar uc bs -> 0 <= r < 256 ->
  (r < lc -> local_in gv s base x) -> loc_depth x = loc_depth (Znth r locs) ->
  chead_ok gv U s base i n f c ty (upd_Znth r locs x) lc ups sd ar uc bs.
Proof.
  unfold chead_ok. intros. decompose [and] H.
  repeat split; auto.
  - rewrite Zlength_upd_Znth. auto.
  - destruct (zeq r 0) as [-> | Hne].
    + rewrite upd_Znth_same by lia. congruence.
    + rewrite upd_Znth_diff by lia. auto.
  - intros a Ha. destruct (zeq a r) as [-> | Hne].
    + rewrite upd_Znth_same by lia. auto with zarith.
    + rewrite upd_Znth_diff by lia. auto.
Qed.

Ltac unfocus_tac_with tac :=
  match goal with |- context [cfocus ?gv ?U ?sh ?s ?base ?cs1 ?c ?h ?f ?n ?cs2 ?ccs ?L ?i ?j ?line ?ps ?t ?stk] =>
  match goal with |- context [fun_node gv U f ?ar ?uc ?nm ?bs ?ls ?cap ?code ?lines ?vals ?vcap ?varr] =>
  match goal with |- context [data_at Tsh tCompiler (_, (_, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) c] =>
    sep_apply (cstate_unfocus gv U sh s base cs1 c h f n cs2 ccs L i j line ps t stk
      ty locs lc ups sd ar uc nm bs ls cap code lines vals vcap varr
      ltac:(split; [eassumption | split; [eassumption | split; [eassumption | tac]]]))
  end end end.

Ltac loc_cap_tac r :=
  let Hlt := fresh "Hlt" in intros Hlt;
  match goal with |- context [@Znth ?A ?d r ?l] =>
  match goal with H : forall a, 0 <= a < _ -> local_in ?gv ?s ?base (Znth a l) |- _ =>
    let Hl := fresh "Hl" in assert (Hl := H r ltac:(lia));
    change (local_in gv s base (@Znth A d r l)) in Hl;
    unfold local_in in Hl |- *;
    destruct (@Znth A d r l) as [?nm0 [?d0 ?cp0]]; cbn [fst snd] in Hl |- *;
    let Hl1 := fresh in let Hl2 := fresh in let Hl3 := fresh in
    destruct Hl as [Hl1 [Hl2 Hl3]];
    split; [exact Hl1 | split; [exact Hl2 | first [right; reflexivity | left; reflexivity | auto]]]
  end end.

Lemma body_resolveUpvalue : semax_body Vprog Gprog f_resolveUpvalue resolveUpvalue_spec.
Proof.
  start_function.
  destruct (in_cs_split c cs H) as [cs1 [h [f [n [cs2 ->]]]]].
  focus_tac.
  destruct cs2 as [|[[c2 h2] [f2 n2]] cs3].
  { change (cur_ptr []) with nullval.
    forward.
    all: try solve [entailer!].
    forward_if.
    - unfocus_tac. forward. Exists (-1). entailer!.
    - dead_br. }
  change (cur_ptr (((c2, h2), (f2, n2)) :: cs3)) with c2.
  assert_PROP (isptr c2) as Pc2 by (sep_apply cfocus_cons_facts; entailer!).
  forward.
  all: try solve [entailer!; destruct c2; try contradiction; simpl; auto].
  forward_if.
  { destruct c2; try contradiction; dead_br. }
  forward.
  unfocus_tac.
  forward_call (gv, U, sh, s, base, cs1 ++ ((c, h), (f, n)) :: ((c2, h2), (f2, n2)) :: cs3, ccs, L, i, c2, t, ot).
  { unfold cptrs; rewrite map_app, in_app_iff. right. simpl. auto. }
  Intros r.
  forward.
  forward_if.
  - focus_tac. forward. unfocus_tac.
    rewrite app_two.
    focus_with (cstate_focus gv U sh s base (cs1 ++ [((c, h), (f, n))]) c2 h2 f2 n2 cs3 ccs L i).
    match goal with H : chead_ok _ _ _ _ _ _ f2 _ _ _ _ _ _ _ _ _ |- _ =>
      let Hz := fresh "Hz" in assert (Hz := H); unfold chead_ok in Hz; decompose [and] Hz end.
    assert (Hr : 0 <= r < 256) by (assert (r <> -1) by (intro; subst; contradiction); lia).
    forward.
    match goal with |- context [data_at Tsh tCompiler (_, (_, (vint ?ty, (?locs, (vint ?lc, (?ups, vint ?sd)))))) c2] =>
      match goal with |- context [fun_node gv U f2 ?ar ?uc _ ?bs _ _ _ _ _ _ _] =>
      assert (Hck : chead_ok gv U s base i n2 f2 (c2, h2) ty locs lc ups sd ar uc bs) end end.
    { eapply chead_ok_upd_loc. eassumption. lia. loc_cap_tac r.
      unfold loc_depth. first [reflexivity | destruct (Znth r _) as [? [? ?]]; reflexivity]. }
    unfocus_tac_with ltac:(exact Hck).
    rewrite <- app_two.
    forward_call (gv, U, sh, s, base, cs1 ++ ((c, h), (f, n)) :: ((c2, h2), (f2, n2)) :: cs3, ccs, L, i, c, r, true).
    { entailer!. simpl. rewrite ?zext_small by rep_lia. reflexivity. }
    all: try solve [split; [unfold cptrs; rewrite map_app, in_app_iff; right; simpl; auto | rep_lia]
                   | unfold cptrs; rewrite map_app, in_app_iff; right; simpl; auto | rep_lia].
    Intros r'. forward. Exists r'. entailer!.
  - focus_tac. forward.
    all: try solve [entailer!; destruct c2; try contradiction; simpl; auto].
    unfocus_tac.
    forward_call (gv, U, sh, s, base, cs1 ++ ((c, h), (f, n)) :: ((c2, h2), (f2, n2)) :: cs3, ccs, L, i, c2, t, ot).
    { unfold cptrs; rewrite map_app, in_app_iff. right. simpl. auto. }
    Intros u.
    forward.
    forward_if.
    + assert (Hu : 0 <= u < 256) by (assert (u <> -1) by (intro; subst; contradiction); lia).
      forward_call (gv, U, sh, s, base, cs1 ++ ((c, h), (f, n)) :: ((c2, h2), (f2, n2)) :: cs3, ccs, L, i, c, u, false).
      { entailer!. simpl. rewrite ?zext_small by rep_lia. reflexivity. }
      all: try solve [split; [unfold cptrs; rewrite map_app, in_app_iff; right; simpl; auto | rep_lia]
                     | unfold cptrs; rewrite map_app, in_app_iff; right; simpl; auto | rep_lia].
      Intros r'. forward. Exists r'. entailer!.
    + forward. Exists (-1). entailer!.
Qed.
