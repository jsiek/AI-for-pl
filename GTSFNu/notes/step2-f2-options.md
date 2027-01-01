# Step 2, finding F2: options A and B (paper check)

> Written for an earlier form of the relation, with `seals`, `desc`,
> `rseal` and the guard `G` (`proof/LR` at commit `fa4717d7`).  The
> current form is in [overview.md](overview.md), Section 10.

Status: done on paper (2026-12-16).  Nothing here is machine-checked.
Each claim is marked **[hand]** (checked by hand against the rules and
the definitions in `proof/LR/{Relation,World,WorldProps,Desc}.agda` on
`gtsfnu-step-2`) or **[sketch]** (the shape of a proof, not a proof).

Sources: F2 (now in [overview.md](overview.md), Section 10), Step 2
and Decisions
in [plan.md](plan.md), [step2-paper-check.md](step2-paper-check.md),
and Step 1a's clauses on `origin/main` (`proof/LR/Relation.agda`,
`allPair`, `allOnly`).


## Verdict

Both options, as stated (a change to the left-only clause only), fail,
on one program pair, C1 below: they repair case 6, which makes case 7's
hypothesis true for C1 while its goal stays false.  The failure is not
in the left-only clause but in who chooses a new left name's **tag**:
Step 2 lets the clause's consumer fix it, to the leaf (`(just β, E)` in
`pairW`, `(nothing, E)` in `onlyW`); Step 1a let the producer choose it
(`Arrive`'s `tags`, since the clause's own run allocated the name).

The fix that passes every check here is **A+**: in every `∀` clause
(pair, left-only, guarded left-only, dead) the consumer still supplies
the new names and the leaf entry, and the producer supplies the new
left name's tag, `Σ[ t ∈ Tag … ]`.  It removes case 7's tag-irrelevance
lemma, needs no new definition, and keeps the semantic leaves, the codes
and the left-name machinery deleted.  **B+** (the same choice made by
`Arrive`, after the run) also passes, at the price of an `ℰ` variant
and its lemma family.  Recommendation: A+.


## The programs

**P1, F2's pair** (source):

    mp   (ΛX. λx:X. (x : ★)) [ℕ] 3
    lp   ((ΛY. λy:Y. (y : ★)) : ★ → ★) 3

    mp   … —→[α:=ℕ] … —↠  3 ⟨α♯⟩ ⟨α!⟩
    lp   … —→[β₁:=★] U = (λy. y ⟨β₁!⟩) ⟨β₁♯ → id_★⟩
         U · 3 ⟨ℕ!⟩  —↠  3 ⟨ℕ!⟩ ⟨β₁♯⟩ ⟨β₁!⟩

At `★ ⊑ ★` the results are related exactly when α's tag accepts a right
value tagged by `β₁`: `(just β₁, seals α [] [rseal β₁] (ι⊑★))`, or the
equivalent `(nothing, seals α [] [rtag β₁, rseal β₁] (ι⊑★))`.  But the
argument pair `3 ⟨α♯⟩` against `3 ⟨ℕ!⟩` at `X ⊑ ★` needs the **leaf**
`seals α [] [] (ι⊑★)`.  So leaf and tag must differ.  **[hand]**

**C1, P1 cast once more** (source):

    mp   (((ΛX. λx:X. (x : ★)) : ∀X. X → ★) : ∀X. X → ★) [ℕ] 3
    lp   (((ΛY. λy:Y. (y : ★)) : ★ → ★)    : ∀Y. Y → ★) [ℕ] 3

`mp ⊑ lp`: the first ascriptions are at `∀X. X→★ ⊑ ★→★` (`∀⊑`), the
second at `∀X. X→★ ⊑ ∀Y. Y→★` (`∀⊑∀`); the bodies differ only in
names.  The lp's second cast is `νY. (Y! → id_★)` (GenSafe: `★→★ ≠ ★`,
body `c → d`).  **[hand]**

    lp   … —→[β₁:=★]  U                                     as in P1
         U ⟨νY. (Y! → id_★)⟩                                a value
         να:=ℕ. (U ⟨νY. …⟩) α ⟨α♯ → id_★⟩
         —→[β₂:=ℕ]  (U ⟨νY. …⟩) β₂ ⟨β₂♯ → id_★⟩             ν-step
         —→  U ⟨β₂! → id_★⟩ ⟨β₂♯ → id_★⟩                    β-ν•
         · 3  —↠  3 ⟨β₂♯⟩ ⟨β₂!⟩ ⟨β₁♯⟩ ⟨β₁!⟩
    mp   —→[α:=ℕ] … —↠  3 ⟨α♯⟩ ⟨α!⟩

Both are values, so the guarantee holds.  The `•⊑•` consumer
(`tyAppPair`) pairs `α` with `β₂` (both instantiate at `ℕ`), with leaf
`seals α [] [rseal β₂] (ι⊑ι)`.  The final `★ ⊑ ★` check needs α's tag
to accept a right value tagged `β₁`:
`(just β₁, seals α [] [rseal β₁, rtag β₂, rseal β₂] (ι⊑ι))`.  `pairW`
tags `α` by `(just β₂, …)`, whose `IsInjVarᴿ β₂` is false of
`… ⟨β₁!⟩`.  **[hand]**


## Option A, as stated, and its refinements

**A-literal.**  The clause quantifies over the source's precision of
the type argument (`ℕ ⊑ ★`), and the producer chooses α's entry, used
as both leaf and tag (as `onlyW` does now).  On P1 no single entry
works: `seals α [] [] (ι⊑★)` fails the result (F2), and
`seals α [] [rtag β₁, rseal β₁] (ι⊑★)` fails the reveal's argument
(`conO` in `proof/LR/TyAppReveal`: `3` against `3 ⟨ℕ!⟩` at `ι⊑★` must
give `3 ⟨α♯⟩` against `3 ⟨ℕ!⟩` at the leaf, and `3 ⟨ℕ!⟩` has no
`β₁` wrappers).  **[hand]**  A-literal fails.

Quantifying over the precision `q` alone is also too narrow for the
other consumers: case 7 gives the hypothesis the leaf
`seals α Xs (rtag β ∷ rseal β ∷ Ys) c` (its right values pass the
right's `β!` first), and case 6 gives its pair hypothesis
`seals α Xs (rseal β₁ ∷ Ys) c`.  So the leaf stays a consumer-chosen
`OnlyEntry` / `PairEntry`, as now.  **[hand]**

**A (left-only clause).**  The consumer supplies the leaf `E`, as now;
the producer supplies α's tag:

    allOnly d n p w δ Vl Vr =
      ∀ e le (no : NewOnly w′) → Σ[ t ∈ Tag (suc (ΔL w′)) (ΔR w′) ]
        ℰᵍ d n′ (onlyW w′ no t) (… extOnlyI (＇ 0) (entryᴼ no) …)
          (Vl′ •) Vr′

with `onlyW w no t` tagging variable 0 by `t` (`newTags w id↪ᵗ t`).
`allOnlyG` the same.

**A+ (every `∀` clause).**  The same `Σ[ t ∈ Tag … ]` in `allPair` and
`allDead`, with `pairW w np t` tagging α by `t` instead of
`(just (βᴺ np), entryᴺ np)`.


## Option B, in Step 2's setting

In Step 1a the clause's run allocated α (`β-Λ`, `β-inst`), so `Arrive`
chose α's tag with the run's other new names.  In Step 2 the consumer
allocates α by its own `ν-step` before the clause runs, and the
clause's left term `Vl •` already lives in the store with α.  So B is:

**B (left-only clause).**  The clause's expression relation treats α's
allocation as the first left store change of its run: an `ℰᵍ⁺` whose
`Arrive` runs over `bind T ∷ χsL` from `w′` (the world without α), so
`ok` constrains only `w′`'s names and `tags` chooses α's.  The leaf
`E` is still the consumer's.  The consumer's `νOnly≺` / `νOnly≻`
compose their `ν-step` with `ℰᵍ⁺` instead of `ℰ-anti` at `onlyW`.

**B+ (every `∀` clause).**  The same for `allPair` and `allDead`, with
the right's `Step1` (fresh or `take`n) as the right's first change.

B needs no reserved names on the left (the reserved scope is the
right's), but it needs `ℰᵍ⁺` and, for each `ℰ` lemma the clauses' users
call, its `ℰᵍ⁺` copy.


## Check: case 6 on P1

Case 6 (left `∀X. (id_X → id_★)`, right `ν̅β. (β♯ → id_★)`, source
`∀⊑∀ (X⊑Y ⇒⊑⇒ ★⊑★)`, target `∀⊑ (X⊑★ ⇒⊑⇒ ★⊑★)`).  The consumer gives
`E = seals α [] [] (ι⊑★)`.

* **A, A+.**  The producer calls the hypothesis (the pair clause of
  `Vl` and `Vr`, produced by `Λ⊑Λ`) at the intermediate world of R3
  with α paired to `β₁` and leaf `seals α [] [rseal β₁] (ι⊑★)`.  The
  hypothesis' producer (`CompatLam`, bound by `FundI`'s `tagP`) returns
  `t_h = (just β₁, seals α [] [rseal β₁] (ι⊑★))`; case 6 returns
  `t := t_h`, renamed into the goal's world.  Then: arguments
  `3 ⟨α♯⟩` against `3 ⟨ℕ!⟩` at `E`; the right's `β₁♯` row of the body
  cast gives `3 ⟨α♯⟩` against `3 ⟨ℕ!⟩ ⟨β₁♯⟩` at the pair leaf; the
  hypothesis gives `3 ⟨α♯⟩ ⟨α!⟩` against `3 ⟨ℕ!⟩ ⟨β₁♯⟩ ⟨β₁!⟩` at
  `★ ⊑ ★` under `t_h`; the goal reads them under `t = t_h`.  R3's
  transfer lemmas (`ℰ-replay≻ᵛ`, `ℰ-replay≺ᵛ`) keep tags, which is now
  enough: the tags are equal by construction.  **[hand for P1; sketch
  for the transfer]**
* **B, B+.**  The same, with `Arrive` choosing `t_h`, renamed.
  **[sketch]**

Case 6 in general (the lp's cast reaches a `ν̅` while the mp has a
left-only `∀`): the producer has the hypothesis' proof before it must
name the tag, so it copies the hypothesis' tag; the only part of R3
that F2 refuted was the tag mismatch.  The value-level family is the
same pattern: `CaseBClose`'s `V6` and `CaseBV6`'s pair case produce a
left-only goal from a pair hypothesis (copy `t_h`); `CaseBV6`'s
left-only case and `CaseBUnwrap`'s `ℰᵘ` copy the tag through;
`CastInduction`'s `∀instOnly` (source `∀⊑`, target `∀⊑∀`) is case 7's
pattern below; `genInstPair` (left `ν`, right `ν̅`, into `∀⊑∀`) has no
`∀` hypothesis for X and sets `t := (just β, leaf)`, as `CaseGenGen`.
**[sketch]**  Under B and B+ the same, plus `ℰᵍ⁺` copies of
`CaseBUnwrap`'s `ℰᵘ` lemmas.


## Check: case 7 on C1

Case 7 (left `∀X. (id_X → id_★)`, right `νY. (Y! → id_★)`, source
`∀⊑ (X⊑★ ⇒⊑⇒ ★⊑★)`, target `∀⊑∀ (X⊑Y ⇒⊑⇒ ★⊑★)`), at the values of C1:
`Vl = ΛX. λx. x ⟨X!⟩` and `U`.

* **A and B (left-only clause only): fail.**  Case 6 now makes the
  hypothesis true (P1, above), with α's tag `(just β₁, …)`.  The goal's
  consumer (`tyAppPair` in C1) gives `np` with `β₂` and leaf
  `seals α [] [rseal β₂] (ι⊑ι)`, and `pairW` fixes the tag to
  `(just β₂, …)`.  The results are `3 ⟨α♯⟩ ⟨α!⟩` against
  `3 ⟨β₂♯⟩ ⟨β₂!⟩ ⟨β₁♯⟩ ⟨β₁!⟩`, and `IsInjVarᴿ β₂` of `… ⟨β₁!⟩` is
  false.  The failing statement:
  `𝒱 ≺ n (∀⊑∀ (X⊑Y ⇒⊑⇒ ★⊑★)) w (Vl ⟨∀X. id → id⟩) (U ⟨νY. Y! → id⟩)`
  for `n` past the left's step count, with its hypothesis true.  A
  tag-irrelevance lemma does not help: `(just β₁, …)` and
  `(just β₂, …)` are not equivalent tags.  **[hand]**
  (Under Step 2 as it stands this hypothesis is false, by F2, so the
  failure shows only once case 6 is repaired.)
* **A+: holds.**  The producer calls the hypothesis at leaf
  `seals α [] [rtag β₂, rseal β₂] (ι⊑ι)` and gets
  `t_h = (just β₁, seals α [] [rseal β₁, rtag β₂, rseal β₂] (ι⊑ι))`
  (from case 6, which got it from `CompatLam`).  It returns
  `t := t_h`.  The hypothesis' world `onlyW (w′ + β₂) E_h t_h` and the
  goal's `pairW w′ np t_h` are the same world (same stores, scopes and
  tags); only the interpretation of X differs, which the body cast's
  `β₂!` rows convert.  The final check: `IsInjVarᴿ β₁` holds, then
  `α♯` at `ℕ`, `β₁♯` at `★`, `β₂!`, `β₂♯` at `ℕ`, and `3` against `3`
  at `ι⊑ι`.  **The tag-irrelevance lemma (about 400 lines, unwritten) is
  not needed**: the tags are equal, not equivalent.  **[hand for C1;
  sketch in general]**
* **B+: holds**, with `Arrive` choosing the same tag; no
  tag-irrelevance lemma either.  **[sketch]**


## Check: the left type application (`CompatTyApp`, `RevealSubst`)

P1 through `compat-•⊑` under A (or A+): the consumer allocates
`α := ℕ`, gives `E = seals α [] [] (ι⊑★)`, gets `t` from the clause
(`(just β₁, seals α [] [rseal β₁] (ι⊑★))` from case 6), and builds the
arrival tags with `newTags w id↪ᵗ t` where `νOnly≺` / `νOnly≻` now
write `(nothing , entryᴼ no)`.  `bodyO` then reveals by `α♯ → id_★`:

    argument   3          against  3 ⟨ℕ!⟩   at ι⊑★        (target)
               3 ⟨α♯⟩     against  3 ⟨ℕ!⟩   at X⊑★, leaf E  (conO)
    result     3 ⟨α♯⟩ ⟨α!⟩ against 3 ⟨ℕ!⟩ ⟨β₁♯⟩ ⟨β₁!⟩  at ★⊑★, tag t
               unchanged by the reveal (`id_★`), same world

The reveal reads only the leaf (`revO`, `conO`, `RevI`'s `oOnly`,
`sealS`); no tag occurs in `RevealSubst`, `ConvLemma` or `RevI`
(`grep tag` finds none), and `★` positions are converted by the
identity in the same world.  So the reveal works unchanged when α's tag
names `β₁`.  `tyAppPair` likewise takes `t` and passes
`newTags w (ρᴺ np) t` to `νPair`.  **[hand]**  Under B and B+:
`νPair` / `νOnly≺` / `νOnly≻` become compositions of the `ν-step`
with `ℰᵍ⁺`, and `bodyO` / `bodyP` need `ℰᵍ⁺`'s bind.  **[sketch]**

Where `RevealSubst` and `ConvLemma` pass through a `∀` clause inside
the converted derivation (`RevI-onlyW`, `ConvI-onlyW`, `ℰᵍ-map` at
`onlyW w′ ow`), the target clause copies the source clause's tag at the
same leaf, then maps as now: under A+ a destructuring of the pair `Σ`,
a few lines per clause.  **[hand]**


## Check: the other producers and consumers

Every producer either copies a hypothesis clause's tag or, when no
`∀` hypothesis binds X, sets the tag the leaf gives (what `FundI`'s
`tagP` / `tagO` or the left's own tags need).  Under A+:

| module | role | tag | why |
|---|---|---|---|
| `CompatLam` (`Λ⊑Λ`) | pair producer | `(just β, leaf)` | `FundI.tagP` |
| `CompatLamOnly` (`Λ⊑`) | only producer | `(nothing, leaf)` | `FundI.tagO`: the body's `x ⟨X!⟩` against the right's `y` |
| `CaseLGen` (left `ν` alone, into `∀⊑`) | only producer | `(nothing, leaf)` | left `(ƛ x) ⟨α! → ？α⟩` against `ƛ y`: `W ⟨α♯⟩ ⟨α!⟩` against `Wr` |
| `CaseGen` (`caseGenVal`, `caseGenInstO`) | only producer | `(nothing, leaf)` | as `CaseLGen` |
| `CaseGenGen` | pair producer | `(just β, leaf)` | left `α!` against right `β!` |
| `CaseLAll` (`∀⊑` to `∀⊑`) | consumer and producer | copy | same leaf, same world |
| `CaseAll` (`caseAllOnly`, `caseAllPair`) | consumer and producer | copy | same leaf, same world |
| `CaseLInst` (left `ν̅` alone, from `∀⊑`) | consumer | — | allocates α := ★, leaf `seals α [] [] (★⊑★)`, uses `t` in its arrival tags; the reveal reads no tag |
| `CompatTyApp` | consumer | — | above |
| `Case6`, value-level family | consumer and producer | copy | above |
| `Case7`, `∀instOnly` | consumer and producer | copy | above |

**[sketch]**, each step checked against P1 or C1 where they apply.  No
consumer needs to know the tag's shape: consumers either pass it on
(the arrival tags) or read only the leaf.  Under B+ the table is the
same with `Arrive` in place of `Σ`, and every row that builds or splits
the clause's expression relation uses `ℰᵍ⁺`'s lemmas.

The dead clause (`allDead`): its leaf is never read, but a cast from a
pair hypothesis into the `∀★` payload compares the two worlds' tags of
α, so leaving it consumer-tagged would need a dead-variable
tag-irrelevance lemma.  With `Σ[ t ∈ … ]` there too it copies.
**[sketch]**


## Check: monotonicity and world extension

* `Monotone`: the clauses quantify over `e : w′ ⊒ w`, so monotonicity
  is still `⊒-trans` alone; the `Σ` is carried through unchanged
  (`t` lives in `w′`, which the composed extension does not move).
  Downward closure is still `𝒱≤-cast` alone.  **[hand]**
* `WorldProps`: `onlyW⊒ w no t` and `pairW⊒ w np t` are the present
  proofs; `tags≡` concerns only the old names (`newTags`'s `suc`
  case), not variable 0, so `t` is free.  `δ ↑ᴵ pairW⊒ w np t` is still
  `δ ↑ᴾ np` by definition.  **[hand]**
* B, B+: `Monotone` is unchanged too (the clause still quantifies over
  `e`); `ℰᵍ⁺` needs its own transport along `bind T ∷ χsL`'s
  embedding.  **[sketch]**


## Check: the replay cases (decision 3)

R3's intermediate world (the hypothesis world, α added on the left,
`β₁` taken from the reservation, later right names reserved) is
unchanged.  F2's refutation of R3 was that the transfer lemmas keep
tags and the pair world's tag of α differed from the goal's.  Under A+
the goal's tag is the hypothesis' tag, renamed along the transfer's
embedding, so the transfer lemmas apply as they are.  The second call
of the paper check's counterexample (`f[𝔹][ℕ]`, goal world
`[α₁, α₁′, α₂] / [β₁, β₂]`) is the same with `α₂`'s tag copied from the
pair hypothesis at `β₁`.  **[sketch]**

Does a producer ever need a tag naming a right name that the clause's
own right run allocates (the only information B+ has and A+ lacks)?
Only the pair clause's right runs, and it allocates only for a `ν̅`
under a `∀X` cross, at an inner binder.  α-tagged left values come from
the mp injecting an X-typed value; the lp's value at the same position
has X's partner's type (X ⊑ ★ is not derivable for a paired X), so its
tag is the partner or a name allocated before the partner (P1, C1).
The inner `ν̅γ` seals at the inner binder's positions, which the mp's
outer X never occupies.  So no.  **[sketch]**


## Check: termination

A, A+: the clauses add `Σ[ t ∈ Tag (suc (ΔL w′)) _ ]`, a `Set` of data;
the recursion into `𝒱≤` at p and `Gᵇ≤` is unchanged, and a tag's entry
still starts with a left seal, so `tagRel` still peels the left term.
B, B+: `ℰᵍ⁺` is defined outside the mutual block, as `ℰᵍ` is, and is
not recursive.  **[hand]**


## Table

| check | A-literal | A (only) | A+ | B (only) | B+ |
|---|---|---|---|---|---|
| P1, case 6 | fails (reveal's argument, `conO`) | holds (hand) | holds (hand) | holds (sketch) | holds (sketch) |
| case 6 general, value-level family | fails | holds (sketch) | holds (sketch) | holds (sketch) | holds (sketch) |
| C1, case 7 (and `∀instOnly`) | fails | **fails** (C1) | holds, no tag-irrelevance lemma (hand on C1) | **fails** (C1) | holds, no tag-irrelevance lemma (sketch) |
| `CompatTyApp`, `RevealSubst` on P1 | fails | holds (hand) | holds (hand) | holds (sketch) | holds (sketch) |
| `CaseLAll`, `CaseAll`, `CaseLGen`, `CaseGen`, `CaseLInst`, `CompatLamOnly` | — | holds (sketch) | holds (sketch) | holds (sketch) | holds (sketch) |
| `Monotone`, `onlyW⊒`, `pairW⊒` | — | holds (hand) | holds (hand) | holds (sketch) | holds (sketch) |
| replay cases | — | holds (sketch) | holds (sketch) | holds (sketch) | holds (sketch) |
| termination | — | holds (hand) | holds (hand) | holds (hand) | holds (hand) |

The one "unclear" point is common to A+ and B+: R3's replay transfer is
a sketch, never mechanized; F2 removed its only known obstacle.


## Size

By analogy with this branch (relation definitions 545 code lines, 149
definitions) and with `CaseBUnwrap.agda` (369 lines, an `ℰ` variant
with its anti-reduction, value, right-run and replay lemmas):

| | relation definitions | proofs | kept or added machinery |
|---|---|---|---|
| A+ | about +10 lines: `Σ[ t ∈ Tag … ]` in four clauses, a tag argument to `pairW` and `onlyW`; no new definition | 1 to 5 lines in each producer or consumer (about 20 modules); the case 7 tag-irrelevance lemma (about 400 lines, estimated in F2) is not written | none |
| B+ | about +25 lines: `ℰᵍ⁺` (an `Arrive` over a leading change on each side) | an `ℰᵍ⁺` lemma family as large as `CaseBUnwrap`'s (about 300 to 400 lines); `νPair`, `νOnly≺`, `νOnly≻` and the reveal's binds rewritten | a second `Arrive` path for the clauses' new names: left-name tagging by the run, which Step 2 set out to delete |

A (only) and B (only) cost a little less than A+ and B+ but fail C1.


## Recommendation

1. **Risk.**  A-literal, A and B fail (P1 for A-literal, C1 for A and
   B).  A+ and B+ pass every check here with the same status, because
   in both the producer names α's tag after it has its hypothesis'
   proof; the extra information B+ has (right names allocated by the
   clause's own right run) is never needed (replay section).  So the
   two are tied on risk.
2. **Complexity** decides: A+ adds about ten lines to the relation and
   no definition, deletes the need for the 400-line tag-irrelevance
   lemma, and keeps no machinery Step 2 wanted gone; B+ adds `ℰᵍ⁺` and
   its lemma family.

**Choose A+**: every `∀` clause quantifies, as now, over the new names
and the leaf entry, and its producer supplies the new left name's tag.
F2's note ("Status: open") and the plan's Decisions should record that
F2 also concerned the pair clause (C1).
