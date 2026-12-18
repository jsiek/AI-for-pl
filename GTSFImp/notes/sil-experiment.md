# Step-Indexed Logic for the DGG logical relation: an experiment

Question: does Step-Indexed Logic (SIL,
<https://github.com/jsiek/step-indexed-logic>) make the step-indexed
logical relation of `proof/LR/` (the dynamic gradual guarantee)
smaller or easier to explain, and could SIL predicates be what the
parametricity relation's `∀` quantifies over?

The prototype is in `experiments/sil/` (its README lists the files and
the vendored SIL copies).  `make check` there type-checks everything
below with `--safe`.  Line counts are code lines (no blanks, comments
or imports) and declared names, by `experiments/sil/metrics.py`, the
same rule as the 604 lines and 166 names of the original definition.


# 1. One clause, before and after

The function clause of `proof/LR/Relation.agda`:

```agda
funRel d n {A′ = A′} p q w δ Vl Vr =
  ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) Wl Wr → Value Wl → Value Wr
  → 𝒱≤ d le p w′ (δ ↑ᴵ e) Wl Wr
  → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Wr
  → ℰᵍ d n′ w′
      (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) q w″ ((δ ↑ᴵ e) ↑ᴵ e′))
      (renameᵗᵐ (ρL e) Vl · Wl) (renameᵗᵐ (ρS e) Vr · Wr)
```

The same clause in SIL version 1 (`experiments/sil/SIL1Relation.agda`):

```agda
funRel f d {A′ = A′} p q w δ Vl Vr = ∀⊒ w λ {w′} e →
  ∀ˢ λ Wl → ∀ˢ λ Wr →
    (Value Wl × Value Wr) ˢ
    →ˢ pre𝒱 f d p w′ (δ ↑ᴵ e) Wl Wr
    →ˢ Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Wr ˢ
    →ˢ ℰᵍ d w′ (λ k {w″} e′ Ul Ur → ▷ⁿ k
                 (pre𝒱 f d q w″ ((δ ↑ᴵ e) ↑ᴵ e′) Ul Ur))
         (renameᵗᵐ (ρL e) Vl · Wl) (renameᵗᵐ (ρS e) Vr · Wr)
```

The stage `n`, the lower stage `n′ ≤ n`, the bounded relation `𝒱≤`
and the proof `≤′-trans le′ le` are gone: SIL's implication `→ˢ` is
already "at every lower stage".  What remains is about the same size (8
lines against 7), plus a fuel argument `f` (Section 5) and the `k`
counted steps, now written `▷ⁿ k`.


# 2. Where the stage arithmetic goes

In the original, every place that reads a lower stage names it.  The
guard `G` of `≻` into `★` is an example:

```agda
G (suc k) (⇒⊑★ p q) w δ Vl Vr = funStar ≻ k p q w δ Vl Vr
G (suc k) p w δ Vl Vr = 𝒱 ≻ k p w δ Vl Vr
```

In SIL these become one step later through the recursive predicate,
`ask q = ▷ˢ (q ∈ zeroˢ)`:

```agda
preG f (⇒⊑★ p q) w δ Vl Vr = ask (qFun ≻ p q w δ Vl Vr)
preG f p w δ Vl Vr = ask (q𝒱 ≻ p w δ Vl Vr)
```

The full list of what disappears from the definition: the stage
argument of every clause; the `zero` cases of `G`, `Gᵇ`, `allOnlyG`,
`contents` and `starGround`; `𝒱≤`, `𝒱<`, `G≤`, `Gᵇ≤`; `≤′-trans` and
`∸1-≤′`; `laterΩ`; and the semantic leaves `leafBelow`, `descBelow`,
`leafG`, `descG`, `onlyLeaf`, `leafBelowS`, `onlyLeafS`, `extDeadI`.
That is 74 lines and 17 names of `Relation.agda`.

Same-stage reads stay ordinary Agda recursion inside the body of the
recursive predicate: the structural recursion on the derivation, the
guard on a smaller left value (an entry peels a seal), and `Gᵇ` on a
smaller body.  Agda's termination checker accepts the mutual block
(Section 5 for the one extra argument it needs).


# 3. Question 1: the size of the definition

| | original | SIL v1 |
|---|---|---|
| `Relation.agda` against `SIL1Relation.agda` | 356 lines, 74 names | 396 lines, 85 names |
| the five definition files | 604 lines, 166 names | 635 lines, 173 names |
| stage plumbing (Section 2) | 74 lines, 17 names | 0 |
| SIL encoding | 0 | 89 lines, 25 names |
| `funRel` and `allPair` | 22 lines | 25 lines |
| `G` against `preG` | 11 lines | 11 lines |
| `allOnlyG` | 13 lines | 12 lines |

For the five files, the prototype reuses `Steps`, `Desc`, `Precision`
and `World`, and `World` loses `Rel`, `RelΩ`, `transportΩ` and `⊤Ω` (9
lines, 4 names), which only the semantic leaves use.

The SIL encoding is: the query type of the recursive predicate
(`Query`, `body`, `ask`, `𝒱`, `ℰ`); the formula type and its
constants (`Pre`, `Relˢ`, `⊥ˢ`, `⊤ˢ`, `▷ⁿ`); an `∃` over a `Maybe`,
because SIL v1's `∃` needs an inhabited domain (`∃ᴹ`,
`maybeInhabited`); the expression closure's run as records (`Run`,
`Arrival`, `arrive`, `Done`, `VRel`) and the left run as an indexed
proposition (`runsᵒ`, `runs-down`); the code leaves (`peelS`,
`onlyLeaf≻`, `ℰ⁺`, `Fuel`, `fuel`); and `∀⊒`.

So the definition does not get smaller: 11% more lines and 11 more
names.  The clauses read without stages, which helps the explanation;
the cost is that four kinds of code leaf (Section 4) now carry, in
their names, the stage at which the original read them.


# 4. Leaves become codes

SIL's recursive predicate ranges over a type in `Set`:

```agda
μᵒ : ∀{A : Set} → (A → Setˢ (A ∷ []) (cons Later ∅)) → A → Setᵒ
```

The query carries the interpretation `δ`.  The original's
interpretation holds semantic relations (`sem : RelΩ ΔL ΔR → Leaf`,
`RelΩ : Set₁`), so it cannot be part of a query.  The prototype's
leaves are codes, named after how the original read them:

```agda
data Leaf (ΔL ΔR : TyCtx) : Set where
  syn : Entry ΔL ΔR → Leaf ΔL ΔR
  below guardS laterS : SDesc ΔL ΔR → Leaf ΔL ΔR
  none : Leaf ΔL ΔR
```

| prototype leaf | original leaf | how it is read |
|---|---|---|
| `syn e` | `syn e` | the entry, as before |
| `below c` | `leafBelowS` (pair, `≺` left-only) | the code's core by `pre𝒱`, at the read stage |
| `guardS c` | `leafG` (`≻` left-only, no wrapper) | the core by `preG`, at the read stage |
| `laterS c` | `laterΩ (leafBelow ≻ …)` (`≻` left-only, wrapped) | the core through `ask`, one stage down |
| `none` | `⊤Ω` (dead variable) | `⊤` |


# 5. What SIL cannot say directly

**Bounds relative to the binding site.**  The original's `leafBelow`
reads the core at stage m only if m < n′, where n′ is the stage of the
`∀` clause that introduced it.  A SIL formula only knows the stage at
which it is read.  Reading the leaf as `▷ (𝒱 core)` instead is a
different relation, and the compatibility lemmas for the pair clause
and the substitution lemma need it to be the core's relation at the
read stage.  The prototype instead reads the instantiated body through
the recursive predicate, at least one step later:

```agda
ℰ⁺ Q zero e Vl Vr = ⊥ˢ
ℰ⁺ Q (suc k) e Vl Vr = ▷ⁿ k (ask (Q e Vl Vr))
```

so every read of a `below` leaf happens below the instantiation stage.
Nothing is lost at k = 0: the instantiation `V ⦂∀ B [ T ]` is never a
value, so the counted side always takes a step.  In `allOnlyG` the
bound n′ − 1 of the original holds for the same reason: `Gᵇ` reads
nothing at its own stage except through `ask`.

**Same-stage reads of arbitrary codes.**  A `below` or `guardS` leaf
is read at the read stage by recursion into its code's core, which is
not a subterm of anything.  The prototype bounds these reads by a fuel
argument, `fuel = 2`: a core is read under `envI`, whose leaves are
entries, and only a left-only clause adds a `guardS` leaf there, whose
core `preG` reads entries only.  The bound is an argument, not a
theorem: if a later clause nested code reads deeper, a too-small fuel
would make the relation silently `⊥` there.

**Stage 0.**  Every SIL v1 formula holds at stage 0 (`S ᵒ` is `⊤` at
0).  The original's `𝒱` at `ι⊑ι` says `Vl ≡ $ κ` already at stage 0.
The guarantee reads the relation at stage n + 1 instead of n.

**Existentials.**  SIL v1's `∃ˢ` needs an `Inhabited` domain; the
expression closure's run and arrival are not, so they are wrapped in
`Maybe` (`∃ᴹ`) and every proof has two absurd `nothing` cases.

**World monotonicity.**  SIL gives downward closure in the stage, not
monotonicity in worlds.  `∀⊒` quantifies over `Σ World (_⊒ w)`, which
works because worlds are in `Set` (they hold codes).


# 6. Question 2: the size of the proofs

`experiments/sil/SIL1Proofs.agda` ports a slice.  `funRel-mono` takes
the original's helpers from `proof/LR/InterpProps` (`↑ᴵ-trans`,
`↑ᴵ-resp`, `≈ᴵ-sym`, `Typedᴿ-resp`, and `pre𝒱-resp` for `𝒱≤-resp`) as
module parameters; they are not ported.

| lemma | original | SIL v1 |
|---|---|---|
| downward closure of `𝒱` and `ℰ` | 407 lines (`Monotone`: 309 `-down`, 98 stage casts) | 6 lines (`down` of `Setᵒ`) |
| semantic-leaf goodness (`GoodI`, `MonoΩ`, `DownΩ`, …) | 63 lines | none (codes) |
| `ℰᵍ-map` (with `Arrive-map`, `▷ⁿ-map`) | 25 lines | 22 lines |
| `ℰᵍ-blame` | 4 lines | 3 lines |
| `ℰ-value` against `ℰᵍ-value` | 13 lines | 16 lines |
| `funRel-mono` | 15 lines | 21 lines, plus 3 for `ˢ-map` |

The downward-closure example: the original's `𝒱-down` and its 26
helpers are, in SIL,

```agda
𝒱-down d p w δ Vl Vr k≤n r = down (𝒱 d p w δ Vl Vr) _ r _ k≤n
```

The lemmas that grow do so because a SIL implication is Kripke in the
stage: `funRel-mono` receives and passes on three stage arguments
(`j le … j′ le′ … j″ le″`), and a pure fact `S ˢ` must be split on
stage 0 (`ˢ-map`).

**Extrapolation.**  `proof/LR/` has 33,799 code lines in 70 files.

- Removed for certain: `Monotone`'s downward closure, stage casts and
  leaf goodness (470 of its 1,347 lines) and `InterpProps`'s `𝒱≤-resp`
  and `Gᵇ≤-resp` (10 lines).
- Kept: `Monotone`'s world monotonicity (776 lines), with the
  semantic-leaf part (93 lines) becoming code cases of `leafRel-mono`.
  Its 5 lemmas for clauses over futures (81 lines) would grow as
  `funRel-mono` did, by 40%, about 32 lines.
- Elsewhere: 1,420 lines outside `Monotone` mention stage arithmetic
  (`≤′`, `𝒱≤`, `∸`, `+-assoc` and the like).  Not all of it goes: the
  expression closure still counts steps, so backward reduction and the
  bind lemma keep `k + n′ ≡ n` reasoning, as `▷ⁿ` arithmetic.

The basis gives a saving between 448 lines (the certain part, less the
growth) and 1,786 lines (every stage-mentioning line), that is between
1.3% and 5.3% of `proof/LR/`.  The slice supports the lower end.  The
saving is paid for by porting every proof file to the new relation
(codes, fuel, `ℰ⁺`).


# 7. Question 3: the two versions

Both versions are in `experiments/sil/` and check with `--safe`.  The
same lemma, blame is related to anything, shows the difference.  In
version 1, at a stage (`SIL1Proofs.agda`):

```agda
ℰᵍ-blame ≺ w n = inj₂ (inj₁ (ˢ-intro n (zero , _ , [] , none)))
```

In version 2, in its logic (`SIL2Slice.agda`):

```agda
ℰ-blame {𝒫} M′ =
  foldᵒ body (qℰ blame M′)
    (substₚ (𝒫 ⊢ᵒ_) (sym let-⊎ᵒ)
      (inj₂ᵒ (substₚ (𝒫 ⊢ᵒ_) (sym let-⊎ᵒ)
        (inj₁ᵒ (substₚ (𝒫 ⊢ᵒ_) (sym let-pureᵒ)
          (pureᵒI (zero , none)))))))
```

| | version 1 (`StepIndexedLogic.agda`) | version 2 (`StepIndexedLogic2.lagda`) |
|---|---|---|
| `--safe` | yes, after 10 small fixes for Agda 2.8 and stdlib 2.4 | only without its 12 `REWRITE` rules |
| predicates | `ℕ → Set`, true at 0, downward closed | `ℕ → Prop`, downward closure a separate property |
| connectives at a stage | compute | `abstract`, read by `#…≡` equations |
| unfolding the fixpoint | `fixpointᵒ`, then compute | `unfoldᵒ` gives `letᵒ`; without the rewrite rules, rewritten by hand (`let-⊎ᵒ`, …) |
| `∃` | needs `Inhabited` | no condition |
| pure facts | `⊤` at stage 0 | `Squash p` at every stage |
| witnesses | extractable (`Set`) | not extractable (`Prop`); a guarantee that returns a run needs it |
| size | 2,113 lines | 2,939 lines in 24 modules |

Version 1 is easier here: it is `--safe` as it stands, its formulas
compute, and proofs can drop to the stage level whenever the logic's
rules are in the way, which the prototype did throughout.  Version 2
has the nicer logic (no `Inhabited`, no stage-0 split, `Λᵒ` and
`∀ᵒE`), but its convenience rests on the `REWRITE` rules that `--safe`
forbids, and its `Prop` predicates hide the runs that the guarantee
must return.  Version 2's `Prop` is what Question 4 needs.


# 8. Question 4: SIL predicates as what `∀` quantifies over

The clause, type-checked with `--safe`, for System F
(`experiments/sil/SIL2Param.agda`; terms, application, type
application and `ℰ` are parameters):

```agda
record SILRel : Set₁ where
  field
    rel : Term → Term → Setₒ                     -- Setₒ = ℕ → Prop
    dc : ∀ V V′ → downClosed (rel V V′)

𝒱⟦ `∀ A ⟧ ρ V V′ k =
  resize (∀ (R : SILRel) → ℰ (𝒱⟦ A ⟧ (R • ρ)) (V []) (V′ []) k)
```

The free-theorem instantiation for `∀X. X → X`, at any SIL predicate
`R`:

```agda
free-id : (R : SILRel) {V V′ : Term} {k : ℕ}
  → 𝒱⟦ `∀ (＇ zero ⇒ ＇ zero) ⟧ closed V V′ k
  → ℰ (λ U U′ j → ∀ i → i ≤ₚ j → ∀ W W′
         → rel R W W′ i → ℰ (rel R) (U · W) (U′ · W′) i)
      (V []) (V′ []) k
free-id R = inst (＇ zero ⇒ ＇ zero) closed R
```

and at the relation of a type B, `inst-ty A B ρ = inst A ρ (⟦ B ⟧ʳ ρ)`,
which needs the value relation to be downward closed (`𝒱-dc`, 6
lines).

**Universe levels.**  `SILRel` is in `Set₁`, so the `∀` is a `Prop₁`.
The relation stays in `Prop` only by the `Resizing` hypothesis
(`resize : Prop₁ → Prop`) that `proof/Param` already uses; it is a
module parameter, so `--safe` holds.  Version 1 cannot do this: its
predicates are `Set`-valued, and Agda has no consistent resizing of
`Set₁` into `Set`.

**Downward closure and monotonicity.**  Version 2's predicate type
does not include downward closure, so `SILRel` adds it as a field and
`𝒱-dc` proves it; version 1's `Setᵒ` would include it, but is the
wrong universe.  Neither gives monotonicity in worlds: with worlds,
`SILRel` needs a monotonicity field, as `proof/Param`'s `Kripke` is.

**The recursive predicate.**  Both versions' `μᵒ` and `∀ᵒ` take
`A : Set`, so a body cannot quantify over SIL predicates and a query
cannot carry an interpretation that holds them.  The clause therefore
lives outside the recursive predicate, by structural recursion on the
type, as in `SIL2Param.agda`.  For a gradual language the recursive
predicate is still needed for `★`; GTSFImp's `★` payloads are closed
(`closedI`), so their queries need no interpretation, and this split
works.

**Against the DGG's codes.**  The DGG's `∀` quantifies over codes
(`SDesc`) because the code is stored in the world: when the left
instantiation allocates a store variable, the world's tag for it holds
an entry built on the same code.  Worlds must be in `Set` (queries and
`∀⊒` contain them), and a world that held SIL predicates reading
worlds would not be strictly positive, which is the circularity
`proof/Param` resolves by stratifying its worlds by stage.  SIL does
not remove that circularity.  So SIL predicates can replace the codes
only where codes do not enter the world, which is `proof/Param`, not
the DGG.

**Size.**  The SIL `∀` clause is 2 lines; `proof/Param`'s
(`ParamRelation.agda`) is 9, with worlds, a weakening and explicit
type arguments that the System F snippet leaves out; the DGG's
`allPair` is 13 lines plus the codes (`Desc.agda`, 84 lines).  The
snippet is shorter because it omits worlds, not because of SIL.

**Recommendation for Question 4.**  Keep the codes in the DGG.  For
`proof/Param`, which already quantifies over semantic Kripke relations
with the same resizing, SIL version 2 would remove the explicit stage
`k` and the `𝒱 k ⌊ w ⌋ …` conjuncts that make each clause downward
closed, but not the stratified worlds; it is not worth a port on its
own.


# 9. Risks

- **Two-sided relations**: no difficulty; a query carries both terms
  and both stores.
- **Worlds that grow by allocation**: worlds stay in `Set` because they
  hold codes; quantifying over futures is `∀ˢ` over `Σ World (_⊒ w)`.
  World monotonicity remains a proof (776 lines today).
- **The directions `≺` and `≻`**: the counted side's steps become
  `▷ⁿ k`; the `≻` guard keeps its same-stage recursion on a smaller
  left value, inside the body of the recursive predicate.
- **`--safe`**: version 1 needs the 10 fixes recorded in
  `experiments/sil/README.md`; version 2 loses its rewrite rules.  The
  vendored copies are about 5,000 lines to keep compiling.
- **Fuel**: Section 5.
- **Stage 0**: the guarantee shifts by one stage.


# 10. Recommendation

Do not adopt SIL for the DGG relation in GTSFNu.

- The definition gets 11% larger, not smaller.  The stage arithmetic
  leaves the clauses, but it moves into four kinds of code leaf, the
  `ℰ⁺` indirection and a fuel bound, each of which needs its own
  explanation.
- The proofs shrink by between 1.3% and 5.3% of `proof/LR/`, almost
  all of it the downward-closure half of `Monotone`.  Getting there
  means porting every proof file.
- The parts that make the relation hard to explain (codes, seals and
  wrappers, the `≻` guard, the arrival world) are the same in both.

What is worth keeping is the presentation: the clauses of Sections 1
and 2, without stages, are a clearer way to explain the relation in
prose, with a sentence that the Agda relation is their stage-indexed
model.

If SIL is adopted anyway, use version 1.  The first step would be
world monotonicity of `SIL1Relation` by Löb induction over its
recursive predicate: it is the largest proof that stays, and it is
the first test of the code leaves and the fuel bound.
