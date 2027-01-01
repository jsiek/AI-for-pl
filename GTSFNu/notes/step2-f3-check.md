# Step 2, finding F3: the two open rows (paper check)

> Written for an earlier form of the relation, with `seals`, `desc`,
> `rseal` and the guard `G` (`proof/LR` at commit `fa4717d7`).  The
> current form is in [overview.md](overview.md), Section 10.

Status: done on paper (2026-12-16).  Nothing here is machine-checked.
Each claim is marked **[hand]** (checked by hand against the rules and
the definitions in `proof/LR/{Relation,World,WorldProps,Desc}.agda` on
`gtsfnu-step-2`) or **[sketch]** (the shape of a proof, not a proof).

Sources: F1-F3 and the design's local choices (now in
[overview.md](overview.md), Section 10),
[step2-f2-options.md](step2-f2-options.md) (fix A+),
[step2-paper-check.md](step2-paper-check.md), Step 2 and Decisions in
[plan.md](plan.md); the Agda of `proof/LR/F3Rows`, `CastInduction`,
`Case6`, `Case6Ob`, `Case6Var`, `Case7`, `Case7Gen`, `Case7Pair`,
`CaseBAllInst`, `CaseInstInst`, `CaseGenGen`, `Replay`; and Step 1a's
`CaseBClose`, `CaseBV6`, `CaseBUnwrap`, `CastInduction` on
`origin/main`.


## Verdict

**No counterexample.**  Two program pairs whose compiled casts hit the
rows (pair 1 hits `∀instOnly`, pair 2 hits `genInstPair`) reach equal
values, and the row's statement holds at their values **[hand]**.
Seven more pairs, built to break the rows (smallest bodies, F2's P1
and C1 adapted, two instantiations, a chain of right `ν̅`s), pass too.

The rows are true as stated, and they have a Step 2 proof that changes
neither the relation, nor `F3Rows`, nor the cast lemma's statement
(option P below).  At the goal's pair clause the proof reads the
hypothesis in a replay world in which every right name from the
cast's `β₁` up to the clause's `β₂` is reserved: the hypothesis's
left-only clause at `α`, then its inner pair clause at `β₁` (taken
from the reservation), as case 6 does one level down.  The induction
hypothesis is then used at the innermost bodies, with the right's two
binders swapped.  Three lemmas are new (N1-N3); every other step is an
existing lemma.

Recommendation: option P.


## Program pair 1: `∀instOnly`

    K   =  ΛX. ΛZ. λx:X. λz:Z. x         : ∀X.∀Z. X→Z→X
    K′  =  ΛY. λx:★. λy:Y. x              : ∀Y. ★→Y→★

    mp  =  (λf:∀X. X→★→X.    f [ℕ] 3 true) K
    lp  =  (λf:∀Y′. Y′→★→Y′. f [ℕ] 3 true) K′

`mp ⊑ lp` **[hand]**: `K ⊑ K′` at `∀X.∀Z.X→Z→X ⊑ ∀Y.★→Y→★` (`∀⊑` over
`∀⊑∀`: X left-only, Z paired with Y), and the parameters' types at
`∀X.X→★→X ⊑ ∀Y′.Y′→★→Y′` (`∀⊑∀`: X paired with Y′).  The argument
casts, in eager normal form:

    left   ∀X. ν̅Z. (id_X → Z♯ → id_X)     ∀X.∀Z.X→Z→X  ⇝  ∀X.X→★→X
    right  ν̅Y. νY′. (Y′! → Y♯ → ？Y′)      ∀Y.★→Y→★    ⇝  ∀Y′.Y′→★→Y′

That is left `∀ᶜ c₁` with `c₁ = inst c₂`, right `inst c₁′` with
`c₁′ = gen d`, source `∀⊑ (∀⊑∀ q′)`, target `∀⊑∀ r₁`: the row
`F3Rows.∀instOnly`.  **[hand]**

The lp's run **[hand]**:

    K′ ⟨ν̅Y. νY′. (Y′! → Y♯ → ？Y′)⟩
    —→          νβ:=★. K′ β ⟨νY′. (Y′! → β♯ → ？Y′)⟩            β-ν̅
    —→[β₁:=★]   (K′ β₁) ⟨νY′. (Y′! → β₁♯ → ？Y′)⟩              ν-step
    —→          U = (λx.λy.x) ⟨νY′. (Y′! → β₁♯ → ？Y′)⟩        β-Λ•
    f [ℕ]  =  νβ:=ℕ. U β ⟨β♯ → id_★ → β♭⟩
    —→[β₂:=ℕ]   (U β₂) ⟨β₂♯ → id_★ → β₂♭⟩                      ν-step
    —→          (λx.λy.x) ⟨β₂! → β₁♯ → ？β₂⟩ ⟨β₂♯ → id_★ → β₂♭⟩  β-ν•
    · 3 · true⟨𝔹!⟩
    —↠          3 ⟨β₂♯⟩ ⟨β₂!⟩ ⟨？β₂⟩ ⟨β₂♭⟩  —↠  3

The mp's run **[hand]**, with `W = K ⟨∀X. ν̅Z. (id_X → Z♯ → id_X)⟩`, a
value:

    f [ℕ]  =  να:=ℕ. W α ⟨α♯ → id_★ → α♭⟩
    —→[α:=ℕ]    (W α) ⟨α♯ → id_★ → α♭⟩                         ν-step
    —→          (K α) ⟨ν̅Z. (id_α → Z♯ → id_α)⟩ ⟨…⟩              β-∀•
    —→          (ΛZ. λx.λz.x) ⟨ν̅Z. …⟩ ⟨…⟩                       β-Λ•
    —→          (νγ:=★. (ΛZ. λx.λz.x) γ ⟨id_α → γ♯ → id_α⟩) ⟨…⟩ β-ν̅
    —→[γ₁:=★]   ((ΛZ. λx.λz.x) γ₁ ⟨id_α → γ₁♯ → id_α⟩) ⟨…⟩     ν-step
    —→          (λx.λz.x) ⟨id_α → γ₁♯ → id_α⟩ ⟨α♯ → id_★ → α♭⟩  β-Λ•
    · 3 · true⟨𝔹!⟩  —↠  3 ⟨α♯⟩ ⟨α♭⟩  —↠  3

Both reach `3`: the guarantee holds.

**The row at these values [hand].**  The hypothesis, `K ⊑ K′` at the
source, is what the fundamental lemma gives.  The goal is the target's
pair clause at the arrival of the lp's cast run (store `[β₁]`): for
every future and new pair `(α, β₂)` with entry
`E = seals α Xs (rseal β₂ ∷ Ys) c`,

    left   W α   —↠[γ₁:=★]  (λx.λz.x) ⟨id_α → γ₁♯ → id_α⟩
    right  U β₂  —→         (λx.λy.x) ⟨β₂! → β₁♯ → ？β₂⟩

related at `X→★→X ⊑ Y′→★→Y′`.  Arguments `a` against `b` at `E`, then
`l` against `r` at `★⊑★`; the left returns `a`, the right
`b ⟨β₂!⟩ ⟨？β₂⟩ —→ b`, and `a`, `b` are related at `E`.  Every tag for
`α` works here.


## Program pair 2: `genInstPair`

    K₀  =  ΛZ. λx:★. λz:Z. x              : ∀Z. ★→Z→★
    K′  as in pair 1

    mp  =  (λf:∀X.∀Z. X→Z→X.  f [ℕ] [𝔹] 3 true) K₀
    lp  =  (λf:∀Y′. Y′→★→Y′.  f [ℕ] 3 true)     K′

`mp ⊑ lp` **[hand]**: `K₀ ⊑ K′` at `∀Z.★→Z→★ ⊑ ∀Y.★→Y→★` (`∀⊑∀`); the
parameters' types at `∀X.∀Z.X→Z→X ⊑ ∀Y′.Y′→★→Y′` (`∀⊑∀` over `∀⊑`: X
paired with Y′, Z left-only); `f [ℕ] [𝔹] ⊑ f [ℕ]` by the left-only type
application.  The argument casts:

    left   νX. ∀Z. (X! → id_Z → ？X)        ∀Z.★→Z→★  ⇝  ∀X.∀Z.X→Z→X
    right  ν̅Y. νY′. (Y′! → Y♯ → ？Y′)      as in pair 1

Left `gen` (its body `∀ᶜ …` is `GenSafe`), right `inst`, target
`∀⊑∀`: the row `F3Rows.genInstPair`.  **[hand]**

The lp runs as in pair 1 (`β₁ := ★`, `β₂ := ℕ`) to `3`.  The mp's run
**[hand]**, with `W = K₀ ⟨νX. ∀Z. (X! → id_Z → ？X)⟩`, a value:

    f [ℕ]
    —→[α:=ℕ]    (W α) ⟨∀Z. (α♯ → id_Z → α♭)⟩                    ν-step
    —→          V₁ = K₀ ⟨∀Z. (α! → id_Z → ？α)⟩
                        ⟨∀Z. (α♯ → id_Z → α♭)⟩                  β-ν•
    [𝔹]
    —→[γ:=𝔹]    (V₁ γ) ⟨id_ℕ → γ♯ → id_ℕ⟩                       ν-step
    —→ —→ —→    (λx.λz.x) ⟨α! → id_γ → ？α⟩ ⟨α♯ → id_γ → α♭⟩
                          ⟨id_ℕ → γ♯ → id_ℕ⟩              β-∀•, β-∀•, β-Λ•
    · 3 · true  —↠  3 ⟨α♯⟩ ⟨α!⟩ ⟨？α⟩ ⟨α♭⟩  —↠  3

Both reach `3`: the guarantee holds.

**The row at these values [hand].**  At the target's pair clause
`(α, β₂)`: the left `W α —→ V₁` (a value, no allocation), the right
`U β₂ —→ (λx.λy.x) ⟨β₂! → β₁♯ → ？β₂⟩`, related at
`∀Z.X→Z→X ⊑ Y′→★→Y′` (Z left-only).  At a new left name `γ` with entry
`E_γ`: arguments `a` against `b` at `E`, `l` (sealed by `γ`) against
`r` (a `★` value) at `E_γ`; the left returns `a ⟨α!⟩ ⟨？α⟩ —→ a`, the
right `b ⟨β₂!⟩ ⟨？β₂⟩ —→ b`.  In the program `E_γ` is the left-only
type application's `seals γ [] [] (𝔹⊑★)`.


## Other programs tried

The shorthand `(M : T)` is an application of `λf:T. f` to `M`, as in
the F2 note.

| # | programs | what it tests | result |
|---|---|---|---|
| 3 | `(ΛX.ΛZ. λx:X. ((x : ★) : Z)) : ∀X.X→★` against `(ΛY. λx:★. (x : Y)) : ∀Y′.Y′→★` | the smallest bodies (`X→Z` against `★→Y`) | both programs blame (left `α!` against `？γ₁`, right `β₂!` against `？β₁`); every left value of type `∀X.∀Z.X→Z` blames when applied, so the row holds with nothing to check past the instantiation **[hand]** |
| 4 | `(ΛX.ΛZ. λx:X. λz:Z. (z : ★)) : ∀X.X→★→★` against `(ΛY. λx:★. λy:Y. (y : ★)) : ∀Y′.Y′→★→★`, both `[ℕ] 3 true` | F2's P1 adapted: a right value tagged by the `ν̅`'s `β₁` | mp `true⟨𝔹!⟩⟨γ₁♯⟩⟨γ₁!⟩`, lp `true⟨𝔹!⟩⟨β₁♯⟩⟨β₁!⟩`; `γ₁` is allocated in the goal clause's own run, so its tag is the run's `Arrive` choice: the hypothesis's `(just β₁, seals γ [] [rseal β₁] (★⊑★))` relates them **[hand]** |
| 5 | `(ΛX.ΛZ. λx:X. λz:Z. (x : ★)) : ∀X.X→★→★` against `(ΛY. λx:★. λy:Y. x) : ∀Y′.Y′→★→★` | a left value tagged by `α` against a right one tagged by `β₂` | results `a⟨α!⟩` against `b⟨β₂!⟩`; the tag copied from the hypothesis, `(nothing, E⁺)` with `E⁺ = seals α Xs (rtag β₂ ∷ rseal β₂ ∷ Ys) c`, relates them **[hand]** |
| 6 | pair 1's target clause consumed by `caseAllPair` (one more `∀ᶜ` cast on each side) or by case 6 (the lp casts on to `★→★→★`) | C1 adapted: a consumer that pairs `α` with a later right name | under A+ both consumers copy the producer's tag; none fixes `α`'s tag, which was C1's failure **[hand for the tag flow, sketch for the cases]** |
| 7 | `(λf:∀X.X→★→X. (λn:ℕ. f[𝔹] true 4) (f[ℕ] 3 false)) K` against the same with `∀Y′.Y′→★→Y′` and `K′` | the paper check's counterexample adapted: two instantiations | lp allocates `β₁` once, then `β₂ := ℕ`, `β₃ := 𝔹`; mp `α₁, γ₁, α₂, γ₂`; `γ₁` and `γ₂` are both paired with `β₁` (many to one).  In the second call's replay world `β₁` is the oldest reserved name and `β₂`, `β₃` are reserved after it; `K′ β₁` allocates nothing **[hand]** |
| 8 | `ΛX.ΛZ.ΛV. λx.λz.λv. x : ∀X.∀Z.∀V.X→Z→V→X` against `ΛY.ΛW. λx.λy.λu. x : ∀Y.∀W.★→Y→W→★`, cast to `∀X.X→★→★→X` and `∀Y′.Y′→★→★→Y′` | a chain of two right `ν̅`s: `ν̅Y. ν̅W. νY′. (Y′! → Y♯ → W♯ → ？Y′)` | the lp allocates `β₁`, `β₁′` at the cast; the mp allocates `γ₁`, `γ₁′` per instantiation; pairs `(γ₁, β₁)`, `(γ₁′, β₁′)`; both reach the argument **[hand for the runs, sketch for the proof]** |
| 9 | pair 1 with the mp's parameter `∀X.∀Z.X→Z→X` and `f [ℕ] [𝔹]` | `c₁ = ∀ᶜ c₂`: the left keeps its inner `∀` (target `∀⊑` for Z) | both reach `3`; the inner clause is case 6's (left-only target, pair hypothesis) **[hand for the runs]** |

No pair breaks the row.  The tag-sensitive pairs (4, 5) pass because
every left name that meets a right tag is either the goal's `α`, whose
tag the producer copies from the hypothesis (A+), or a name the
goal's own run allocates (`γ₁`), whose tag the run's `Arrive` chooses.


## The step of Step 1a that has no Step 2 analogue

On pair 1.  Step 1a's `β-inst` ran

    K′ ⟨inst …⟩  —→[α′:=★]  (K′ [α′]) ⟨reveal α′ as ★⟩ ⟨c₁′[★/0]⟩

and the revealed value `P₁ₐ`, of type `★→★→★`, is reached from `K′` by
a frame.  `CaseBV6.v6` related `K` to `P₁ₐ` at
`closeQ q = ∀X.∀Z.X→Z→X ⊑ ★→★→★` (X and Z both left-only), and the
induction hypothesis at the whole left cast against `c₁′[★/0]`
finished (`CaseBClose.RightInst`).

In Step 2 the right's value is `P = λx.λy.x`, of type `★→β₁→★`: there
is no reveal, the `ν̅` body's `β₁♯` does its work later.  Relating `K`
to `P` needs Z, bound by `K`'s inner `∀`, against values sealed by
`β₁`, an existing name: a left-only clause with the entry
`seals γ [] [rseal β₁] (★⊑★)`.  Step 2 has neither the precision (a
`Corr` has no right-only variable, so `∀X.∀Z.X→Z→X ⊑ ★→Y→★` with Y
free is not derivable) nor the entry (`OnlyEntry` needs `RightStar`,
which `rseal β₁` is not).  So `v6`'s conclusion is the step with no
analogue; `CaseBUnwrap`'s `ℰᵘ` and the hypothesis at `c₁′[★/0]` come
after it.  **[hand]**


## Why the rows hold: the order of the names

Pair 1's names, in allocation order:

    right   β₁ (the cast, before the goal's clause) … β₂ (the clause)
    left    … α (the clause) … γ₁ (the left's own ν̅Z, in the clause's run)

The hypothesis speaks first about `α` (its left-only clause), then
about a pair `(γ, β)` with `β` new.  Read in the world

    R  =  w′'s left store and tags, the scope of pairW w′ np,
          w's right store (everything from β₁ to β₂ reserved)

it puts `α` first and `γ` last on the left, as the goal's run does, and
its inner pair clause takes `β₁`, the oldest reserved name, as `Step1`'s
`take` allows.  The replayed run of `K′ β₁` arrives at the program's
own `P` by determinism (it allocates nothing here; with pair 7 or a
right value like the paper check's `W`, it takes the reserved names
the program's run allocated).  So the hypothesis's worlds embed in the
goal's name for name, and its tags are the goal's when the goal copies
them.  **[hand on pair 1 and pair 7]**

The leaf of `α` in R is case 7's tagged entry
`E⁺ = seals α Xs (rtag β₂ ∷ rseal β₂ ∷ Ys) c` (`Case7Gen`'s `tagE`):
it names `β₂`, which R's scope holds (reserved); right terms that
mention `β₂` occur only in futures whose store has it, which a world
extension may release without a run (`Replay.release`).  **[hand]**


## Proof sketch of `∀instOnly`

Setting: left `∀ᶜ c₁`, right `inst c₁′`, source `∀⊑ (∀⊑∀ q′)` (X
left-only, Z paired with Y), target `∀⊑∀ r₁` (X paired with Y′).  Main
shape `c₁ ∈ {inst c₂, ∀ᶜ c₂}`, `c₁′ = gen d`; other shapes below.

1. **The right's run at the cast.**  `β-ν̅`, `ν-step` allocating
   `β₁ := ★` (`antiR₁⁺`), then `(Vr •) ⟨gen d⟩ —↠ U` (`ℰ-runR`; U a
   value by validity, `genValue`).  This is case 6's `Skeleton`.
   **[hand: existing]**
2. **The goal's clause** at `e : w′ ⊒ w_arr`, `np = (α, β₂, E)`: the
   left takes `β-∀•`, the right `β-ν•` (`Case7Gen.genStep`), so the
   right is `P ⟨d⟩` with `d`'s `Y′` at `β₂` and `Y` at `β₁`.
   **[hand: existing]**
3. **The outer hypothesis.**  R as in the previous section:
   `replayW (midW w′ np) (replayPre E₀) (ΣR w)` with
   `E₀ : midW w′ np ⊒ w`; `R ⊒ w` by `replay-⊒`.  Read the source's
   left-only clause at R with `NewOnly` entry `E⁺`, at the stage of
   step 9; it returns `t_h` and `ℰ (Vl α) Vr` at `onlyW R no t_h`.
   The goal's tag is `t := t_h` (A+).  **[sketch]**
4. **The left's run** `Vl α —↠ Wl`: from step 3's `ℰ` (the right does
   not move); its arrival A has the hypothesis's tags for the run's new
   left names.  The goal's left runs the same steps under the frame
   `⟨c₁⟩` (`frame-steps`).  **[sketch]**
5. **The inner hypothesis.**  `𝒱 (∀⊑∀ q′)` at A, at a `NewPair` that
   takes `β₁` (`takeAny`) with entry
   - for `c₁ = inst c₂`: `seals γ [] [rseal β₁] (★⊑★)`, `PairEntry`
     by `refl` (as `caseInstInst`'s `np₀`);
   - for `c₁ = ∀ᶜ c₂`: `pairEntryOf E_γ`, where `E_γ` is the entry of
     the target's inner left-only clause (as case 6).
   It returns `t_γ` and `ℰ (Wl γ) (Vr β₁)` at `pairW A np_γ t_γ`.  In
   the goal, `γ`'s tag is `t_γ`: chosen by the goal run's `Arrive`
   (for `inst c₂`, which allocates `γ₁`) or returned by the target's
   inner clause (for `∀ᶜ c₂`, A+).  **[sketch]**
6. **Back to the program's world.**  `pairW A np_γ t_γ` is the replay
   world, over the store `[w, β₁]`, of G₁, the goal's world when the
   left reaches `Wl γ₁`: same left store, scope and (pointwise) tags,
   unique prefixes (`ℰ-world`).  `ℰ-replay≺ᵛ` / `ℰ-replay≻ᵛ` give
   `ℰ (Wl γ₁) P` at G₁, `P` the program's own value.  This is case 6's
   core, one level down.  **[sketch]**
7. **The induction hypothesis** at the innermost bodies, `c₂` against
   `d̃`, the swap of `d`'s two binders (N1), at the values reached in
   step 6.  Source `pair (gonly Φs)` (`q′` renamed by `toGonly` under
   `pair`), target `gonly (pair Φt)` (`r₁`, or for `∀ᶜ c₂` the body of
   its inner `∀⊑`, renamed as case 6's `r₂`).  Sizes:
   `castSize c₂ + castSize d̃` is below
   `castSize (∀ᶜ c₁) + castSize (inst c₁′)` by 4.  Its hypotheses:
   N3.  **[sketch]**
8. **Assembly.**  Read the target back by `𝒱-ren` (as case 6's
   `toGonly`); bind the casts (`ℰ-bind₂ᵀ`: left frame `⟨c₂⟩`, right
   `P ⟨d⟩`); anti-reduce the goal's left steps (`β-∀•`, the run of
   step 4, `β-ν̅`, `ν-step` allocating `γ₁`) with the hypothesis's
   tags as `Arrive`'s, and the right's `β-ν•` (`ℰ-anti-≺`,
   `ℰ-anti-≻`).  **[sketch]**
9. **Stages.**  In `≻` the cast's run counts `K + 2` right steps, so
   the goal's clause is at a stage `s ≤ n − (K + 2)`; the replay
   counts `K` again; reading the outer hypothesis at `K + s ≤ n − 2`
   covers it (`RStage`, as `ℰ-stepReplay`).  In `≺` the goal counts
   the left's steps of steps 4 and 6 plus three more (`β-∀•`, `β-ν̅`,
   `ν-step`), which only lower the stage (`ℰ-down`, `𝒱≤-cast`).
   **[hand]**


## Proof sketch of `genInstPair`

Setting: left `gen c` with `c = ∀ᶜ c₂` (an eager `gen` body is not
`inst`, and the source `∀Z.D` is a `∀`), right `inst (gen d)`, source
`∀⊑∀ p′` (Z paired with Y), target `∀⊑∀ (∀⊑ r₂)` (X paired with Y′, Z
left-only: `d` maps Y's positions to `★`).

1. As `∀instOnly`'s step 1.  **[hand: existing]**
2. The goal's clause `(α, β₂, E)`: the left takes `β-ν•`
   (`Vl ⟨∀Z. c₂⟩`, a value), the right `β-ν•`.  No source clause binds
   X, so the tag is the leaf's, `t := (just β₂, E)`, as
   `CaseGenGen.tP`.  **[hand: existing pattern]**
3. The target's inner left-only clause at `(γ, E_γ)`: the left takes
   `β-∀•`.  The source is the pair clause itself, so steps 3-4 of
   `∀instOnly` are not needed: read `𝒱 (∀⊑∀ p′)` at the replay world
   of the goal's inner world over w's store (`replay-⊒`), at a
   `NewPair` that takes `β₁` with `pairEntryOf E_γ`.  This is case
   6's core exactly; the producer returns `t_γ`.  **[sketch]**
4. Steps 6-9 of `∀instOnly`, with the rows at X those of
   `CaseGenGen` (left `α!`, `？α` against right `β₂!`, `？β₂`:
   `tagP*`, `projP*`).  **[sketch]**


## N1: the binder order at the innermost bodies

On pair 1: `c₂ = id_X → Z♯ → id_X` has left variables `(X, Z)`, `d =
Y′! → Y♯ → ？Y′` has right variables `(Y, Y′)`.  The source pairs Z
(the left's newest) with Y (the right's second newest); X is left-only
and Y′ is the right's newest.  A `Corr` adds a left and a right
variable at the top in step (`pair`, `gonly`), so no `Corr` pairs the
newest left variable with the second newest right one.  Swapping `d`'s
two variables gives `d̃ = Y′! → Y♯ → ？Y′` over `(Y′, Y)`, for which
the source is `pair (gonly Φs)` and the target `gonly (pair Φt)`.

The swap is `rename∼ swap eq d` (`Consistency.rename∼` takes any
renaming that keeps the modes); `castSize-rename∼` and the `Eager`
renaming lemma (`proof/LR/EagerCast`, line 135) exist.  New:

    N1.  If sR̃ (over (ν′, Y′, Y)) and sR (over (ν′, Y, Y′)) agree
         along swap (`CastSubst.Agree swap …`), and eR̃, eR likewise,
         then
           castˢ eR̃ (subst∼ sR̃ (rename∼ swap eq d)) V
             ≡ castˢ eR (subst∼ sR d) V

in the style of `CastSubst.rns` and `ren-after` (`CaseBClose.renId`
is the instance at the identity).  For a chain of k right `ν̅`s (pair
8) the renaming moves Y′ past k variables; N1 is stated for any
renaming that agrees.  **[sketch]**


## N2: case 6's core at a given world

Case 6's core (`Case6.Assemble`, `Case6Ob.AtOb`) is built inside case
6's skeleton, at the replay world of the target's left-only clause.
Steps 5-6 of `∀instOnly` and step 3 of `genInstPair` need it at other
worlds: inside the hypothesis's left-only clause (`∀instOnly`) or
inside the target's inner clause (`genInstPair`).  New, extracted from
`Case6`:

    N2.  Given a world G₁ and the right's run Vr • —→^K [χs] P from
         the store [w, β₁] (β₁ := ★), with G₁'s store extending the
         run's arrival store; a world A whose left store, scope and
         tags are G₁'s before γ and whose store is w's; and
         𝒱 (∀⊑∀ p₁) A Wl Vr at stage K + s;
         then for the entry Eγ the core needs, there are t_γ and
           ℰ s p₁ G₁ (…, Z ↔ Y at (γ, β₁, Eγ)) (Wl •) (renameᵗᵐ σ P)
         with G₁'s tag of γ equal to t_γ.

That is `pairW A np_γ t_γ`, `ℰ-world`, and `ℰ-replay≺ᵛ` /
`ℰ-replay≻ᵛ`, which case 6 already composes.  **[sketch]**


## N3: the hypotheses at the innermost bodies

`CastHyp` for `c₂` against `d̃` (`hypF3`, the twin of `Case7Gen`'s
`hypGen` and `Case6Ob`'s `h₂`), built from existing rows:

| variable | source leaf | target leaf | rows |
|---|---|---|---|
| X (`∀instOnly`) | `E⁺` (left-only, behind `rtag β₂`) | `E` (pair) | `Case7Gen.genFromBase`, `genToBase` (left `id α`, right `？β₂`, `β₂!`) |
| X (`genInstPair`) | unread | `E` (pair) | `CaseGenGen`'s `tagP*`, `projP*` |
| Z, Y, `c₁ = inst c₂` | `seals γ₁ [] [rseal β₁] (★⊑★)` | unread | `CaseInstInst`'s sealed rows (`γ₁♯`, `γ₁♭` against `β₁♯`, `β₁♭`) |
| Z, Y, `c₁ = ∀ᶜ c₂` | `pairEntryOf E_γ` | `E_γ` | `Case6Var.genToNew`, `genFromNew` |
| old variables | as before | as before | `VarI-ext6`, `VarI-extP`, once per binder |

Seal environments: `sealed⁺` at Z (for `inst c₂`) and at Y;
`starFreeR` holds since `σR Y′ = β₂` and `σR Y = β₁` are names, not
`★`; `okR` since `β₁ := ★`.  **[sketch]**


## Other shapes of the rows

* **`c₁′ = ∀ᶜ d`** (the right keeps a `∀W` and the target's Y′ is W):
  X occurs in `A₁` (the left keeps X by `id`, mode `X∼X`), so `B″` has
  W at X's positions; there `C₁′`'s body has W, which the source pairs
  with a left binder inside `D`, and `c₁` cannot carry that binder to
  X.  Expected empty, by a positions argument like `instAllAll`.
  **[sketch, not checked]**
* **`c₁′ = inst …` (a chain of `ν̅`s before the `ν`)**: pair 8.  Steps
  5-6 repeat once per right `ν̅` (each takes the next reserved name,
  in the program's order), and N1 moves Y′ past all of them.
  **[sketch]**
* **`c₁ = gen …`** (the left adds a `∀W` that the target pairs with a
  `νW′` inside `d`): one more pair clause outside, as `CaseGenGen`.
  **[sketch]**
* **Left-only binders between X and Z** in the source: the left
  instantiates them as `caseInstOnly` (case 4) does.  **[sketch]**


## Options

| | change | pair 1, pair 2, 3-9 | risk that the proof fails | complexity |
|---|---|---|---|---|
| **P** | none: prove both rows by steps 1-9 with N1-N3 | hold (hand on 1, 2, 4, 5, 7; sketch on the rest) | the composition is new; each part mirrors a checked argument (case 6's core, case 7's `midW`, replay's transfer); the open points are N1's agreement bookkeeping and the two-level replay world | new code about the size of case 6 plus case 7 into `∀⊑∀` (`Case6`, `Case6Ob`, `Case6Var`: 1,484 lines; `Case7Gen`: 800), much of it reused; `F3Rows` and its threading go |
| **Q** | relation: a `Corr` constructor for a right variable bound to an existing name, a precision rule and a clause for a left `∀` against it, so that `v6`'s conclusion is a `𝒱` again (Step 1a's route) | hold (sketch) | higher: a new clause meets A+'s tags, F1's substitution target and the guard; every induction on precision derivations gains a case (`PrecisionSubst`, `SubstLemma`, `Monotone`, `Positions`, `ConvLemma`, …) | high: Step 1a's `CaseBClose`, `CaseBV6`, `CaseBUnwrap` (1,748 lines) ported, plus the relation's new clause through every lemma |
| **R** | precision: make the rows' source-target combination underivable | pairs 1 and 2 no longer related | none for the rows | small, but it narrows the guarantee: pairs 1 and 2 are ordinary programs (a polymorphic function passed where its type is partly dynamized) |

R changes what the theorem says, so it is not an option for the
experiment.  Between P and Q, P has the lower risk (no new definition,
every step has a checked twin) and the lower complexity.


## Recommendation

1. **Record F3 as "no counterexample; the rows are true".**  Pairs 1
   and 2 hit the rows with compiled casts and satisfy them; pairs 3-9
   (smallest bodies, F2's P1 and C1 adapted, two instantiations, a
   chain of `ν̅`s, a left that keeps its inner `∀`) pass.
2. **Choose P**: prove `∀instOnly` and `genInstPair` as stated, with
   the hypothesis read in a replay world that reserves the right's
   names from `β₁` to `β₂`, case 6's core one level down (N2), and the
   induction hypothesis at the innermost bodies with the right's
   binders swapped (N1, N3).  Then `F3Rows` is proved, and the premise
   leaves `castLemma`, `fundamental` and the guarantee.
3. Start with N1 and with N2 as an extraction from `Case6` (case 6
   must still check against it); then `∀instOnly` on pair 1's shape
   (`c₁ = inst c₂`, `c₁′ = gen d`), then the other shapes.
