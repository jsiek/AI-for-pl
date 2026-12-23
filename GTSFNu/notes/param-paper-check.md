# Step 3 paper check: relational parametricity for GTSFNu

> **Historical.**  This note describes the separate parametricity relation
> of Step 3 (`ParamWorld`, `ParamRelation`, `Resizing`, `proof/Param/`),
> which is retired.  Its files are at commit `c4b71b1a`.  Parametricity now
> comes from the guarantee's relation: [one-relation.md](one-relation.md).

The paper check that opens Step 3 of [plan.md](plan.md): how GTSFImp's
parametricity proof (PR #247; `GTSFImp/notes/parametricity.md`,
`GTSFImp/ParamWorld.agda`, `GTSFImp/ParamRelation.agda`,
`GTSFImp/proof/Param/`, 9,847 lines in 37 files) should be ported to
GTSFNu's cast calculus.  "parametricity.md" below is GTSFImp's note.

The runs marked "checked" are evaluated by `refl` in
[ParamNuRuns.agda](ParamNuRuns.agda) (`agda --safe notes/ParamNuRuns.agda`
from `GTSFNu/`).  In this note `p` is the coercion `id_ℕ → id_ℕ`, and
`f`, `g`, `k2` are

    f  = (ΛX. λx. x) ⟨ ∀X. (id_X → id_X) ⟩     : ∀X. X ⇒ X
    g  = λy. y                                  : ℕ ⇒ ℕ
    k2 = ΛX. ΛY. λx. λy. x                      : ∀X. ∀Y. X ⇒ Y ⇒ X


## Summary

No lemma the port needs was found false; the step can go on to the
Agda.  Verdicts:

1. **Stop case 1 is gone.**  `(να:=ℕ⇒ℕ. f α ⟨α♯ → α♭⟩) · g` returns
   exactly `g` (checked), where GTSFImp returns `g ⟨c⟩ ⟨c⟩`.  `β-∀•`
   substitutes no type into the cast, so the bound variable's leaves stay
   `id_α`, which `β-id` removes.
2. **Stop case 2 has an analogue, but not at a variable.**
   `k2 [ℕ⇒ℕ] [𝔹] g true` returns `g ⟨p⟩ ⟨p⟩` (checked).  The proxies
   come from the second binder's reveal walking `ℕ ⇒ ℕ`.  Every value at
   a type-variable position is a sealed value `U ⟨α♯⟩`.  The only
   coercions that reach it are `id_α` (removed), `α♭` (opens it), `α!`
   and `？α` (tags, compared by name).  Inert proxies sit only at
   positions of a non-atomic type, where the relation is structural.
3. **`R≈`, `Close`, `IdStep`, `Refl`, `SealFree` and `sem` entries go
   from the relation.**  A type variable is always a name pair, and the
   pair's relation is read only on the payload under the seal, exactly.
   `free-id` says `W = V` for every closed `A` (run 1).  The
   identity-wrapper notion survives only in the statement of free
   theorems with nested instantiations: `free-k` cannot say "returns
   `g`" (run 2).  Section 3 lists three alternatives for it, each shown
   on run 2.
4. **The `∀` clause** quantifies over a new name pair (the newest on
   each side), representation types `T`, `T′` and an arbitrary Kripke
   relation `R`, stored in the stage-indexed world as GTSFImp's `PairRel`.
   It checks for the binder, `ΛX. V`, `β-∀•` and `β-ν•`.  The
   interpretation stays, but only as a vector of name pairs.
5. **`ν̅X. c`** is the binder at `★` (`β-ν̅`), so its cast-lemma row is
   the binder's compatibility proof with the pair carrying `𝒱⟦★⟧`.  The
   seal rows need the pair's relation to be `𝒱⟦R⟧` for the seal's
   representation `R`, which validity supplies.  Tags at names need the
   partial bijection, as in GTSFImp.
6. **GTSFNu specifics break nothing.**  `V α` occurs only at the head of
   a `∀` clause's term, so no allocation shifts it.  `GenSafe` and
   `bot-elim` only make terms stuck, which `ℰ` relates vacuously.
   `bot-intro` blames on both sides.
7. **Cast cases**: every row checks; none inspects an arbitrary
   relation (Section 7).
8. **Port**: of the 9,847 lines, the reveal lemmas, the closure lemmas,
   compositionality and the conversion compatibility (about 3,600 lines)
   are deleted.  The binder is one compatibility lemma built from the
   cast lemma.

**Recommended design.**
* GTSFImp's relation, worlds and `Resizing` as they are, with these
  changes:
  * interpretations are vectors of name pairs;
  * `𝒱⟦X⟧` is GTSFImp's `Sealed` (no closure);
  * the `∀` clause is over a newest name pair carrying `PairRel T T′ R`.
* The cast lemma on coercions closed by renamings (no substitution into
  casts), by structural induction on the coercion.  Its hypothesis
  `Reads`: every variable is a paired name pair, and every variable with
  a seal `X♯R` in the coercion is read as a pair carrying
  `PairRel (R closed) 𝒱⟦R⟧`.
* The binder's compatibility lemma (`compat-ν`) is the bind lemma, then
  `ν-step` on each side, then pairing the new names with `𝒱⟦A⟧ρ`, then
  the value's `∀` clause, then the cast lemma on the binder's coercion,
  then weakening (`Ren`).  This replaces GTSFImp's reveal lemma,
  compositionality and closure lemma.  The cast lemma's `ν̅` row is
  `compat-ν`'s proof at `A = ★`.
* `free-id` exact for every closed `A`; `free-k` per the alternative
  chosen in Section 3.


## 1. Stop case 1: `β-∀` substitutes into casts

**The run** (checked: `run1-result`, `run1-rules`).  The source program
`(λh:∀X. X ⇒ X. h) (ΛX. λx:X. x)` compiles to a term that returns `f`
(checked: `pass-result`).  The source type application `f [ℕ⇒ℕ]`
compiles to the binder, whose reveal is
`(X ⇒ X)⟪α↑ℕ⇒ℕ⟫ = α♯ → α♭`:

    (να:=ℕ⇒ℕ. f α ⟨α♯ → α♭⟩) · g
    —→[α:=ℕ⇒ℕ]  ((f α) ⟨α♯ → α♭⟩) · g                          ν-step
    —→  ((ΛX. λx. x) α) ⟨id_α → id_α⟩ ⟨α♯ → α♭⟩ · g             β-∀•
    —→  (λx. x) ⟨id_α → id_α⟩ ⟨α♯ → α♭⟩ · g                     β-Λ•
    —→  ((λx. x) ⟨id_α → id_α⟩ · g ⟨α♯⟩) ⟨α♭⟩                   β-⇒
    —→  ((λx. x) · g ⟨α♯⟩ ⟨id_α⟩) ⟨id_α⟩ ⟨α♭⟩                    β-⇒
    —→  ((λx. x) · g ⟨α♯⟩) ⟨id_α⟩ ⟨α♭⟩                          β-id
    —→  g ⟨α♯⟩ ⟨id_α⟩ ⟨α♭⟩                                       β
    —→  g ⟨α♯⟩ ⟨α♭⟩                                              β-id
    —→  g                                                       seal-unseal

The rules fired are exactly
`ν-step β-∀• β-Λ• β-⇒ β-⇒ β-id β β-id seal-unseal`.  One allocation;
the result is `g`.  The plan's hand trace is confirmed; the checked
trace has the two `β-id` steps that the hand trace folded into
"`β-⇒, β, β-id`".

**Verdict.**  In GTSFImp, `β-∀` turned the cast's leaves `id X` into
`refl∼ (ℕ ⇒ ℕ) = id_ℕ → id_ℕ`, an inert function cast, and the run
returned `g ⟨c⟩ ⟨c⟩`.  In GTSFNu, `(W ⟨∀X. c⟩) α —→ (W α) ⟨c[X:=α]⟩`
substitutes the *name* `α`, and in the Agda nothing at all (`c`'s
variable 0 is `α`; overview, Section 5, "No substitution into
coercions").  Under `∀X. c` the variable has mode `X∼X`, so its leaves
are `id_α`, which is not inert (`id` is at atoms only) and is removed
by `β-id`.  No reduction rule substitutes a type into a coercion, so
the cast lemma's `∀` row needs no closure (Section 7).


## 2. Stop case 2: identity wrappers from the reveal

**The run** (checked: `run2-result`, `run2-rules`).  `k2 [ℕ⇒ℕ] [𝔹]`
compiles to two binders.  The second binder's reveal is generated on
the type `(ℕ⇒ℕ) ⇒ β ⇒ (ℕ⇒ℕ)`, in which `X` has already been replaced
by `ℕ ⇒ ℕ`:

    r₁ = (∀Y. α ⇒ Y ⇒ α)⟪α↑ℕ⇒ℕ⟫          =  ∀Y. (α♯ → id_Y → α♭)
    r₂ = ((ℕ⇒ℕ) ⇒ β ⇒ (ℕ⇒ℕ))⟪β↑𝔹⟫         =  p → β♯ → p
                                            where p = id_ℕ → id_ℕ

    ((νβ:=𝔹. (να:=ℕ⇒ℕ. k2 α ⟨r₁⟩) β ⟨r₂⟩) · g) · true
    —→[α:=ℕ⇒ℕ]  ((νβ:=𝔹. (k2 α) ⟨r₁⟩ β ⟨r₂⟩) · g) · true      ν-step
    —→          (νβ:=𝔹. (ΛY. λx. λy. x) ⟨r₁⟩ β ⟨r₂⟩) · g · true  β-Λ•
    —→[β:=𝔹]    ((ΛY. …) ⟨r₁⟩ β) ⟨r₂⟩ · g · true                ν-step
    —→  ((ΛY. …) β) ⟨α♯ → id_β → α♭⟩ ⟨r₂⟩ · g · true             β-∀•
    —→  (λx. λy. x) ⟨α♯ → id_β → α♭⟩ ⟨r₂⟩ · g · true             β-Λ•
    —→  ((λx. λy. x) ⟨α♯ → …⟩ · g ⟨p⟩) ⟨β♯ → p⟩ · true          β-⇒
    —→  ((λx. λy. x) · g ⟨p⟩ ⟨α♯⟩) ⟨id_β → α♭⟩ ⟨β♯ → p⟩ · true  β-⇒
    —→  (λy. g ⟨p⟩ ⟨α♯⟩) ⟨id_β → α♭⟩ ⟨β♯ → p⟩ · true            β
    —↠  g ⟨p⟩ ⟨α♯⟩ ⟨α♭⟩ ⟨p⟩                          β-⇒ β-⇒ β-id β
    —→  g ⟨p⟩ ⟨p⟩                                               seal-unseal

Two allocations; the result is `g ⟨p⟩ ⟨p⟩`, not `g`.  The payload that
`α♯` seals is `g ⟨p⟩`: the second binder's reveal proxies the argument
at `ℕ ⇒ ℕ` before the first binder's reveal seals it at `α`.  This is
the analogue of GTSFImp's `g ↓ (id↑ ℕ ↦↓ id↓ ℕ) ↑ (id↓ ℕ ↦↑ id↑ ℕ)`
(parametricity.md, Section 9): GTSFImp's program `k2`, and GTSFImp's
cause (a generator that walks the part of the type where its name does
not occur), now with coercions in place of conversions.

**A contrast: instantiation at a variable** (checked: `run3-result`).
`h = ΛY. λz. (νβ:=Y. f β ⟨β♯ → β♭⟩) · z`, instantiated at `ℕ ⇒ ℕ` and
applied to `g`, returns exactly `g`.  The payload under `β` is
`g ⟨α♯⟩`, a sealed value: where the representation is a name, the
generator leaves `β♯`/`β♭`, never a proxy.

**Which coercions reach a value at a type-variable position.**  In
GTSFImp a *semantic position* (parametricity.md, Section 2) held an
unsealed value at the instance type `T`, read by `sem T T′ R`.  In
GTSFNu a `∀` clause reads its bound variable as a name pair `(α, α′)`
(Section 4), so a value at a variable position has type `α`.  Its
canonical form is `U ⟨α♯⟩`.  The inert coercions are `id_G;G!`, `c → d`,
`∀X. c`, `νX. c` and `α♯`, and only `α♯` has a target that is a name.
An inert `α♯` at `α` itself would be `α ♯ α`, which no store validates
(`α := α` is not a binding).  The table goes through GTSFNu's rules
(`Reduction.agda`) and lists, for each rule that puts a coercion around
a value, what it puts at a position of a name `α`:

| rule | coercion created | at a position of type `α` |
|---|---|---|
| `β-id` | removes `id_A`, `A` atomic | removes `id_α` |
| `β-⇒` | the halves `c`, `d` of an existing `c → d` | a half of a coercion at `α`: one the program or a generator wrote there (below) |
| `ground`, `expand` | `c` and `id_G;G!` / `G?;id_G` | only into or out of `★`; at `G = α` they never fire, since `c : A ⇝ α` with `A ≠ α` at a tag mode does not exist (a seal needs mode `X♯`, a tag mode `X∼★`, `★∼X` or the cross mode; a `ν̅` into `α` needs a body into `α`, so by induction none exists, as in `ev-var-target`) |
| `β-Λ•` | none (GTSFImp's `β-Λ` wrapped a reveal here) | — |
| `β-∀•` | `(W α) ⟨c⟩`, `c` the body | `X` has mode `X∼X`, so `c` has `id_α` there |
| `β-ν•` | `⇑W ⟨c⟩`, `c` the body | `X` has mode `★∼X`: `α!`, `？α` and `id_α` |
| `β-ν̅` | the binder `να:=★. W α ⟨c⟩` | `X` has mode `X♯`: `α♯ ★`, `α♭ ★` and `id_α` |
| `ν-step` | none (the binder's `c` was already there) | — |
| the binder of a source `L [A]` | `B⟪α↑A⟫` | `α♯`/`α♭` at `α`; `id_Y` at every other variable `Y`; `id` at `ι` and `★`; proxies built from `id`, `→`, `∀` at the non-atomic parts of `B` without `α`, which are not variable positions |

Every other rule removes coercions (`tag-untag`, `seal-unseal`),
does not wrap (`β`, `δ-⊕`), or blames.  So at a variable position
the only coercions are `id_α` (removed), `α♭` (opens the seal and
hands the payload back to whoever created `α`), and the tags `α!`, `？α`
(which compare names).  No identity wrapper is inert there.

**Where proxies go.**  Proxies such as `p` sit at positions of a
non-atomic type `C` without free variables of the binder's name.
There the relation is the structural `𝒱⟦C⟧`, and the cast lemma's `→`
and `∀` rows carry a proxy on both sides at once (Section 4, "the
binder").  A proxy can still end up *under* a seal, as `g ⟨p⟩` does in
run 2.  This happens when a value first crosses a later binder's reveal
at a position of type `A`, and only then reaches the seal `α♯` of an
earlier binder `να:=A`.  This needs two instantiations, the earlier
one at a non-atomic `A`.  It matters only to a relation chosen by a
free theorem (Section 3).  The fundamental property pairs every binder's
names with `𝒱⟦A⟧ρ`, which carries proxies on both sides by the cast
lemma.


## 3. Can `R≈` and `IdWrap` go?

**From the relation: yes.**  Example (run 1, read through the
relation): the `∀` clause of `f` at a pair `(α, α′)` carrying
`R = {(g, g)}` hands `f α` and `f α′` the arguments `g ⟨α♯⟩` and
`g ⟨α′♯⟩`.  These are related at `X` because `(g, g) ∈ R`.  The results
come back as `U ⟨α♯⟩` and `U′ ⟨α′♯⟩` with `(U, U′) ∈ R`, so `U = g`.
Nothing in `f`'s run touched the payload: Section 2's table shows that
no rule puts a coercion under a seal.  So the variable clause is
GTSFImp's `Sealed` with the pair's relation read exactly, and the
following are deleted from `ParamRelation`: `Entry`/`sem`, `Refl`,
`SealFree↑`, `SealFree↓`, `IdStep`, `Close`.

**`free-id` exact for every closed `A`: yes.**  The reveal of
`X ⇒ X` at any `A` is `α♯ → α♭`, so the argument is sealed bare and the
result unsealed bare.  The statement merges GTSFImp's `free-id` and
`free-id-atom`:

    free-id : ⟨ 0 , ∅ , [] ⟩ ⊢ F ⦂ ∀X. X ⇒ X → Value V
      → (να:=A. F α ⟨α♯ → α♭⟩) · V —↠ W → Value W → W ≐ V   (V weakened)

Run 1 is the case `A = ℕ ⇒ ℕ`, `V = g`.  Exact results also hold for
the other single-instantiation theorems of parametricity.md, Section 10, because
their reveals hold only seals and `id` at atoms:
* `(X ⇒ X ⇒ X)⟪α↑A⟫ = α♯ → α♯ → α♭`;
* `(X ⇒ ι)⟪α↑A⟫ = α♯ → id_ι`;
* `X⟪α↑A⟫ = α♭`;
* `((X ⇒ X) ⇒ X ⇒ X)⟪α↑A⟫ = (α♭ → α♯) → α♯ → α♭`.

**`free-k` exact: no.**  Run 2: `k2 [ℕ⇒ℕ] [𝔹] g true` returns
`g ⟨p⟩ ⟨p⟩`.  The relation `R_X = {(g, g)}` for `X` does not hold of
the payload `g ⟨p⟩` that `α♯` seals, and no relation makes the result
`g`.  This is a free theorem's statement, not a lemma the port needs;
GTSFImp's `free-k` was "up to identity wrappers" too.  The
alternatives, each on run 2:

* **(a) Keep the language; the wrappers move into the theorem.**
  `free-k` chooses `R_X = {(a ⟨q⟩, a ⟨q′⟩) | q, q′ reflexive proxies
  at A}` (built from `id` at atoms, `→`, `∀`; no conversions, so no
  `SealFree`).  It concludes that `W` is `a` under reflexive proxies.
  On run 2: `W = g ⟨p⟩ ⟨p⟩`, with `p` reflexive.  `IdWrap` survives in
  `FreeTheorems` only, over `⇝`.
* **(b) c26's `id_A` at every type.**  c26 has `id_A : A ⇒ A` for every
  `A` (line 2477); GTSFNu has `id` at atoms only.  If `⇝` gets `id_C`
  at every `C`, `β-id` fires at every type, and the generator emits
  `id_C` wherever its name does not occur in `C`, then
  `r₂ = id_{ℕ⇒ℕ} → β♯ → id_{ℕ⇒ℕ}`.  The argument becomes
  `g ⟨id_{ℕ⇒ℕ}⟩ —→ g`, and run 2 returns `g`, so `free-k` holds with
  `R_X = {(g, g)}`.  Cost: `Coercion`, `Reduction`, `Eval`, type
  safety, and the DGG's cast and conversion lemmas gain an `id` row at
  non-atomic types.  This is GTSFImp's option (C) (parametricity.md,
  Section 9), and it moves GTSFNu toward c26.
* **(c) State `free-k` only relationally.**  `free-k-rel` with
  `R_X = 𝒱⟦A⟧`: `W` and `a` are related at `A`.  On run 2: `g ⟨p⟩ ⟨p⟩`
  and `g` are related at `ℕ ⇒ ℕ`, which says that `W` behaves as `g`
  without naming its shape.

Not chosen here.  None of them affects the relation or the fundamental
property.


## 4. The `∀` clause

**Example first.**  For `f` against itself at `∀X. X ⇒ X`, the clause
gives, for every future world `w′`, new names `α` (left) and `α′`
(right), types `T`, `T′` and relation `R`: `f α` and `f α′` are related
at `X ⇒ X`, with `X` read as `(α, α′)`, in the world `w′` extended by
`α`, `α′` and the pair `(α, α′)` carrying `R` at `T`, `T′`.  The binder
`να:=ℕ⇒ℕ. f α ⟨α♯ → α♭⟩` uses it with `T = T′ = ℕ ⇒ ℕ` and
`R = 𝒱⟦ℕ ⇒ ℕ⟧`; `free-id` uses it with `R = {(g, g)}`.

**Statement**, in GTSFImp's notation (`ParamRelation.agda`, the `∀`
clause, lines 254-262):

    𝒱 (suc k) w ρ (∀X. B) V V′  =
      𝒱 k ⌊w⌋ ρ (∀X. B) V V′
      ∧ resize (∀ w′ (e : w′ ⊒ w) (T : Ty m′) (T′ : Ty n′)
                 (R : SemRel) (κ : Kripke R)
          → ℰ (suc k) (newPair w′ T T′ R κ) (ρ ↑ᴵ e ,ᴺ (0 , 0)) B
               (wkTm (leL e) V •) (wkTm (leR e) V′ •))

    newPair w′ T T′ R κ  =  pairW (allocR (allocL w′)) 0 0
                              (PairRel (⇑T) (⇑T′) R) (fresh-new w′)

`0` is the newest name on each side (de Bruijn), `V •` is `V α`, and
`_,ᴺ_` extends the interpretation by a name pair.  This is GTSFImp's
clause with two changes.  The term is `V α` in place of `V ⦂∀ B [T]`.
The interpretation gets the name pair in place of `sem T T′ R`.  The
`PairRel` that `compat-Λ` built in GTSFImp after its reveal is now
built by the clause itself.  `ℰ` is at `suc k`, the clause's own
stage, because `V α` always steps before it is a value.

**The variable clause** is GTSFImp's `Sealed`, with seals as
coercions: `𝒱 (suc k) w ρ X V V′` holds if `V = U ⟨α ♯ T⟩`,
`V′ = U′ ⟨α′ ♯ T′⟩`, `(α, α′) = ρ X` is paired in `w` with
`PairRel T₀ T₀′ R`, `T = T₀`, `T′ = T₀′`, and `R k ⌊w⌋ U U′`.
Recording the types is still needed: `seal-unseal` fires only when the
seal's and the unseal's representations agree (`Reduction.agda`,
line 248).

**Checks.**

* **The binder** (`compat-ν`), on run 1.  The bind lemma brings `L` to
  values `V`, `V′` related at `∀X. C`, here `f`, `f`.  The left
  `ν-step` allocates `α := ℕ⇒ℕ`.  Right anti-reduction takes the
  right's `ν-step` (`α′ := ℕ⇒ℕ`) and pairs `(α, α′)` with
  `PairRel (ℕ⇒ℕ) (ℕ⇒ℕ) 𝒱⟦ℕ⇒ℕ⟧`.  The `∀` clause at that pair relates
  `f α` and `f α′` at `X ⇒ X`.  A bind over `□ ⟨α♯ → α♭⟩` then applies
  the cast lemma to `α♯ → α♭`, under `ρ` extended by `α ↦ (α, α′)`:
  * the argument `W ⟨α♯⟩` is related at `X`, because `𝒱⟦ℕ⇒ℕ⟧(W, W′)`
    holds one stage down (downward closure);
  * the result `U ⟨α♯⟩` unseals to `U`, related by `𝒱⟦ℕ⇒ℕ⟧`, paid by
    the left `seal-unseal` step.

  The target type `⇑(ℕ ⇒ ℕ)` under `ρ, α ↦ (α, α′)` is `𝒱⟦ℕ ⇒ ℕ⟧ρ` by
  weakening (`Ren`).  In general the cast lemma at `B⟪α↑A⟫` goes
  from `𝒱⟦B⟧` with `α` paired to `𝒱⟦A⟧ρ`, to `𝒱⟦B[α:=A]⟧ρ`.  This is
  the reveal lemma the plan asks for, and it is not a separate lemma:
  * at `α` the seal rows apply (Section 5);
  * at another variable `Y`, `id_Y` steps away;
  * at `ι` and `★`, `id` steps away;
  * at a proxy (`p` in run 2), the `→` and `∀` rows apply on both sides.

  Nothing substitutes into the relation, so GTSFImp's compositionality
  (`ℰ-comp`) is not needed either: the only use of `A` is the pair's
  relation `𝒱⟦A⟧ρ`, read through weakening at the seals' representation
  `⇑A`.  The binder's coercion need not be a generated reveal.  Any
  `c` valid at `Σ, α := A` works, because validity says every seal at
  `α` has representation `A`.
* **`ΛX. V`** (`compat-Λ`).  Given a pair `(α, α′)` with any `R`:
  `(ΛX. V) α —→ V` by `β-Λ•` on each side, with nothing wrapped.  The
  body's hypothesis at `ρ, X ↦ (α, α′)` closes the case, after one
  left step and one right anti-reduction step.  GTSFImp's `compat-Λ`
  needed `rev2ℰ` (the two-sided reveal) here; GTSFNu needs nothing.
* **`β-∀•`**: `(W ⟨∀X. c⟩) α —→ (W α) ⟨c⟩` on each side, at the
  clause's pair and `R`.  `W`'s own clause at that pair `(α, α′)` and `R`,
  then the cast lemma on `c` with `X ↦ (α, α′)`.  At `X`, `c` has only
  `id_α` (mode `X∼X`).  `R` is not inspected.
* **`β-ν•`**: `(W ⟨νX. c⟩) α —→ ⇑W ⟨c⟩`.  `⇑W` is related at `⇑A` by
  monotonicity and weakening, then the cast lemma on `c` with
  `X ↦ (α, α′)` at mode `★∼X`.  The rows at `X` are `α!` and `？α`
  (Section 5).  `R` is not inspected.

**Is an interpretation still needed?**  Yes, but only as a map from type
variables to name pairs.  The relation is indexed by the program's
type `B`, and three kinds of variable need a partner name:
* the `Λ`-bound variables of an open term (the fundamental property's
  closing, GTSFImp's `ρᴺ`/`Paired`);
* the bound variable of each `∀` clause (variable 0 of `B`);
* the binder's and `ν̅`'s new variable inside the cast lemma.

No entry carries a relation or a type, since the world holds both.
So `Interp Δ m n = Vec (Fin m × Fin n) Δ` (or levels), and
`σL ρ`, `σR ρ` are renamings.  The casts are then read through
renamings (`rename⇝`), never through substitution (`subst∼`), because
no variable is ever read as a type.  One could index `𝒱` by left
types over the store and read the right type off the world's
bijection.  That saves the vector but changes every statement of
`Mono`, `Ren` and `Compat`, so it is not recommended.


## 5. `ν̅X. c`, seals and tags

**`ν̅`, on `instExample`** (`Example.agda` 146, overview Section 6):
`f ⟨ν̅X. (X♯ → X♭)⟩` steps by `β-ν̅` to `να:=★. f α ⟨α♯ → α♭⟩`, and
then allocates.  The cast lemma's row: `β-ν̅` on each side (pure), then
exactly the binder's proof of Section 4 at `A = ★`.  Both sides
allocate (`α := ★`, `α′ := ★`) and are paired with
`PairRel ★ ★ 𝒱⟦★⟧ρ`.  Then the value's `∀` clause at that pair, then
the cast lemma on the body `c` with `X ↦ (α, α′)`.  `X` has mode `X♯`,
and validity binds it to `★`, so its seals have representation `★`,
matching the pair.  Last comes weakening from `⇑B` to `B`.  The
recursion is on `c`, a part of `ν̅X. c`.  GTSFImp's `inst` row needed
the closed cast `c [★/0]ᶜ`, the size measure `castSize` and
compositionality; all three go.  `𝒱⟦★⟧` must be stored in the world
because a name created later can tag a value that reaches `α`'s
payload (parametricity.md, Section 4).  GTSFImp's stage-indexed `Rel k`
already does this.

**Seals.**
* `α ♯ R`: from `𝒱⟦R⟧ρ (W, W′)` to `W ⟨α♯⟩`, `W′ ⟨α′♯⟩`, a value
  related at `α`.  This needs the pair's relation to hold of `W, W′`
  one stage down, which is downward closure if the pair carries
  `𝒱⟦R⟧ρ`.
* `α ♭ R`: a value related at `α` is `U ⟨α ♯ T⟩` with `T` the pair's
  recorded type.  `T = R` (`Reads`), so `seal-unseal` fires on each
  side, and the payload is in `𝒱⟦R⟧ρ`, one stage down, paid by the left
  step.
* `seal-unseal` is the `α♭` row on a sealed value.  Run 1 ends with it.

So the cast lemma's hypothesis `Reads` says that every variable with a
seal in `c` is read as a pair carrying `PairRel (R closed) 𝒱⟦R⟧ρ`.  In
source-shaped terms this follows from validity: a `Λ`-bound variable
has no store entry (`store-lift`), so it has no valid seal.  The
seals are only at the binder's name (representation `A`) and at
`ν̅`-bound names (representation `★`).  A `∀` clause's pair, which
carries an arbitrary `R`, is never sealed by the program, only by the
binder that consumes the clause.

**Tags at names, on `blameExample`** (overview, Section 6:
`true ⟨β♯⟩ ⟨β!⟩ ⟨？α⟩` blames by `tag-untag-bad`).  The `★` clause
relates `U ⟨γ!⟩` to `U′ ⟨γ′!⟩` when `(γ, γ′)` is paired and the
payloads are related at `γ`, sealed with `γ`'s relation.  At `？α`, with
`(α, α′)` paired:
* if `γ = α` then `γ′ = α′` (the pairs form a function), and both
  untag;
* if `γ ≠ α` then `γ′ ≠ α′` (the pairs are injective), and both blame.

The pairs must form a partial bijection, as in GTSFImp (a field of the
world).  `α!` goes the other way and reads nothing.  These rows serve
`νX. c` bodies (mode `★∼X`) and cross-mode casts at `Λ`-bound
variables in source programs, for example `x ⟨X!⟩` with `x : X`.
GTSFImp's `Sem` assumes the term's type variables are paired in the
world (parametricity.md, Section 8, item 5); that stays.


## 6. GTSFNu specifics

**`V α` only at the newest name; a shifted `V α` becomes `blame`.**
Example (overview, "No RuntimeOK"): `(να′:=B. L α′ ⟨e⟩) · (V α)` steps
to `… · blame` because the left part allocates first.  In the relation
a `V α` occurs only as the whole term of a `∀` clause, `ℰ (V α) (V′ α′)`,
or in the hole of a frame (`□ ⟨c⟩`, `να:=A. □ α ⟨c⟩` inside the
binder).  A frame's other parts are evaluated after the hole, so no
allocation happens while a `V α` waits.  The source-shaped terms of the
fundamental property contain no `•`.  Kripke monotonicity of `𝒱`
renames values along world extensions.  It composes renamings, which
`renameᵗᵐ-∘` gives for `•` too, `blame` included
(`proof/TermRename.agda` 383-386).  `ℰ` itself is never moved to a
future world (GTSFImp's relation needs only anti-reduction for `ℰ`).
No lemma breaks.

**`GenSafe`.**  Example: `V ⟨νX. ν̅Y. d⟩` is invalid; neither a value
nor a redex.  The cast lemma's `ν` row then has a stuck left term, and
`ℰ` relates a stuck left term to anything.  So parametricity does not
use `GenSafe`.  If `c` is `GenSafe`, `V ⟨νX. c⟩` is a value and the row
is Section 4's `β-ν•` check.

**`bot-elim`, `bot-intro`.**  `V ⟨bot-intro⟩ —→ blame` on both sides
(`botIntroExample`, `Example.agda` 107).  `V ⟨bot-elim⟩` has no rule and
is not a value, so it is stuck: vacuous.  The free theorem at `∀X. X`
stays exact.  The binder's reveal of `X` is `α♭`; with `R = ∅`, a
result `U ⟨α♯⟩` would need `R(U, U′)`, so `F [A]` blames or diverges.

**New bind-lemma frame.**  The binder's body `να:=A. □ α ⟨c⟩` is an
evaluation context (`ξ-ν`), and `blame-ν` propagates blame.  When the
hole allocates, `A` and `c` are renamed under the binder
(`applyCoercionᵇ`).  `PlugInv` and `Bind` gain this frame, as the
DGG's proof did (overview, "The binder's body is an evaluation
context").

**Replay.**  Not needed, as in GTSFImp.  The relation relates a program
to itself, and names are paired right after both sides allocate (the
binder, `ν̅`).  The DGG needs replay because its right program can
instantiate before its left one.  Here the left drives, and the right
is anti-reduced through its own allocation at the program point where
the left allocated.


## 7. Paper check of the cast cases

The cast lemma, for a coercion `c : μ ⊢ A ⇝ B` of the program read
through the renamings `σL ρ`, `σR ρ`, under `Reads w ρ c`:

    𝒱 k w ρ A V V′ → Value V → Value V′
      → ℰ k w ρ B (V ⟨ rename⇝ (σL ρ) c ⟩) (V′ ⟨ rename⇝ (σR ρ) c ⟩)

by induction on the stage, then on `c` (structural; no `castSize`).
Every relation below is either structural or the world's; "not
inspected" means the row never reads an arbitrary pair's `R`.

| row | run on each side | argument | inspected |
|---|---|---|---|
| `id_A`, `A` atomic | `β-id` | the value itself | no |
| `c → d` | value (inert); applied: `β-⇒` | bind lemma, `c` at the argument (flipped mode), `d` at the result; proxies such as `p` are this row with `id` leaves | no |
| `c;G!`, `ground` | `ground` factors; then a value | as in GTSFImp (`CastTag`); at `G = α` the `★` clause through the world's pair | no |
| `G?;c`, `expand` | `expand`; `tag-untag` or `tag-untag-bad` | grounds as in GTSFImp (`CastInj`); at `G = α`, the partial bijection (Section 5) | no |
| `∀X. c` | value; at a pair: `β-∀•` | the value's clause at the row's pair, then `c` with `X` a name, leaves `id_α` | no |
| `νX. c` | value if `GenSafe c`, else stuck; at a pair: `β-ν•` | `⇑V` by monotonicity and weakening, then `c` with `X` a name at `★∼X` (tags) | no |
| `ν̅X. c` | `β-ν̅`, then `ν-step` | the binder's proof at `A = ★`: pair with `𝒱⟦★⟧`, the value's clause, `c`, weakening | `𝒱⟦★⟧` only (structural) |
| `α ♯ R` | value | the pair carries `𝒱⟦R⟧` (`Reads`): downward closure | `𝒱⟦R⟧` only |
| `α ♭ R` | `seal-unseal` (recorded type = `R`) | payload in `𝒱⟦R⟧`, one stage down, paid by the left step | `𝒱⟦R⟧` only |
| `bot-intro` | `blame-bot-intro` | both blame | no |
| `bot-elim` | stuck | vacuous | no |

Compared with parametricity.md, Section 5:
* the `∀ᶜ` row, the one that failed, needs no closure, because nothing
  is substituted;
* `inst` becomes `ν̅`, now a binder, with no compositionality and no
  closed cast `c [★/0]ᶜ`;
* `gen` becomes `ν`, which allocates nothing, so there is no `rev2ℰ` and
  no pairing in the row;
* the seal rows are new; they take the place of GTSFImp's
  reveal/conceal lemmas and need no kit;
* the closure of `𝒱⟦A⟧` under identity casts and conversions (needed
  there so that type application could choose `R = 𝒱⟦A⟧`) is not
  needed: the binder's proxies are handled by the `→` and `∀` rows on
  both sides.


## 8. Port estimate

Line counts are GTSFImp's.  "Kept" means kept nearly as is, with
GTSFNu's syntax (seals as coercions, `⇝` in place of `∼` in values).

| module | lines | verdict | reason |
|---|---|---|---|
| `Resizing.agda` | 77 | kept | the hypothesis and `Prop` connectives do not depend on the calculus |
| `ParamWorld.agda` | 249 | kept | level-indexed worlds storing `Rel k`, partial bijection, `bnd`, truncation: unchanged |
| `ParamRelation.agda` | 307 | rewritten (smaller) | `Entry`/`sem`, `Refl`, `SealFree`, `IdStep`, `Close` deleted; `Interp` becomes name pairs; `SealAt` matches `U ⟨α ♯ T⟩`; the `∀` clause of Section 4; `IdWrap` moves to `FreeTheorems` if alternative (a) is chosen |
| `Parametricity.agda` | 75 | kept (statements adjusted) | type application is the binder; `free-id` exact at every closed `A` (merges `free-id-atom`) |
| `FreeTheorems.agda` | 210 | rewritten (statements) | binder form; exact where Section 3 says so; `free-k` per the chosen alternative |
| `ParametricityExamples.agda` | 317 | rewritten | binder runs; `f [ℕ⇒ℕ] g` now returns `g`; `k2` returns `g ⟨p⟩ ⟨p⟩` |
| `proof/Param/Wk.agda` | 174 | kept | store growth and world-extension algebra |
| `proof/Param/Mono.agda` | 365 | kept (smaller) | the `sem`/`Close` cases (`Close-var`, the `Close` part of `SealedS-kripke`) go |
| `proof/Param/Expr.agda` | 179 | kept | values, blame, prepending steps |
| `proof/Param/PlugInv.agda` | 112 | kept, one frame more | the binder frame `να:=A. □ α ⟨c⟩` with `ξ-ν` and `blame-ν` |
| `proof/Param/Bind.agda` | 205 | kept, one frame more | as `PlugInv` |
| `proof/Param/BindSide.agda` | 246 | deleted | its users are the one-sided reveal and closure lemmas; every binder and cast row binds on both sides |
| `proof/Param/Compat.agda` | 340 | kept | variables, constants, blame, `λ`, application, primitives; `Sem`, `𝒢` over name-pair interpretations |
| `proof/Param/CompatTyAbs.agda` | 232 | rewritten (small) | `β-Λ•` on both sides and the body's hypothesis; no `rev2ℰ` |
| `proof/Param/CompatTyApp.agda` | 159 | rewritten as `compat-ν` | the binder (Section 4): bind, `ν-step`, pair with `𝒱⟦A⟧ρ`, clause, cast lemma, `Ren` |
| `proof/Param/CompatConv.agda` | 82 | deleted | conversions are gone |
| `proof/Param/CompatCast.agda` | 86 | kept | closing by renamings; `Reads` from validity |
| `proof/Param/Comp.agda` | 309 | mostly deleted | keep `RA`/`EA` (`𝒱⟦A⟧ρ` as a stored relation, for the binder and `ν̅`); `ℰ-comp`, `𝒱-subst`, `SubstOK` go |
| `proof/Param/Ren.agda` | 179 | kept | weakening drops the binder's and `ν̅`'s variable from the target type |
| `proof/Param/Pairs.agda` | 176 | kept | `restrictS`, `PairRel`, uniqueness of a pair's relation and partner, making and reading sealed pairs |
| `proof/Param/Closure.agda` | 429 | deleted | no identity wrapper at a variable position (Section 2) |
| `proof/Param/ClosureR.agda` | 266 | deleted | as `Closure` |
| `proof/Param/Reveal.agda` | 738 | deleted | the reveal is the cast lemma at the generated coercion |
| `proof/Param/RevealR.agda` | 843 | deleted | as `Reveal` |
| `proof/Param/RevealKit.agda` | 247 | deleted | its `unsealV`/`sealV` are the seal rows |
| `proof/Param/RevealPair.agda` | 236 | deleted | no two-sided reveal at `Λ` |
| `proof/Param/RevealSyntax.agda` | 239 | deleted | seal-free generated conversions are gone; the generator's typing is in `proof/CompileTyping` |
| `proof/Param/CastVar.agda` | 428 | rewritten | `CastLemma` on coercions read through renamings; `Reads` with the seal condition; base cases |
| `proof/Param/CastFun.agda` | 118 | kept | the `→` row |
| `proof/Param/CastTag.agda` | 465 | kept | the fused tag and `ground` |
| `proof/Param/CastInj.agda` | 193 | kept | the fused projection and `expand` |
| `proof/Param/CastAll.agda` | 305 | rewritten (small) | `β-∀•` at the pair; `Open.castEq` and `refl∼ T` leaves go |
| `proof/Param/CastGen.agda` | 325 | rewritten (small), as the `ν` row | `β-ν•`: no allocation, no pairing, no `rev2ℰ` |
| `proof/Param/CastInst.agda` | 360 | rewritten, as the `ν̅` row | the binder's proof at `★`; no `c [★/0]ᶜ`, no `ℰ-comp` |
| (new) seal rows | — | new | `α♯` and `α♭` (Section 5) |
| `proof/Param/CastLemma.agda` | 99 | rewritten (small) | structural induction on the coercion, no `castSize` |
| `proof/Param/Fundamental.agda` | 66 | kept | the binder case in place of type application and conversions |
| `proof/Param/FreeKit.agda` | 387 | rewritten in part | `instℰ` becomes the binder at a chosen pair and its reveal's shape; `adequate`, `readBase`, `readEmpty`, `bind-app` kept; `readVar` exact |
| `proof/Param/FreeTheorems.agda` | 341 | rewritten | the six theorems in binder form |
| `GTSFImp/notes/ParamCounterexample.agda`, `ParamConvCounterexample.agda` | — | not ported | replaced by `notes/ParamNuRuns.agda` |

Deleted outright: `BindSide`, `CompatConv`, `Closure`, `ClosureR`,
`Reveal`, `RevealR`, `RevealKit`, `RevealPair`, `RevealSyntax`
(3,326 lines), most of `Comp`, and about a third of `ParamRelation`.
`proof/CompileTyping.agda` (`compileᴱ` typing) already exists in GTSFNu.
