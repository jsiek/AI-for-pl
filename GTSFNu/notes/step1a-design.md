# Step 1a: seals as coercions (design)

Step 1a of [plan.md](plan.md).  Status: design, before any Agda.  When
the step is done, its content moves into [overview.md](overview.md).

Notation as in the plan: c26's, with `α♯` (seal, `R ⇒ α`) and `α♭`
(unseal, `α ⇒ R`) for a name `α` bound to `R` in the store.


## Example: before and after

The compiled `(ΛX. λx:X. x) [ℕ] 3`, after the type application has
allocated `α := ℕ`.

GTSFImp (now): conversions are a separate term form.

    (λx.x) ↑ (seal α ℕ ↦↑ unseal α ℕ)  ·  3
    —→  ((λx.x) · (3 ↓ seal α ℕ)) ↑ unseal α ℕ       β-reveal-⇒
    —→  (3 ↓ seal α ℕ) ↑ unseal α ℕ                   β
    —→  3                                             conceal-reveal

Step 1a: one cast form, one coercion language.

    (λx.x) ⟨α♯ → α♭⟩  ·  3
    —→  ((λx.x) · 3⟨α♯⟩) ⟨α♭⟩                         β-⇒
    —→  3⟨α♯⟩⟨α♭⟩                                     β
    —→  3                                             α♯ α♭

The rules `β-reveal-⇒`, `β-conceal-⇒`, `id-reveal`, `id-conceal`,
`conceal-reveal` and `blame-reveal`, `blame-conceal` become the cast
rules `β-⇒`, `β-id`, the seal rule `V⟨α♯⟩⟨α♭⟩ —→ V`, and `blame-⟨⟩`.


## The new relation: coercions, not consistency

Adding `α♯` and `α♭` to GTSFImp's evidence `μ ⊢ A ∼ B` makes a
different relation: in effect the composition of consistency and
conversion.  It gets its own name, **`μ ⊢ A ⇝ B`** ("coerces to",
in `Coercion.agda`), and `∼` stays as it is.

* `∼` keeps its role in the source language and the compiler
  (`GradualTerms.agda`, `Elaborate.agda`, `EagerCast.agda`) and all its
  properties.
* `⇝` is the cast calculus's: `M ⟨ c ⟩` takes `c : μ ⊢ A ⇝ B`.  Its
  constructors are `∼`'s (`id`, `↦`, `∀ᶜ`, `!`, `？`, `inst`, `gen`,
  `bot-*`) plus `α♯` and `α♭`.
* An embedding `⌈_⌉ : μ ⊢ A ∼ B → μ ⊢ A ⇝ B`, the identity on
  constructors; the compiler emits `⌈ eager c ⌉`.  Its image is the
  seal-free coercions.

Typing of the seals.  As GTSFImp's conversions do now, a seal records
its representation: `α♯ R : μ ⊢ R ⇝ α` and `α♭ R : μ ⊢ α ⇝ R`.  The
typing of `M ⟨ c ⟩` gains a store check that every seal in `c` agrees
with the store (`Σ ∋ α ⦂ R`), the job `⊢↑`/`⊢↓` do now.  The mode of
`α` must allow seals (GTSF's `seal-or-id`); how this meets GTSFImp's
`Var∼` modes is the first thing to settle in the Agda.

**What holds of `∼` but may fail for `⇝`** (each to be checked; the
statements stay about `∼`):

| property of `∼` | for `⇝` |
|---|---|
| `consistency-iff-common-lower`: `A ∼ B` exactly when `A` and `B` have a common lower bound in imprecision | fails: `α♯ : ℕ ⇝ α`, and `ℕ`, `α` have no common lower bound.  Holds for seal-free `⇝` through `⌈_⌉`. |
| `consistency↔consistency2`: agrees with algorithmic consistency | about `∼` only; nothing to state for `⇝` |
| `consistent-star`: every closed type is `∼ ★` | inherited through `⌈_⌉` |
| symmetry (`symᶜ`) | `α♯` flips to `α♭`; a flipped coercion needs the flipped modes, so it may not hold for every mode |
| evidence is unique up to `eager`'s normal form (what `EagerCast` relies on) | may fail: with `α := ★`, both `α♯` and a projection at `α` have type `★ ⇝ α`.  The modes must keep them apart (a name either seals or tags), or the relation's cast-precision rules must say which coercions they relate. |
| the cast lemma never meets a seal | fails: seals now reach it (the conversion lemmas become its rows) |


## Instantiating `∀X.c` when `c` is a seal coercion (open)

Today `∀` over evidence and `∀` over a conversion reduce differently:
the conversion's rule allocates.

    β-∀          (V ⟨∀ᶜ c⟩) ⦂∀ B [C]  —→         (V ⦂∀ A [C]) ⟨c[C]⟩
    β-reveal-∀   (V ↑ ∀↑ c) ⦂∀ B [A]  —→_{β:=A}   ((⇑V ⦂∀ C [β]) ↑ c) ↑ 〖β, A ↑ B〗

Example: `(ΛX. ΛY. λx:X. x) [ℕ] [𝔹]`.  `[ℕ]` allocates `α := ℕ` and
wraps `∀Y. α♯ → α♭`.  Then `[𝔹]`:

* (i) c26's rule, `β-∀` for every `∀X.c`: the inner `ΛY` allocates
  `β := 𝔹`; one allocation.
* (ii) GTSFImp's semantics: `β-reveal-∀` allocates `β := 𝔹`, then the
  inner `ΛY` allocates `β′ := β`; two allocations, as now.

(ii) keeps Step 1a a change of representation (the relation's worlds
and replay see the same runs), at the price of two rules for one
constructor, chosen by whether its body holds seals; that is only
coherent if no `∀X.c` body mixes seals with tags, which compiled
programs never produce in Step 1a.  (i) changes the runs, which Step 2
does anyway.


## Counterexample hunt (before the Agda)

* Do mixed coercions arise by reduction in Step 1a?  Expected: no;
  `β-⇒`, `β-∀`, `β-inst`, `β-gen` split or substitute, and compiled
  casts are seal-free.
* The proxies `B[α♯]` leaves, such as `id_ℕ → α♭`: are they values
  where the conversions were (`RevealValue`, `ConcealValue`)?
* `α!` and `α♯` on one name (c26, 2520-2542): can a Step 1a run tag at
  a name that is also sealed?
* Every conversion-lemma case (`ConvLemma`, `ConvMain`, `ConvRight`,
  `ConvClose`, `ConvLambda`): which cast-lemma row it becomes, and
  whether the row's precision premise holds.
