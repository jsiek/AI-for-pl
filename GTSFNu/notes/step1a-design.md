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
with the store (`Σ ∋ α ⦂ R`), the job `⊢↑`/`⊢↓` do now.

Modes (decided 2026-12-15): as in GTSF, a seal needs its own mode.
GTSFImp's `Var∼` (`X∼X`, `X∼★`, `★∼X`, `★∼X∼★`) gains a fifth mode
`X♯`, GTSF's `seal-or-id`: at a variable of mode `X♯`, `α♯`, `α♭` and
`id` are allowed and tags are not; `flipVar∼ X♯ = X♯`.  This is chosen
now so that Step 2's mixed coercions, such as `ν̅α. α♯→α♭` (GTSF's
`instᵈ` gives the bound variable `seal-or-id`), already type in 1a's
datatype.  Open: the mode `μ` of a cast is chosen per cast, so modes
alone do not stop one cast from sealing at `α` and another from
tagging at `α` (see the counterexample hunt).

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


## Instantiating `∀` over a seal coercion (decided: keep GTSFImp's runs)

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
* (iii) GTSF's ν design now, merging Step 2 into 1a: one allocation
  per type application, made by the binder.

**Decided (2026-12-15): (ii).**  Step 1a stays a change of
representation: the relation's worlds and replay see the same runs,
and a build of Step 1a is a checkpoint before Step 2 changes the runs.
(iii) was rejected because it would make 1a one large step carrying
Step 2's open checks; (i) because it changes the runs without Step
2's payoff.

How (ii) is represented: the rule cannot be chosen by looking inside
the body, because `∀Y. id` arises both as evidence (`∀ᶜ id`) and as a
generated reveal (`∀↑ id↑`), and the two must reduce differently
(otherwise `det` fails).  So `⇝` keeps a second, temporary
constructor `∀♯X.c` for the generated `∀` (the reveal's), reduced by
the allocating rule; `∀X.c` keeps `β-∀`.  Step 2 deletes `∀♯` and its
rule.  This is a departure from c26 for one step only; its rows in the
cast lemma are the throwaway (`β-reveal-∀` and `β-conceal-∀` appear 32
times in 12 files).


## Counterexample hunt (before the Agda)

Results, by hand against `Reduction.agda`; none blocks the step.

* **Mixed coercions by reduction: none [hand].**  `β-inst` and
  `β-gen` produce a reveal and an evidence cast as two separate casts
  (`⇑V ⟨c⟩ ↑ 〖α, C ↑ B〗`); `β-⇒` splits a coercion into its parts;
  `β-∀` substitutes into evidence only.  Compiled casts are seal-free.
  So with no `;` every cast is either evidence or a seal coercion.
* **`α!` and `α♯` on one name: already in GTSFImp, nothing new
  [hand].**  `β-gen` casts by `c`, which tags at the new `α` (mode
  `★∼X`), next to a reveal at `α`; O1's more precise program holds
  `3⟨α₁♯⟩⟨α₁!⟩`.  Each cast has its own mode environment, so each is
  consistent on its own.  c26's invariant (i) ("if `G = α` then
  `α ∉ dom(Σ)`") is not one of GTSFImp's, and the relation already
  copes; 1a keeps the two kinds in separate casts as now.
* **Values [hand].**  `Inert` gains `α♯` (as `ConcealValue seal`) and
  `∀♯X.c` (as `RevealValue all`, `ConcealValue all`); `c → d` is
  already inert; `V⟨α♭⟩` alone is not a value, as now.
* **Identities: to check in the Agda.**  `⇝`'s `id` is at atoms only
  (`Atom A`), the conversions' `id↑ A` at any type.  Generation
  (`〖_,_↑_〗`, `makeConceal`) produces identities only at atoms; no
  literal `id↑` at a compound type occurs, but proofs may use `id↑ A`
  for an abstract `A`.
* **`∀♯X.c` outside its own rows, and the conversion lemmas' new
  rows: to check in the Agda.**  Each conversion lemma (`ConvLemma`,
  `ConvMain`, `ConvRight`, `ConvClose`, `ConvLambda`) should become the
  cast-lemma rows for seal coercions, with the same proof.


## Findings during the Agda

**A compound identity reveal has no `⇝` counterpart with the same
run.**  `proof/DGG/Example12Worlds.agda` writes by hand

    (polyId ↑ ∀↑ (id↑ (X ⇒ X))) ⦂∀ (X ⇒ X) [ℕ] · c

After `β-reveal-∀`, the inner `V ↑ id↑ (X ⇒ X)` takes one
`id-reveal` step to `V`.  In `⇝`, `id` is at atoms only, so the
nearest coercion is `∀♯ (id X ↦ id X)`.  After `β-∀♯`,
`V ⟨id X ↦ id X⟩` is a value, and the application then takes `β-⇒`
and two `β-id` steps instead.  Generation never produces a compound
identity (`〖_,_↑_〗` and `makeConceal` put `id` at atoms only), so no
compiled program's run changes.  Only hand-written proof examples in
`proof/DGG` are affected (`Example12Worlds`, and `Examples2`'s
`nat-chain-target-id-X-reveal`); their expected runs change.  With
`∀♯ (id (＇0) ↦ id (＇0))`, Example 2 of `Examples2` (`P = ƛ x. x`,
applied to 7) takes 10 steps instead of 8:

    β-∀♯, β-Λ, β-⇒, β-⇒ (on id↦id), β-id, β-⇒, β,
    seal-unseal, β-id, seal-unseal

The old run was `β-reveal-∀, β-Λ, β-reveal-⇒, id-reveal,
β-reveal-⇒, β, conceal-reveal, conceal-reveal`.  The extra steps
come from the function identity: one `β-⇒` and two `β-id` replace one
`id-reveal`.  Its checkpoints moved accordingly.  Every other example
run keeps its length and shape, with rules renamed.

**Substitution into a coercion needs composites.**  `subst∼` maps a
tag at a variable to the tag at its image.  With seals that is not
closed: in `_! ⦃＇X⦄ (Z ♭ ＇X)` (unseal `Z` to `X`, then tag at `X`),
opening the `∀` that binds `X` at `ℕ` would need `Z ♭ ℕ` followed by a
tag at `ℕ`, a composite.  The cast calculus only ever substitutes in
two ways, and in both, a variable that may be tagged goes to a
variable or to `★`.  Opening a `∀` at `C` maps the bound variable,
whose mode is `X∼X`, so it is never sealed or tagged.  Closing an
instantiation at `★` maps a tagged variable to `★`, where the
composite is the unseal `Z ♭ ★`.  So `SubstEnv⇝` extends
`SubstEnv∼` with fields that give these composites concretely.
`subst⇝` covers every coercion, and `⌈_⌉` commutes with it
(`proof/Coercion.agda`).

**The store check must also say where seals may occur.**  If the
check `Σ ⊢♯ c` only asks that every seal agree with the store,
progress fails:

    (Λ ($3⟨ℕ!⟩)) ⟨ (∀♯ (id ★)) ! ⟩ : ★

passes the check but is stuck, because no rule reduces `!` over a
`∀♯`.  And `(Λ ($3⟨ℕ!⟩)) ⟨ gen (∀♯ (？ id(＇1))) ⟩` is not `GenSafe`,
so neither `β-gen` nor the value form applies.  In GTSFImp, a
conversion could not appear inside evidence.  So `Σ ⊢♯ c` now admits
exactly GTSFImp's shapes: embedded evidence `⌈ e ⌉` (`♯-⌈⌉`), `↦` of
valid coercions, seals and unseals that agree with the store, and
`∀♯` of a coercion valid under `store-lift Σ`.  Seals, unseals and
`∀♯` occur only outside embedded evidence.  This is GTSFImp's
syntactic split restated as a typing condition.

**Local choices.**

* Generation (`〖_,_↑_〗`, `makeConceal`) is polymorphic in the mode
  `μ`, with an instance `μ ‼ X ≡ X♯`, because the domain of `↦` is at
  `flipᵐ μ`.  Reduction wraps it at the canonical mode `sealᵐ` (every
  variable `X♯`): `〖 X , R ↑ B 〗♯`.
* `M ⟨ c ⟩`'s typing `⊢⟨⟩` takes the store check `Σ ⊢♯ c` as a third
  argument.
* `β-inst` gains an equation premise `d ≡ ↑⇝ (c [ ★/0 ]⇝)`, like
  `β-∀`'s `d ≡ c [ C ]⇝`, so proofs can supply `⌈ ↑ᶜ (c [ ★/0 ]ᶜ) ⌉`
  through the commuting lemmas.
* Names: `conceal-reveal` becomes `seal-unseal`; the allocating rule is
  `β-∀♯`; `Inert` gains `seal` and `all♯`; `applyConsistency` becomes
  `applyCoercion` (same syntax `χ ▷ᶜ c`).
