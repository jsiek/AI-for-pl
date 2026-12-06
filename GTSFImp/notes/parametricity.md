# Relational parametricity for GTSFImp: design note

Issue #246.  Builds on the graduality relation of PR #238
(`notes/logrel-dgg.md`, `proof/LR/`), which it does not modify.

**Status.**  Two stop-rule cases (Sections 1 and 9) showed that a
type variable's relation cannot be exact: `β-∀` wraps its values in
reflexive casts, and reveals and conceals wrap them in identity
conversions.  **Decision (Jeremy): (A′), the relation reads a type
variable up to identity casts and identity conversions (Section 2);
the language and PR #238 are unchanged.**  Phase 2 (the `--prop`
pilot, Section 7) succeeded; Phase 3 is done (Section 8): the
fundamental theorem and the free theorem for `∀X. X ⇒ X` are proved
(`Parametricity.agda`), as are classic free theorems for five more
types (`FreeTheorems.agda`, Section 10) and the typing lemma for
`compileᴱ` (`CompileTyping.agda`).
Section 3 states the theorems, Section 4 gives the relation, Section 5
the paper check of the cast cases.

## 1. The counterexample

Checked in `notes/ParamCounterexample.agda` (evaluation by `refl`).

```text
f = (Λ X. ƛ x. x) ⟨ ∀ᶜ (id X ↦ id X) ⟩      : ∀X. X ⇒ X
g = ƛ y. y                                   : ℕ ⇒ ℕ
c = id ℕ ↦ id ℕ                              : ℕ ⇒ ℕ ∼ ℕ ⇒ ℕ
```

`f` is what `compileᴱ` produces for the source program
`(λ h : ∀X. X ⇒ X. h) (ΛX. λ x : X. x)`: the application inserts the
reflexive cast at `∀X. X ⇒ X` (also checked, `pass-result`).

Run `f [ℕ ⇒ ℕ] g`:

```text
   (f ⦂∀ (X ⇒ X) [ℕ ⇒ ℕ]) · g
—→ ((Λ X. ƛ x. x) ⦂∀ (X ⇒ X) [ℕ ⇒ ℕ]) ⟨ c ↦ c ⟩ · g       β-∀
                                    (c ↦ c) = (id X ↦ id X) [ℕ ⇒ ℕ]ᶜ
—→ ((ƛ x. x) ↑ (seal α ↦↑ unseal α)) ⟨ c ↦ c ⟩ · g         β-Λ, α := ℕ ⇒ ℕ
—→ (((ƛ x. x) ↑ (seal α ↦↑ unseal α)) · (g ⟨ c ⟩)) ⟨ c ⟩    β-⇒
—→* (g ⟨ c ⟩) ⟨ c ⟩                                         reveal, β, unseal
```

The result is `g ⟨ c ⟩ ⟨ c ⟩`, a value (`c` is an inert function
cast), and not `g`.

Under the planned relation (Section 4), relatedness of `f` to itself at
`∀X. X ⇒ X` means: for all types `A`, `A′` and every relation `R`
between values of `A` and `A′`, if `R(V, V′)` and `f [A] V` returns
`W`, then `f [A′] V′` returns some `W′` with `R(W, W′)`.  Take
`A = A′ = ℕ ⇒ ℕ`, `V = V′ = g`, `R = {(g, g)}`.  Both sides return
`g ⟨ c ⟩ ⟨ c ⟩`, and `(g ⟨ c ⟩ ⟨ c ⟩, g ⟨ c ⟩ ⟨ c ⟩) ∉ R`.  So `f` is
not related to itself, and the exact free theorem "`f [A] V` returns
`V`, blames, or diverges" is false for this `f`.

In the cast lemma, this is the `∀ᶜ` case.  The ∀ clause hands the two
sides `A` and `A′` with an arbitrary `R`; `β-∀` turns the leaves
`id X` of `c` into `refl∼ A` on the left and `refl∼ A′` on the right,
and the case needs "if `R(V, V′)` then `R(V ⟨ refl∼ A ⟩, V′ ⟨ refl∼ A′ ⟩)`",
which is a property of `R`, not something the lemma can prove.

What the example does not show: an observable failure.  `refl∼ A`
casts are identities (at atoms `β-id` removes them; at `⇒` and `∀` they
wrap without effect), so `g ⟨ c ⟩ ⟨ c ⟩` behaves as `g` in every
context.  The problem is the relation's exactness, not contextual
parametricity.  Instantiations at atomic types (`ℕ`, `𝔹`, `★`, a type
variable) are unaffected, since `refl∼` there is `id`, which `β-id`
removes.

Only `β-∀` substitutes a type argument into a cast.  Under `∀ᶜ` the
bound variable has mode `X∼X`, so it occurs in the cast only as
`id X` (no `X !`, `？X`, or `inst`/`gen` targeting it), and the
substituted cast differs from the original exactly by `refl∼` leaves.
`β-Λ`, `β-gen`, `β-inst`, `β-reveal-∀` and `β-conceal-∀` all allocate a
fresh variable instead, and never substitute.

## 2. Decision: type variables up to identity wrappers

Two stops led here.  Section 1: `β-∀` puts reflexive casts around the
values at a type variable.  Section 9: reveals and conceals put
identity conversions around them.  **Jeremy chose (A′)**: the language
(and PR #238) is unchanged, and the relation reads a type variable up
to identity casts *and* identity conversions.

**Identity wrappers.**  A cast is *reflexive* if it is built from
`id`, `↦` and `∀ᶜ` only; a conversion is *seal-free* if it is built
from `id↑`, `id↓`, `↦↑`, `↦↓`, `` `∀↑ ``, `` `∀↓ `` only (no `seal`, no
`unseal`):

```text
Refl (id a)      Refl c → Refl d → Refl (c ↦ d)      Refl c → Refl (∀ᶜ c)

SealFree (id↑ A)   SealFree c → SealFree d → SealFree (c ↦↑ d)
SealFree (id↓ A)   SealFree c → SealFree d → SealFree (c ↦↓ d)
                   SealFree c → SealFree (`∀↑ c)     SealFree c → SealFree (`∀↓ c)
```

Both kinds have equal endpoints (`c : μ ⊢ T ∼ T`, `c : Conv↑ m T T`).
A reflexive cast is `refl∼ T`; a seal-free conversion is what
`〖 α , S ↑ T 〗` and `makeConceal α S T` produce when `α` does not
occur in `T`.  A wrapper is *inert* when the wrapped value is again a
value: `Inert c` for a cast (`↦`, `∀ᶜ`), `RevealValue c` for `↑`
(`↦↑`, `` `∀↑ ``), `ConcealValue c` for `↓` (`↦↓`, `` `∀↓ ``).  At an
atomic type every identity wrapper is `id`, `id↑` or `id↓`, which is
not inert (`β-id`, `id-reveal`, `id-conceal` remove it).

**The closure.**  Given a relation `R` between values at types `T`
(left) and `T′` (right), `R≈` is the least relation such that

```text
R(V, V′)                                              ⟹  R≈(V, V′)
R≈(V, V′), Refl c,     c : μ ⊢ T ∼ T,    Inert c        ⟹  R≈(V ⟨ c ⟩, V′)
R≈(V, V′), SealFree c, c : Conv↑ m T T,  RevealValue c  ⟹  R≈(V ↑ c, V′)
R≈(V, V′), SealFree c, c : Conv↓ m T T,  ConcealValue c ⟹  R≈(V ↓ c, V′)
```

and the three mirror rules at `T′` on the right.  Any number of
wrappers, in any order, on either side independently.  On the two
examples: `(g ⟨ c ⟩ ⟨ c ⟩, g ⟨ c ⟩ ⟨ c ⟩)` and
`(g ↓ (…) ↑ (…), g ↓ (…) ↑ (…))` are in `{(g, g)}≈`.

The wrappers are typed at `T` and `T′`: an untyped closure would put
`W ⟨ ℕ ! ⟩ ⟨ id ★ ↦ id ★ ⟩` into `𝒱⟦★⟧≈`, which is not in `𝒱⟦★⟧`, and
type application needs `𝒱⟦A⟧≈ = 𝒱⟦A⟧` (Section 5).  Typed, the closure
adds nothing at an atomic type.

**Which wrappers reach a semantic position.**  A semantic position is a
place where a value at the variable `X`, interpreted as `sem T T′ R`,
passes between the polymorphic code and its context; on the left the
type there is `T`.  The claim: every wrapper that reduction puts around
such a value is an inert reflexive cast or an inert seal-free
conversion at `T`.  The rules of `Reduction.agda` that put a cast or a
conversion around a value, and what each puts at `T`:

| rule | wrapper created | at a position of type `T` |
|---|---|---|
| `β-∀` | `c [ C ]ᶜ` around the instance | `X` has mode `X∼X` under `∀ᶜ`, so it occurs in `c` only as leaves `id X`; they become `refl∼ T`: reflexive |
| `β-Λ`, `β-gen`, `β-reveal-∀`, `β-conceal-∀` | `〖 α , S ↑ B 〗` around the body | `α` is the new variable and `T` is older, so `α ∉ T`: seal-free |
| `β-inst` | `〖 α , ★ ↑ A 〗`, then `c [★/0]ᶜ` | the conversion: as above, seal-free; the cast: the substitution touches only the new variable's leaves, so at `T` it keeps what `c` had there |
| `β-⇒`, `β-reveal-⇒`, `β-conceal-⇒` | the halves of an existing wrapper | a half of a reflexive cast is reflexive, a half of a seal-free conversion is seal-free |
| `ground`, `expand` | `c` and `(idᵍ G) !` / `？ (idᵍ G)` | only for casts into or out of `★`, which a program writes at a *name* `α`, never at `T` (names are never substituted); at `T = ★` all wrappers are atomic |

Every other rule removes wrappers (`β-id`, `tag-untag`, `id-reveal`,
`id-conceal`, `conceal-reveal`), does not wrap (`β`, `δ-⊕`), or blames.
Casts and conversions written in the program mention a type variable
only by its name, so before reduction no wrapper at `T` exists.  The
only way an instance type `T` enters a cast is `β-∀`'s substitution,
and the only way it enters a conversion is as part of the body type
over which a new variable's conversion is generated.  If the proofs of
Phase 3 meet a wrapper outside these shapes at a semantic position,
that is a stop-rule case, to be reported with its run.

## 3. Theorem statements

**Fundamental property**, for cast-calculus terms typed in a
source-shaped context (every type variable bound by an enclosing `Λ`,
i.e. by `store-lift`; none allocated):

```text
fundamental : (res : Resizing)
  → ⟨ Δ , lifts Δ , Γ ⟩ ⊢ M ⦂ A
  → ∀ k w (ν : Δ's variables as name pairs of w) (γ γ′ related at Γ)
  → ℰ res k w ν A (M [ν_L, γ]) (M [ν_R, γ′])
```

and for closed terms: `⊢ M ⦂ A` gives `ℰ k w∅ ∅ A M M` for every `k`.
`compileᴱ` output is such a term.

`Resizing` is a module parameter, never a postulate:

```agda
record Resizing : Set₂ where
  field
    resize : Prop₁ → Prop
    up     : ∀ {P} → P → resize P
    down   : ∀ {P} → resize P → P
```

(Only `Prop` is resized; `Set₁` is never resized into `Set`.)

**Soundness of the hypothesis.**  `Resizing` is consistent with
Agda's `Prop`.  Example: in the set-theoretic model with excluded
middle in the metatheory, every `P : Prop ℓ` denotes either `∅` or
`{•}`, whatever `ℓ` is.  So `resize P` can denote `P` itself, and `up`
and `down` are identities.  The sources (PDFs in `papers/`):

- `Resizing` is propositional resizing: HoTT Book, §3.5,
  Axiom 3.5.5 (p. 116).  The book states that the axiom is consistent
  and follows from excluded middle (Exercise 3.10).  The book's form is
  an equivalence of the types of propositions; ours is a logical
  equivalence `up`/`down`, which is the same for proof-irrelevant
  propositions.  (`hott2013-…`)
- Agda's `Prop` is the strict-proposition sort of Gilbert, Cockx,
  Sozeau and Tabareau (POPL 2019).  Their §4.2 (p. 3:15, "About
  impredicativity and resizing rules") justifies an impredicative
  strict `Prop` by propositional resizing, which "is justified by any
  classical model of ETT ... because in such a model, every mere
  proposition is either sEmpty or Unit and thus lives in the lowest
  universe".  This is the closest match to our setting.
  (`gilbert2019-…`)
- Voevodsky introduced resizing rules (TYPES 2011, slides 20–24).  He
  validates them in a set-theoretic model (ZFC with ω + 1 universes),
  because a proposition denotes a set with at most one element.
  (`voevodsky2011-…`)
- Impredicative, proof-irrelevant `Prop` has set-theoretic models with
  inaccessible cardinals: Werner, TACS 1997 (CIC with n universes
  against ZFC with n inaccessibles); Miquel and Werner, TYPES 2002
  (Theorem 3, soundness of the proof-irrelevant model of CC, whose
  details are subtle); Barras, JFR 2010 (such models formalized in
  Coq); Carneiro, MSc thesis 2019 (Lean's definitionally
  proof-irrelevant `Prop` as `{0, 1}`, Corollary 6.8: Lean is
  consistent if ZFC with n inaccessibles is, for every n).
  (`werner1997-…`, `miquel2003-…`, `barras2010-…`, `carneiro2019-…`)
- Resizing is not provable, which is why it is a hypothesis: Uemura,
  TYPES 2018, §5, gives a model (cubical assemblies, with an
  impredicative univalent universe) in which it fails.
  (`uemura2019-…`)

No paper gives a model of exactly Agda 2.8.0 with `--safe --prop`.  The
argument above is the standard one, applied to the fragment the
development uses.

**Free theorem for `∀X. X ⇒ X`.**  Let `⊢ f ⦂ ∀X. X ⇒ X`, `V` a closed
value of type `A`, and `(f ⦂∀ (X ⇒ X) [A]) · V` return `W`.  Then `W`
is `V` wrapped in zero or more inert identity wrappers at `A`
(reflexive casts and seal-free conversions, Section 2).

- If `A` is a base type, `★` or a type variable, `W = V` exactly (no
  inert identity wrapper exists there).
- Otherwise `W = V` up to identity wrappers.  Example: `f` of Section 1
  at `A = ℕ ⇒ ℕ`, `V = g` returns `g ⟨ c ⟩ ⟨ c ⟩`.

The proof instantiates the ∀ clause at `T = T′ = A` with
`R = {(V, V)}`; its conclusion is `R≈(W, W′)`, a `Prop`, so the public
statement squashes "`W` is `V` up to identity wrappers" into `Prop`.
At an atomic `A` the conclusion is the `Prop` equality `W ≐ V`.

**As proved** (`Parametricity.agda`; `X ⇒ X` is `＇ zero ⇒ ＇ zero`):

```agda
parametricity : (res : Resizing) {M : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A
  → (k : ℕ) → PR.ℰ res k ∅ʷ (PR.∅ᴵ res) A M M

free-id : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m} {W : Term m}
  {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero)
  → Value V
  → (F ⦂∀ (＇ zero ⇒ ＇ zero) [ A ]) · V —↠[ χs ] W → Value W
  → ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) V) W ∥

free-id-atom : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero)
  → Atom A → Value V
  → (F ⦂∀ (＇ zero ⇒ ＇ zero) [ A ]) · V —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) V
```

The open form is `proof.Param.Fundamental.fundamental :
⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A → Sem Γ M A`, where `Sem` closes the term
with name pairs paired in the world (`Paired`) and related values
(`𝒢`).  `V` need not be typed: `R = {(V, V)}` relates it to itself at
any `A`.  A closed `A` has no type variable, so the atomic case is a
base type or `★`.  `F` need not be a value: the type application is
handled by the bind lemma (`proof/Param/FreeKit.agda`, `instℰ`).

**For compiled source programs** (`Parametricity.agda`, with the typing
lemma `CompileTyping.compileᴱ-⊢`):

```agda
parametricity-compileᴱ : (res : Resizing) {M : GTerm 0} {A : Ty 0}
  → (M⊢ : 0 ∣ [] ⊢ M ⦂ A)
  → (k : ℕ)
  → PR.ℰ res k ∅ʷ (PR.∅ᴵ res) A (compileᴱ M⊢) (compileᴱ M⊢)

free-id-compileᴱ : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F : GTerm 0} {V : Term 0} {A : Ty 0}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero))
  → Value V
  → (compileᴱ F⊢ ⦂∀ (＇ zero ⇒ ＇ zero) [ A ]) · V —↠[ χs ] W
  → Value W
  → ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) V) W ∥
```

## 4. The relation

Two roles of type variables, both visible in Section 1:

- **Names.**  After `β-Λ` the body's `X` is the store variable `α`.  A
  pair `(α, α′)` of a left and a right name, paired in the world,
  carries a relation; values at `α` are sealed, `U ↓ seal α T`, and two
  are related when their payloads are related by the pair's relation,
  read one stage later (unsealing is a step, `conceal-reveal`).  The
  relation receives the representation types `T`, `T′` from the seals.
- **Semantic variables.**  The ∀ clause interprets the bound variable of
  the instantiated type by `(T, T′, R)` directly, because the result of
  the type application has type `B [T]` (the allocation's reveal has
  already unsealed it).  `𝒱⟦X⟧ = R≈` at `T`, `T′`.

An interpretation maps each variable to `name α α′` or `sem T T′ R`.
A semantic relation `R` takes a stage, a world, the two current types
and two terms, and returns a `Prop`; it does not depend on the stores'
sizes when it was created, so transporting an interpretation along a
world extension only renames its types.

**Worlds** are the two store sizes and a list of pairs of names, each
pair with a relation.  A pair names its variables by *level* (position
from the oldest name), which allocation never changes, so an
allocation on either side leaves the pairs alone:

```text
World k m n = { pairs : List ⟪ ℓL , ℓR , Rel k ⟫ ; wf : partial bijection }
allocL : World k m n → World k (suc m) n      (same pairs)
allocR : World k m n → World k m (suc n)      (same pairs)
pairW  : World k m n → (α : Fin m) (α′ : Fin n) → Rel k
       → (both levels unused) → World k m n
w′ ⊒ w  =  m ≼ m′, n ≼ n′, pairs w′ = new ++ pairs w
```

The pairs always form a partial bijection, which is what `？X` needs
(Section 5).  Names are paired after both sides have allocated, not at
the moment of allocation: in `ℰ` the left run is followed first, then
the right one.

Worlds must store relations: `inst` at `★ ⇒ ★` allocates `α := ★` with
relation `𝒱⟦★⟧`, and a name `β` created later can tag a value that the
instantiated function then receives at `α`, so `𝒱⟦★⟧` is read in the
current world, which must know `β`'s relation.  A world type containing
`World → Prop` is not strictly positive (and would be Cantor-inconsistent
even with resizing), so the world is stratified by stage, using only
structural recursion:

```text
Rel 0       = ⊤
Rel (suc k) = Rel k × (World k m n → Ty m → Ty n → Term m → Term n → Prop)
World k     = histories whose pairs carry Rel k
⌊_⌋ : World (suc k) m n → World k m n      -- proj₁ on every pair
```

At stage `suc k` a name pair's relation is the top component, applied
to `⌊ w ⌋`.  Truncation is a projection, so it needs no function
extensionality.

**Value relation** `𝒱 k w ρ A V V′` (a `Prop`).  `𝒱 0` holds always;
`𝒱 (suc k)` is `𝒱 k ⌊w⌋` (so downward closure in the stage is by
definition) together with:

| type | related values at stage `suc k` |
|---|---|
| `ι` | `$ κ`, `$ κ` with `κ : ι` |
| `★` | `W ⟨ G ! ⟩`, `W′ ⟨ G′ ! ⟩`: equal base grounds and equal constants of that base type; or both `★ ⇒ ★`, or both `∀ ★`, payloads in `𝒱 k ⌊w⌋`; or names `α`, `α′` paired in `w`, payloads sealed at `α`, `α′` and related by the pair's relation at `⌊w⌋` |
| `X`, `name α α′` | `U ↓ seal α T`, `U′ ↓ seal α′ T′`, `(α, α′)` paired in `w`, payloads related by the pair's relation at `⌊w⌋`, `T`, `T′` |
| `X`, `sem T T′ R` | `R≈ (suc k) w T T′ V V′` |
| `A ⇒ B` | for every `w′ ⊒ w` and arguments in `𝒱 (suc k) w′ A`, the applications are in `ℰ (suc k) w′ B` |
| `∀ B` | for every `w′ ⊒ w`, types `T`, `T′` and semantic relation `R` (Kripke monotone, downward closed), the type applications at `T`, `T′` are in `ℰ (suc k) w′ (ρ, sem T T′ R) B` |

**Expression relation** `ℰ k w ρ A M M′`, guarded by the left program's
steps: `ℰ 0` holds always, and `ℰ (suc k)` says

- if `M` is a value, `M′` reaches a value `V′` and some `w′ ⊒ w`
  (right allocations and pairs only) has `𝒱 (suc k) w′ A M V′`;
- if `M` is `blame`, `M′` reaches `blame`;
- if `M —→[ χ ] M₁`, then `ℰ k` holds of `M₁` and `M′` in the world
  `⌊w⌋` extended by `χ`'s left allocation.

One direction suffices: the free theorems relate a program to itself.
A stuck left term is related to anything, so `bot-elim` (no rule, no
closed value at `∀X. X`) needs no typing hypothesis.

## 5. Paper check of the cast cases

The cast lemma: the same cast `c` on both sides, its variables read by
the interpretation (names, or semantic variables of mode `X∼X`);
related values at `A` give casts in `ℰ⟦B⟧`.  With an arbitrary leaf
relation at every name and every semantic variable:

- `id`, `↦`, grounds, `ground`/`expand` factoring: as in the
  monomorphic proof.
- `X !` at a name pair `(α, α′)`: the result is related at `★` through
  the world's pair; the relation is not inspected.
- `？X` from `★`: the value's tags `(β, β′)` are paired.  If `β = α`
  then `β′ = α′` and both untag; if `β ≠ α` then `β′ ≠ α′` (partial
  bijection) and both blame.  Not inspected.
- `inst c`: both sides allocate `α := ★`, `α′ := ★`; the world pairs
  them with `𝒱⟦★⟧`.  The value's ∀ clause at the name pair, then the
  reveal lemma (Section 6) from the name pair to `sem ★ ★ 𝒱⟦★⟧`, then
  the cast lemma on `c [★/0]ᶜ` with compositionality.
- `gen c` (graduality's case 7, `gen` behind a tag): given `T`, `T′`,
  `R`, both sides allocate `α := T`, `α′ := T′` and the world pairs
  them with `R≈`.  The cast `c` at the name pair uses only the `X !` and
  `？X` cases, and the reveal lemma moves the result to `sem T T′ R`:
  unseal yields `R≈` (stored), seal needs `R≈` now and stores it.  Not
  inspected.
- `∀ᶜ c` (the case that failed): given `T`, `T′`, `R`, `β-∀` on both
  sides runs the cast `c [T]ᶜ` against `c [T′]ᶜ`.  These are `c` with
  each leaf `id X` replaced by `refl∼ T` on the left and `refl∼ T′` on
  the right (under `∀ᶜ`, `X` has mode `X∼X`, so it has no other
  occurrences, and `inst`/`gen` never factor at it).  The cast lemma
  runs on `c` with `X` read as `sem T T′ R`; at a leaf it needs
  `R≈(V, V′) ⟹ R≈(V ⟨ refl∼ T ⟩, V′ ⟨ refl∼ T′ ⟩)` (or the cast
  steps away by `β-id` when `T` is atomic), which is the closure.  Not
  inspected: **the closure repairs the case.**
- `bot-intro`: both blame.  `bot-elim`: stuck, so vacuous.

**Closure of the relation under identity casts**, needed so that type
application can choose `R = 𝒱⟦A⟧` (then `𝒱⟦A⟧≈ = 𝒱⟦A⟧`): if
`𝒱⟦A⟧(V, V′)`, `Refl c` and `c : μ ⊢ ρ_L A ∼ ρ_L A` is inert, then
`𝒱⟦A⟧(V ⟨ c ⟩, V′)`, and symmetrically on the right.  By induction on
`A`: at `ι`, `★` and names there is no inert reflexive cast; at a
semantic variable it is the closure; at `A ⇒ B`, applying
`V ⟨ c ↦ d ⟩` runs `(V · W ⟨ c ⟩) ⟨ d ⟩`, and the argument and result
wrappers are handled by induction (an extra left step only lowers the
stage, an extra right step is free); at `∀ B`, `β-∀` runs
`(V ⦂∀ … [T]) ⟨ c [T]ᶜ ⟩`, and `c [T]ᶜ` is again reflexive (its `id X`
leaves become `refl∼ T`), so induction on `B` applies.

**Reveal and conceal over identity casts.**  The reveal lemma never
meets a reflexive cast at a name position: a reflexive cast at `＇α` is
`id α`, which is not inert, so a value at a name is always a bare seal.
But at the positions of the *other* variables the reveal does wrap
values, in identity conversions rather than casts: the first version of
this check missed it, see Section 9.

Replay worlds are not needed: names are paired only after both sides
have allocated (`Λ` against `Λ` in the compatibility case,
`inst`/`gen` against the same cast), and every other allocation stays
unpaired.

## 6. Other lemmas

Done (Section 8): Kripke monotonicity and downward closure; anti-
reduction on either side, which also forgets right allocations and
pairs (so pairing is anti-monotone for `ℰ`); the bind lemma; the
compatibility lemmas of the simply typed fragment.

Planned, as worked out while proving the done part:

- **Names as semantic entries.**  Drop the `name` entry: read a name
  pair `(α, α′)` as `sem (＇α) (＇α′) (SealedS ℓ ℓ′)`, where
  `SealedS ℓ ℓ′` is the semantic relation "sealed at the names whose
  levels are `ℓ`, `ℓ′`, payloads related by the world's pair".  Levels
  make it independent of the store sizes, as a semantic relation must
  be.  At a variable type the closure adds nothing (no identity
  wrapper is inert there), so `Close (＇α) (＇α′) (SealedS …)` is
  `SealedS`.  This removes an equivalence lemma between the two kinds
  of entry: a `Λ` body's IH and a value's `∀` clause then use the same
  entry.
- **The pair's relation records the representation types.**  The
  relation stored for a pair created at types `T`, `T′` with relation
  `R` is `λ w T₀ T₀′ U U′ → (T₀, T₀′ are T, T′ weakened) ∧ R≈`.  This
  is needed because `conceal-reveal` fires only when the seal's and the
  unseal's types agree: without the equation, the left could unseal
  while the right is stuck.
- **Reveal/conceal lemma, at any position.**  For interpretations
  `ρ_in`, `ρ_out` that agree except at `i`, with
  `ρ_in i = sem (＇α) (＇α′) (SealedS …)` (pair relation built from
  `T`, `T′`, `R`) and `ρ_out i = sem T T′ R`, and `α` occurring in no
  other entry's types nor in `T`:

  ```text
  𝒱 k w ρ_in  B V V′ → ℰ k w ρ_out B (V ↑ 〖 α , T ↑ σL ρ_in B 〗) (V′ ↑ …)
  𝒱 k w ρ_out B W W′ → ℰ k w ρ_in  B (W ↓ makeConceal α T (σL ρ_in B)) (W′ ↓ …)
  ```

  by mutual induction on `B`.  At `X_i`: `unseal` meets the seal of the
  same type (by the recorded types) and `conceal-reveal` returns the
  payload, in `R≈`.  At another variable `X_j`, interpreted
  `sem S S′ R_j`: the conversion is seal-free because `α ∉ S`; when
  `S` is atomic it is `id↑`, which `id-reveal` removes, and otherwise
  it is an inert identity wrapper, which `Close` absorbs (decision A′).
  At `⇒`: `β-reveal-⇒` and the conceal lemma on the argument.  At `∀`:
  `β-reveal-∀` allocates `β`, `β′` on both sides; pair them with the
  instance's `T₂`, `T₂′`, `R₂`; instantiate the value's `∀` clause at
  `sem (＇β) (＇β′) (SealedS …)`; then the lemma twice on the body (at
  position `i + 1` for the inner conversion, at position `0` for the
  outer reveal of `β`).  The terms are untyped, so no type equations
  are needed for the statement; only `〖 α , T ↑ ＇α 〗 = unseal α T`
  and the seal-freeness at other variables.
- **One-sided reveal**, for the closure lemma at `∀` (an identity
  `` `∀↑ `` wrapper allocates on one side only): the same lemma with the
  right conversion absent and `ρ_in i = sem (＇β) S′ (sealed-left, then R)`.
- **Closure lemma**: `𝒱⟦A⟧` is closed under inert identity wrappers at
  `ρ_L A` (left) and `ρ_R A` (right), by induction on `A` (Section 5);
  the `∀` case of a seal-free `` `∀↑ `` wrapper uses the one-sided
  reveal.
- **Compositionality**: `𝒱⟦B⟧ρ[X ↦ sem (ρ_L A) (ρ_R A) 𝒱⟦A⟧ρ] ⇔
  𝒱⟦B [A]⟧ρ`, by induction on `B` with the closure lemma at `X`; used
  by type application and `inst`.
- **`Λ` and type application**: `Λ` by the reveal lemma (both sides
  allocate in step, then pair); type application by the bind lemma,
  the `∀` clause at `R = 𝒱⟦A⟧ρ`, and compositionality.
- **Cast lemma** as in Section 5, with `ρ` mapping every variable of a
  cast's mode-`X∼X` positions to any entry and every other variable to
  a name.
- Reusable from `proof/LR/`: `Steps`, `Frame`, `FrameProps`,
  `CompatSubst` (closing substitutions), `Determinism`, the
  type-in-term renaming lemmas.  Not reusable: descriptor worlds,
  `Prefix`/replay, `Desc`.

## 7. `--prop` findings

The pilot (`proof/Param/FreeId.agda`, since folded into
`proof/Param/FreeKit.agda` and `proof/Param/FreeTheorems.agda`) defined
nothing of its own about
the relation: it uses `ParamRelation` as is, assumes only the bind
lemma at an application (a module parameter), and derives the free
theorem for `∀X. X ⇒ X`:

```text
free-id : (∀ k → 𝒱 k empty ∅ᴵ (∀X. X ⇒ X) F F) → Value V
  → (F ⦂∀ (X ⇒ X) [ A ]) · V —→^ j [ χs ] W → Value W
  → ∥ IdWrap (wkTm (0≤′ m₁) V) W ∥
```

Agda 2.8.0 handles `--prop` with `--safe` and `Resizing` as a module
parameter.  What the pilot surfaced:

1. **Positivity.**  `𝒱`, `ℰ`, `var` and `payload` are mutually
   recursive *functions*, accepted by the termination checker (stage
   first, then type; `ℰ` at a stage calls `𝒱` at the same stage and
   type).  No data type may be defined inside that block (its
   constructors would mention `𝒱`, which occurs negatively under the
   function clause), so every existential, conjunction and the closure
   `Close` are generic `Prop` types defined outside it.
2. **Resizing at four places only**: the `⇒` and `∀` clauses (they
   quantify over worlds, which live in `Set₁`, and the `∀` clause over
   relations), the value case of `ℰ` (it has an existential world) and
   `Sealed` (it has an existential relation, the name pair's).
   Everything else is in `Prop` directly: Π over a `Set` into `Prop`
   stays in `Prop`.
3. **No large elimination.**  Reduction, typing and term equality stay
   in `Set`; the relation squashes runs and values (`∥ M —↠ V ∥`,
   `∥ Value V ∥`) and uses `Prop` equality `_≐_` for term shapes.
   Results extracted from the relation are `Prop`s, hence the squashed
   conclusion `∥ IdWrap V W ∥` of the free theorem; `substₚ` transports
   along `Set` equalities into `Prop` families.
4. **Interpretations as functions** made `∅ᴵ ↑ᴵ ⊒-refl` differ from
   `∅ᴵ` (no η for functions on an empty domain) and would need
   pointwise-equality lemmas throughout; they are now vectors, like
   `Env∼`, so pointwise-equal interpretations are equal.
5. **`--prop` is infective**: a module that imports `ParamRelation`
   needs `{-# OPTIONS --prop #-}`, so `All.agda` gets it too (the other
   modules do not).
6. Constructor-name clashes in patterns (`all` is `Inert.all`) show up
   as "cannot split on non-datatype `resize …`".

## 8. Agda development

Two representation decisions taken while proving, both forced by
lemmas rather than by taste:

- **Worlds are pairs indexed by level**, not allocation histories.  A
  level is a name's position from the oldest name, which allocation
  never changes.  With histories, a right-only extension followed by a
  left allocation is not an extension of the left allocation alone,
  and the bind lemma needs exactly that.
- **A world's pairs always form a partial bijection** (a field of the
  world, not a hypothesis), because the function clause quantifies
  over every future world.
- **A world's pairs name existing variables** (`bnd`: every level is
  below the store size).  Without it, pairing the two names that `Λ`
  allocates is impossible: the `∀` clause hands the proof an arbitrary
  world `w′` at sizes `m′`, `n′`, and the new names have levels `m′`
  and `n′`, which a pair of `w′` could already use.  With it,
  `fresh-new w′ : Fresh m′ n′ (pairs w′)` gives `pairW`'s side
  condition.

| File | Contents | Status |
|---|---|---|
| `Resizing.agda` | `Resizing` (the theorem's hypothesis) and the `Prop` connectives | done |
| `ParamWorld.agda` | stratified relations `Rel k` (with their Kripke proofs), level-indexed worlds, extension `_⊒_`, truncation | done |
| `ParamRelation.agda` | interpretations, `Refl`, `SealFree`, `IdStep`, `Close`, `𝒱`, `ℰ` | done |
| `proof/Param/Wk.agda` | store growth `≼` (a proposition), weakening, world-extension algebra | done |
| `proof/Param/Mono.agda` | Kripke monotonicity of `𝒱`; downward closure | done |
| `proof/Param/Expr.agda` | values and blame in `ℰ`; prepending left and right steps | done |
| `proof/Param/PlugInv.agda`, `proof/Param/Bind.agda` | step inversion under a frame; the bind lemma | done |
| `proof/Param/Compat.agda` | `Sem`, `𝒢`; compatibility for variables, constants, blame, `λ`, application, primitives | done |
| `proof/Param/FreeKit.agda` | tools for free theorems: relations between closed terms (`LiftR`, `var-lift`), the identity function at `A ⇒ A` (`idRel`), type application at any entry (`instℰ`, by `Cont-tyApp`), adequacy recording the right run (`adequate`), reading results back (`readVar`, `readBase`, `readEmpty`), `bind-app` | done |
| `proof/Param/FreeTheorems.agda` | `∀X. X ⇒ X` (`ident`, behind `free-id`), and the free theorems of Section 10 | done |
| `proof/CompileTyping.agda`, `CompileTyping.agda` | `compileᴱ` preserves typing, for every type store | done |
| `proof/Param/Pairs.agda` | stored relations (`restrictS`), the pair relation recording representation types (`PairRel`, Kripke), uniqueness of a pair's relation and of a name's partner, reading and making sealed pairs | done |
| `proof/Param/BindSide.agda` | one-sided bind lemmas: a frame on the left only (`ℰ-bindL`), on the right only (`ℰ-bindR`); the continuation may change the interpretation | done |
| `proof/Param/RevealSyntax.agda` | generated conversions at a type without the variable are seal-free identities (`replaceTy-∉`, `sf↑`, `sf↓`); freshness under renaming; weakened interpretations; `SetupL` (the shape of a left reveal at position i) and the reveal's target type (`SetupL-subst`) | done |
| `proof/Param/RevealKit.agda` | `KitL`, the interface at the revealed position; `VarRel` (the relation at a variable, all stages); `unsealV`, `sealV`; `SealedL` and its kit `kitSL` (a name of the left side alone) | done |
| `proof/Param/Reveal.agda` | the one-sided left reveal and conceal lemmas `revL`, `concL`, `revLℰ`, `concLℰ`, at any position, for any kit | done |
| `proof/Param/RevealR.agda` | the one-sided right lemmas `revR`, `concR`, `revRℰ`, `concRℰ`; `SetupR`, `KitR`, `SealedR` and its kit `kitSR` | done |
| `proof/Param/RevealPair.agda` | the two-sided reveal and conceal of a name pair at position 0 (`rev2ℰ`, `conc2ℰ`): `revLℰ` with the pair kit `kitP` (to `MidE`: payload on the left, sealed on the right), then `revRℰ` with `kitSR`; `PairRel` puts nothing on the payload at stage 0 (`topS`, in `Pairs`) | done |
| `proof/Param/Ren.agda` | type renaming of the relation: `𝒱-ren`, `ℰ-ren` (both directions, for any renaming π with `Pt π ρ ρ′`: ρ reads X as ρ′ reads π X) | done |
| `proof/Param/CompatTyAbs.agda` | ``compat-Λ : Value V → Sem (⇑ᶜ Γ) V B → Sem Γ (Λ V) (`∀ B)`` | done |
| `proof/Param/Closure.agda` | the closure lemma, left: `wrapLℰ : WrapF (σL ρ A) F → Value V → Value V′ → 𝒱 k w ρ A V V′ → ℰ k w ρ A (plug F V) V′`, for any identity wrapper frame F (a reflexive cast, a seal-free `↑` or `↓`, inert or not); `wrapL𝒱` for inert ones; `Refl-[]` (`Refl c → Refl (c [ C ]ᶜ)`) | done |
| `proof/Param/ClosureR.agda` | the closure lemma, right: `wrapRℰ`, `wrapR𝒱` | done |
| `proof/Param/Comp.agda` | compositionality: `RA ρ A` (𝒱⟦A⟧ρ as a semantic relation, recording types and values), `EA ρ A` its entry, `ℰ-comp : ℰ k w (ρ ,ᴵ EA ρ A) B M M′ → ℰ k w ρ (B [ A ]ᵗ) M M′`; generally `𝒱-subst`/`ℰ-subst` for a sound substitution (`SubstOK`) | done |
| `proof/Param/CompatTyApp.agda` | ``compat-• : Sem Γ L (`∀ C) → Sem Γ (L ⦂∀ C [ A ]) (C [ A ]ᵗ)`` | done |
| `proof/Param/CompatConv.agda` | conversions in source-shaped terms are seal-free (`sealFree↑`, `sealFree↓` over `liftsᵗ Δ`); `compat-↑`, `compat-↓` by the closure lemma on both sides | done |
| `proof/Param/CastVar.agda` | the cast lemma's statement `CastLemma c` (casts read through closings `sL`, `sR`), its hypotheses `Reads` (reflexive casts at `id X`; every variable of mode other than `X∼X` a name pair paired in the world, `Tag`), `Reads` one stage down, flipped and in a future world; `castCont`; base cases `idBoth`, `nameTo𝒱`, `nameFromℰ` | done |
| `proof/Param/CastFun.agda` | the `↦` case | done |
| `proof/Param/CastTag.agda`, `proof/Param/CastInj.agda` | the `!` and `？` cases: names, and the grounds `ι`, `★ ⇒ ★`, `∀ ★` (identity, or `ground`/`expand` on both sides) | done |
| `proof/Param/CastAll.agda` | the `∀ᶜ` case: `β-∀` on both sides; the opened cast `c [ T ]ᶜ` is c read through a closing with `refl∼ T` at 0 (`Open.castEq`); `Reads-cons` (Reads at one more entry); `clauseW` (a value's `∀` clause at any stage) | done |
| `proof/Param/CastGen.agda` | the `gen` case: `β-gen` on both sides, the new names paired with `PairRel T T′ R`, the body cast with variable 0 the name pair (`Tag`), then `rev2ℰ`; the closed cast is a `gen` (`var-src-occ`) | done |
| `proof/Param/CastInst.agda` | the `inst` case: `β-inst` on both sides, the new names paired with `PairRel ★ ★ (RA ρ ★)`, the value's `∀` clause at the pair, `rev2ℰ`, `ℰ-comp`, then the lemma at `c [ ★/0 ]ᶜ` (`Cl.castR`, `Reads-agree`) | done |
| `proof/Param/CastLemma.agda` | the induction on `castSize`; `id`, `bot-intro`, `bot-elim`; `cast-lemma` at every cast | done |
| `proof/Param/CompatCast.agda` | `compat-⟨⟩`: the closing is the renaming to the name pairs (`subst-ren`), whose `Reads` hold because the names are paired (`readsᴺ`) | done |
| `proof/Param/Fundamental.agda` | `fundamental : ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A → Sem Γ M A`, by induction on typing; `closed` | done |
| `Parametricity.agda`, `FreeTheorems.agda`, `ParametricityExamples.agda` | the public statements (`parametricity`, `parametricity-compileᴱ`, `free-id`, `free-id-atom`, `free-id-compileᴱ`; Section 10) and every free theorem on an evaluated run (`f [ℕ] 3` returns `3`; `f [ℕ ⇒ ℕ] g` returns `g ⟨ c ⟩ ⟨ c ⟩`, and so does the compiled source program) | done |
| `notes/ParamCounterexample.agda`, `notes/ParamConvCounterexample.agda` | the two checked counterexamples (Sections 1 and 9) | done |

Representation changes of Section 6 done: name pairs are semantic
entries `sem (＇α) (＇α′) (SealedS ℓ ℓ′)` (`ParamRelation`,
`SealedS-kripke` and `Close-var` in `Mono`); pair relations record
their representation types (`PairRel`).

**The left reveal lemma as proved** (`proof/Param/Reveal.agda`).  The
lemma is one-sided, and generic in a kit `K : KitL` that says how the
relation at the revealed position reads sealed values:

```text
revL  : SetupL ρI ρO i α T → Sp K k w α T (ρI i) (ρO i)
      → 𝒱 k w ρI B V V′ → ℰ k w ρO B (V ↑ 〖 α , T ↑ σL ρI B 〗) V′
concL : SetupL ρI ρO i α T → Sp K k w α T (ρI i) (ρO i)
      → 𝒱 k w ρO B W W′ → ℰ k w ρI B (W ↓ makeConceal α T (σL ρI B)) W′
```

`SetupL` says: ρI reads i as `＇α`, ρO reads it as T, they agree
elsewhere (and on all right types), and α occurs neither in T nor in
another position's left type.  The kit gives, at the top stage only,
"ρI's relation at i holds of V, V′ ⟹ V = U ↓ seal α T and ρO's relation
holds of U, V′ one stage down" and the converse for sealing (which may
use the stage below, never the stage above).  At `∀` the left allocates
β; the value's `∀` clause is used at `(＇β, T₂′, SealedL β T₂ R₂)`, and
the lemma is applied twice: at i + 1 with K, then at 0 with `kitSL`.
So the one-sided reveal of the closure lemma is `revL kitSL`.

**The right lemma** (`proof/Param/RevealR.agda`, done, mirror image):

```text
revR  : SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (ρI i) (ρO i)
      → 𝒱 k w ρI B V V′ → ℰ k w ρO B V (V′ ↑ 〖 α′ , T′ ↑ σR ρI B 〗)
concR : … → 𝒱 k w ρO B W W′ → ℰ k w ρI B W (W′ ↓ makeConceal α′ T′ (σR ρI B))
```

proved with `ℰ-bindR`; right steps are free, so the kit's unseal and
seal are at the *same* stage (`var k w EI V V′ ⟹ V′ = U′ ↓ seal α′ T′
∧ var k w EO V U′`).  At `∀` the right allocates β′ (`ℰ-antiR` along
`allocR`), the value's `∀` clause is used at `(T₂, ＇β′, SealedR …)`.

**`Λ`** (the reveal is done: `rev2ℰ`) = `revL` with a pair kit (ρI reads `nameE α α′`, the middle
reads `sem T (＇α′) Rmid` with `Rmid(U, V′) = V′ = U′ ↓ seal α′ T′ ∧
R≈(U, U′)`), followed by `revR` (middle to `sem T T′ R`).  The pair kit's
seal direction at stage 1 needs `PairRel` to put nothing on the payload
at stage 0 (as `topS` does for `SealedL`); done.

**Next steps, in order** (planned statements):

1. (done, `Ren`) *Type renaming of the relation*, needed for the `Λ` body, whose term
   context is `⇑ᶜ Γ` (types renamed by `suc`) under the interpretation
   `nameE α α′ ∷ ρ`:

   ```text
   𝒱-ren : (π : Δ ⇒ʳ Δ′) (ρ′ : Interp Δ′ m n) → (∀ X → lookup ρ X ≡ lookup ρ′ (π X))
         → 𝒱 k w ρ A V V′ ⇔ 𝒱 k w ρ′ (renameᵗ π A) V V′      (and ℰ)
   ```

   by induction on the stage, then A; at `∀` with `extᵗ π` and
   `E ∷ ρ`, and the annotations' equation `substᵗ (extsᵗ (σL ρ′))
   (renameᵗ (extᵗ π) B) ≡ substᵗ (extsᵗ (σL ρ)) B` (`substᵗ-rename`).
2. (done, `CompatTyAbs`) *`compat-Λ`* `: Value V → Sem (⇑ᶜ Γ) V B → Sem Γ (Λ V) (∀ B)`: in the
   `∀` clause at `w′, T, T′, R`, both sides step by `β-Λ`; pair the new
   names in `pairW (allocR (allocL ⌊ w′ ⌋)) zero zero (restrictS (PairRel
   (⇑ T) (⇑ T′) R) …) (fresh-new ⌊ w′ ⌋)`; the body by `Sem` at
   `ρᴺ (keep …)` (`close-Λ`, `𝒢` via `mono𝒱` and `𝒱-ren`); then
   `rev2ℰ`; then `ℰ-antiR`.
3. (done, `Closure`, `ClosureR`) *Closure lemma* (Section 5), by
   induction on the stage, then A:
   `𝒱 k w ρ A V V′ → ℰ k w ρ A (V ⟨ c ⟩) V′` for a reflexive c at
   `σL ρ A`, the same for seal-free `↑`/`↓`, and the right-hand mirror;
   at a variable `VarRel-wrapL`/`-wrapR`; at `∀ᶜ` it needs `Refl c →
   Refl (c [ C ]ᶜ)`; at `` `∀↑ `` it is `revLℰ kitSL` (left) or
   `revRℰ kitSR` (right) at position 0 after the value's `∀` clause at
   `(＇β, T₂′, SealedL …)`.
4. (done, `Comp`, `CompatTyApp`, `CompatConv`) Compositionality, type
   application, conversions in source-shaped terms.  Type application
   uses the value's `∀` clause in its own world at the types of A with
   `RA ρ A`; `Close` adds nothing to `RA` (`fromClose`, by the closure
   lemma), which is where decision A′ is used.
5. *The cast lemma* (Section 5), next.  Planned statement, for a cast
   `c : μ ⊢ A ∼ B` of the program, closed by the interpretation:

   ```text
   cast-lemma : NamesOK μ ρ     -- every variable whose mode is not X∼X
                                -- is read by ρ as a name pair nameE α α′
     → 𝒱 k w ρ A V V′ → Value V → Value V′
     → ℰ k w ρ B (V ⟨ c closed by σL ρ ⟩) (V′ ⟨ c closed by σR ρ ⟩)
   ```

   by induction on the stage, then c (with `ground`/`expand` factoring
   as in `proof/LR/CastLemma.agda`).  Cases: `id`, `↦` (bind lemma),
   `X !`/`？X` at a name pair (the world's pair; partial bijection for
   `？X`), `inst c` (both allocate `α := ★`; pair with `RA ∅ ★`; the
   value's `∀` clause at the name pair; `rev2ℰ`; the lemma on
   `c [★/0]ᶜ`), `gen c` (both allocate at `T`, `T′`; pair with `R`;
   `rev2ℰ`), `∀ᶜ c` (`β-∀` on both sides; the lemma on `c [ T ]ᶜ` with
   the bound variable read semantically; its `id X` leaves are
   reflexive at T, handled by `wrapLℰ`/`wrapRℰ`), `bot-intro` (both
   blame), `bot-elim` (stuck, vacuous).  Then `compat-⟨⟩`.
   **Status (as proved).**  The statement is over the cast's own
   context Δ, with the casts read through closing environments:

   ```text
   CastLemma c = ∀ k w ρ sL sR → Reads w ρ sL sR
     → Value V → Value V′ → 𝒱 k w ρ A V V′
     → ℰ k w ρ B (V ⟨ subst∼ sL c ⟩) (V′ ⟨ subst∼ sR c ⟩)
   ```

   The induction is on `castSize c`, not on c, so that `inst` uses
   the lemma at `c [ ★/0 ]ᶜ` (no larger, `castSize-close-≤`) under the
   same ρ; then no variable is ever read as `★`, and at a ground
   without variables the cast's other type is the ground on both sides
   or on neither (`NoStar`).  Proved: `id`, `↦`, `!`, `？`,
   `bot-intro`, `bot-elim` (stuck, so vacuous: no typing hypothesis
   was needed).  Open, as the parameters `case∀`, `caseGen`,
   `caseInst` of `proof.Param.CastLemma.Induction`:

   ```text
   case∀    : CastLemma c → CastLemma (∀ᶜ c)
   caseGen  : CastLemma c → CastLemma (gen c)
   caseInst : CastLemma (c [ ★/0 ]ᶜ) → CastLemma (inst c)
   ```

   Each needs the closings of the reduct's cast as a `subst∼` of c
   (resp. `c [ ★/0 ]ᶜ`) at an extended environment: for `∀ᶜ`, the
   environment that reads 0 as `refl∼ T` and `suc X` as `sL`'s casts
   renamed into the future world, and `c₁ [ T ]ᶜ ≅ᶜ subst∼ it c` by
   `rns`, `subst-subst` and `seq-fuse` (`proof.LR.CastSubst`, as in
   graduality's `CastL`); then `castCont c` binds the value's `∀`
   clause with the cast.  `gen` is `compat-Λ` with the body cast
   (variable 0 the new name pair, mode `★∼X`, a `Tag`); `inst` pairs
   the new names with `RA ∅ᴵ ★`, uses the value's `∀` clause at the
   pair, `rev2ℰ`, compositionality (`ℰ-comp`) to `A [ ★ ]ᵗ`, then the
   lemma at `c [ ★/0 ]ᶜ`.

   **Two definition changes forced by the proof.**

   - `payload` at `ι` now records `constTy κ ≐ ‵ ι`.  Example: with
     `V = $ true ⟨ ℕ ! ⟩` the old `𝒱⟦★⟧(V, V)` held, but
     `V ⟨ ？ ℕ ⟩ —→ $ true` on both sides and
     `($ true, $ true) ∉ 𝒱⟦ℕ⟧`, so the `？` case was false.
   - (made, for `compat-⟨⟩`) `Sem` assumes that the
     name pairs `(ηL X, ηR X)` of the term's type variables are paired
     in the world.  Example: `y ⟨ ？ X ⟩` with `y : ★` at
     `γ y = W ⟨ β ! ⟩`, `γ′ y = W′ ⟨ α′ ! ⟩`, `(β, α′)` paired,
     `ηL X = α ≠ β`, `ηR X = α′`, `α` unpaired: the left blames, the
     right returns `W′`.  `Tag` carries this pairing for the cast
     lemma; `compat-Λ` pairs its names, so the hypothesis is
     preserved.

6. The fundamental theorem by induction on typing (all compatibility
   lemmas other than casts are done: variables, constants, blame, `λ`,
   application, primitives, `Λ`, type application, `↑`, `↓`), the
   top-level `Parametricity.agda`, the `∀X. X ⇒ X` examples.

## 9. Second stop: identity conversions (decided: A′)

Checked in `notes/ParamConvCounterexample.agda` (evaluation by
`refl`).

```text
k2 = ΛX. ΛY. ƛ x. ƛ y. x                  : ∀X. ∀Y. X ⇒ Y ⇒ X
g  = ƛ z. z                               : ℕ ⇒ ℕ

k2 [ℕ ⇒ ℕ] [𝔹] g true
  —→* g ↓ (id↑ ℕ ↦↓ id↓ ℕ) ↑ (id↓ ℕ ↦↑ id↑ ℕ)        (3 allocations)
```

`k2` is what `compileᴱ` produces for `ΛX. ΛY. λx:X. λy:Y. x`; the
term has no casts at all.  Where the wrappers come from:

```text
k2 [ℕ ⇒ ℕ]  —→  (ΛY. ƛ x. ƛ y. x) ↑ `∀↑ 〖 α , ℕ⇒ℕ ↑ X ⇒ Y ⇒ X 〗    α := ℕ ⇒ ℕ
       [𝔹]  —→  … ↑ 〖 β , 𝔹 ↑ (ℕ⇒ℕ) ⇒ β ⇒ (ℕ⇒ℕ) 〗                      β := 𝔹
```

The second reveal is generated on the type `(ℕ⇒ℕ) ⇒ β ⇒ (ℕ⇒ℕ)`, in
which `X` has already been replaced by its instance `ℕ ⇒ ℕ`.
`〖 β , 𝔹 ↑ C 〗` recurses through `C` even where `β` does not occur,
so at `X`'s positions it is `id↓ ℕ ↦↑ id↑ ℕ` (result) and
`id↑ ℕ ↦↓ id↓ ℕ` (argument): inert value wrappers that do nothing.

Under (A): instantiate `X` with `R = {(g, g)}` at `ℕ ⇒ ℕ` and `Y` with
`{(true, true)}` at `𝔹`.  Both sides return `g ↓ (…) ↑ (…)`, which is
not `g` wrapped in identity *casts*, so `k2` is not related to itself
and the fundamental theorem is false for the relation as decided.  The
same would happen under (B): the example has no `∀ᶜ` cast.

Every wrapper that can reach a semantic position is identity-shaped: a
reflexive cast `refl∼ T` (from `β-∀`), or a conversion
`〖 α , S ↑ T 〗` / `makeConceal α S T` with `α` not occurring in `T`
(from `β-Λ`, `β-gen`, `β-inst`, `β-reveal-∀`, `β-conceal-∀`), which has
no `seal`/`unseal` leaf.

Options:

- **(A′) relation only: identity casts and seal-free conversions.**
  Extend `Refl` to conversions built from `id↑`, `id↓`, `↦↑`, `↦↓`,
  `` `∀↑ ``, `` `∀↓ `` (no `seal`, `unseal`), and close `R` under inert
  wrappers of either kind at `T`, `T′`.  On the example:
  `(g ↓ (…) ↑ (…), g ↓ (…) ↑ (…)) ∈ {(g, g)}≈`.  Free theorems hold up to
  identity casts and identity conversions, exactly at base types, `★`
  and type variables.  New obligation: `𝒱⟦A⟧` is closed under inert
  seal-free conversions at `A`.  At `∀ B` that case runs `β-reveal-∀`
  on one side only (it allocates a name `β` the other side does not
  have), so the reveal lemma is needed in a one-sided form, from
  `sem (＇β) T′ (sealed at β, then R)` to `sem S T′ R`; the two-sided
  form for `Λ` is two one-sided steps.
- **(C) language: conversions are identities where the variable does
  not occur.**  Let `〖 α , S ↑ C 〗 = id↑ C` and
  `makeConceal α S C = id↓ C` when `α ∉ C` (`occurs?` exists in
  `Types`).  Then `k2 [ℕ ⇒ ℕ] [𝔹] g true` returns `g` exactly, and (A)
  as decided suffices.  It changes `Conversion` and every proof that
  computes with the generated conversions (type safety, `Eval`, the
  graduality proof).

Jeremy chose (A′) (Section 2).

## 10. Classic free theorems

`FreeTheorems.agda` (proofs in `proof/Param/FreeTheorems.agda`).  Each
theorem instantiates the fundamental theorem's `∀` clause with a
relation chosen as on paper, applies the arguments by the bind lemma,
and follows the left run (adequacy).  "Returns" means: if the run
reaches a value.  Results are exact at base types and `★`, up to
identity wrappers elsewhere.  The examples are in
`ParametricityExamples.agda`, each evaluated by `Eval.eval`.

| `f : ∀X. …` | relation | if `f […] …` returns `W` | example |
|---|---|---|---|
| `X ⇒ X ⇒ X` | `{(a, a), (b, b)}` | `W` is `a` or `b` (`free-choice`) | `sel [ℕ] 1 2` returns `1` |
| `X ⇒ X ⇒ X` | any `P` between closed terms | `f [A′] a′ b′` returns `W′`, `W`, `W′` related by `P` (`free-choice-rel`) | with `P = {(1, true), (2, false)}`: `sel [𝔹] true false` returns `true` |
| `∀Y. X ⇒ Y ⇒ X` | `{(a, a)}`, and everything at `Y` | `W` is `a` (`free-k`) | `k2 [ℕ ⇒ ℕ] [𝔹] g true` returns `g ↓ (id↑ ℕ ↦↓ id↓ ℕ) ↑ (id↓ ℕ ↦↑ id↑ ℕ)` |
| `X ⇒ ι` | `{(a, a′)}` between `A`, `A′` | `W` is a constant `κ`, and `f [A′] a′` returns `κ` (`free-const`) | `konst [ℕ] 3` returns `true`; so `konst [ℕ ⇒ ℕ] g` returns `true` |
| `X` | `∅` | impossible (`free-empty`) | `(ΛX. 0 ⟨ ℕ ! ⟩) ⟨ bot-intro ⟩ [ℕ]` blames |
| `(X ⇒ X) ⇒ X ⇒ X` | `{(z, z)}`; `λx. x` preserves it | `W` is `z` (`free-iter-id`) | `twice [ℕ] (λx. x) 3` returns `3` |

The relational forms (`…-rel`) relate a program at `A` with any
relation to the same program at `A′`, and give the right run's value;
`free-choice-rel` with a graph is the naturality form.

Two lemmas carry all six: `instℰ` (type application at an arbitrary
entry, for any term related at `∀ C`: the bind lemma at `tyApp`, the
value's `∀` clause, and type renaming to keep the outer
interpretation) and `adequate` (the left run to a value gives a right
run to a value related at stage 1).  Because of `instℰ`, no theorem
needs `f` to be a value, so each applies to compiled source programs
(`compileᴱ` output is typed by `CompileTyping.compileᴱ-⊢`).

**What does not hold, or is not stated.**

- *Exactness at non-atomic types.*  `k2 [ℕ ⇒ ℕ] [𝔹] g true` returns
  `g ↓ (id↑ ℕ ↦↓ id↓ ℕ) ↑ (id↓ ℕ ↦↑ id↑ ℕ)`, not `g` (Section 9).
- *"f returns".*  Blame and divergence are allowed, so none of the
  theorems says that a run returns.  Example:
  `Λ (ƛ (ƛ blame)) : ∀X. X ⇒ X ⇒ X` blames at every instance, and is
  well typed (`⊢blame`).  The ∀X. X theorem is the honest form of
  "∀X. X is empty": its instances blame or diverge, as
  `(ΛX. 0 ⟨ ℕ ! ⟩) ⟨ bot-intro ⟩ [ℕ]` does.
- *Iteration with an arbitrary step function.*  The Church-numeral
  theorem "`f [A] s z` returns `sⁿ z`" needs `s` related to itself at
  `X ⇒ X` under the chosen relation.  That hypothesis is about the
  internal relation: `s` must accept arguments in the closure (wrapped
  in identity wrappers) and in every larger store.  Stating it in terms
  of runs needs a converse of adequacy (run behaviour implies `ℰ`),
  which the development does not have; only the identity step
  (`idRel`) is proved related, hence `free-iter-id`.

