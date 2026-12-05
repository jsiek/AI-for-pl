# Relational parametricity for GTSFImp: design note

Issue #246.  Builds on the graduality relation of PR #238
(`notes/logrel-dgg.md`, `proof/LR/`), which it does not modify.

**Status.**  Phase 1 (this note) found a stop-rule case before any Agda
for the relation was written: with arbitrary relations at type
variables, a well-typed term is not related to itself, because `β-∀`
substitutes the type argument into a cast.  Section 1 gives the checked
counterexample, Section 2 two repairs, one of which changes the
language and needs Jeremy's decision.  Sections 3 to 6 record the rest
of the design, which the paper check found sound apart from that case.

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

## 2. Repairs (decision needed)

**(A) Relation only: interpret a type variable up to identity casts.**
The ∀ clause still quantifies over arbitrary `R`, but `𝒱⟦X⟧` is the
closure `R≈` of `R` under identity casts on either side:
`R≈(V ⟨ refl∼ A ⟩…, V′ ⟨ refl∼ A′ ⟩…)` whenever `R(V, V′)`, any number
of wrappers per side.  On the example: `(g ⟨ c ⟩ ⟨ c ⟩, g ⟨ c ⟩ ⟨ c ⟩) ∈
{(g, g)}≈`.  The free theorem becomes "`f [A] V` returns `V` up to
identity casts, blames, or diverges"; at atomic `A` it is the exact
statement.  No language change.  Extra proof obligations: the cast
lemma's `∀ᶜ` case peels/adds `refl∼` wrappers (an identity-cast lemma,
compare `proof/LR/IdentityCast.agda`), and `𝒱⟦A⟧` must be closed
under `refl∼ A` wrappers so that the type-application case can choose
`R = 𝒱⟦A⟧`.

**(B) Language: make `β-∀` allocate, like `β-reveal-∀`.**

```text
(V ⟨ ∀ᶜ c ⟩) ⦂∀ B [ C ] —→[ bind C ]
  ((⇑V ⦂∀ A [ ＇0 ]) ⟨ c [ ＇0 ]ᶜ ⟩) ↑ 〖 0 , ⇑C ↑ B 〗
```

On the example: `f [ℕ ⇒ ℕ] g` allocates `α := ℕ ⇒ ℕ`, the cast
becomes `id α ↦ id α`, whose atomic leaves `β-id` removes, and the
reveal seals `g` at `α` and unseals it again, so the run returns exactly
`g`.  With (B) no cast ever mentions an instantiation type, the leaf
relation is only ever read through seals, and the exact free theorem
holds.  Cost: a design change; `Reduction`, `Eval`, type safety,
determinism and the graduality proof (`proof/LR/`, `β-∀` cases) would
need updating.

Recommendation: (B) if the language may change, since it gives the
paper-style theorem with no "up to"; otherwise (A).

## 3. Theorem statements (as designed)

Fundamental property, for cast-calculus terms typed in a source-shaped
context (every type variable bound by `store-lift`, i.e. by an
enclosing `Λ`, not allocated):

```text
fundamental : (res : Resizing)
  → ⟨ Δ , lifts Δ , Γ ⟩ ⊢ M ⦂ A
  → ∀ k w (ν : names Δ in w) (γ γ′ : related substitutions at Γ)
  → ℰ res k w ν A (M [ν_L, γ]) (M [ν_R, γ′])
```

Closed corollary: `⊢ M ⦂ A` gives `ℰ k w∅ A M M` for every `k`.
Source corollary: the same for `compileᴱ M⊢`.  Free theorem (example
file): for `⊢ f ⦂ ∀X. X ⇒ X`, every value `V : A`, if
`f ⦂∀ … [A] · V` returns `W`, then `W` is `V` (under (B); under (A),
`V` up to identity casts).

`Resizing` is a module parameter, not a postulate:

```agda
Resizing : Setω
Resizing = Σ (Prop₁ → Prop) λ resize →
  (∀ {P} → P → resize P) × (∀ {P} → resize P → P)
```

(Only `Prop` is resized; `Set₁` is never resized into `Set`.)

## 4. The relation

Two type-variable roles, both visible in the example:

- *Names*: after `β-Λ`, the body's `X` is the store variable `α`.  A
  name pair `(α, α′)` in the world carries a relation `R`; values at
  `α` are sealed, `U ↓ seal α A`, and two of them are related when
  their payloads are related by `R` one stage down (unsealing is a
  step, `conceal-reveal`).
- *Semantic variables*: the ∀ clause interprets the bound variable of
  the result type `B` by `(A, A′, R)` directly, since the instantiated
  term has type `B [A]` (the allocation's reveal has unsealed it).

So an interpretation `ρ` maps each variable to a triple
`(T_L, T_R, R)`; a name pair is the triple `(＇α, ＇α′, Sealed α α′)`.

Clauses (`k` the stage, `w` the world):

| type | related values |
|---|---|
| `ι` | `$ κ`, `$ κ` |
| `X` | `ρ(X).R k w` |
| `★` | `W ⟨ G ! ⟩`, `W′ ⟨ G′ ! ⟩` with equal base grounds and equal constants; or `★ ⇒ ★`, `∀ ★` grounds with payloads related one stage down; or name grounds `α`, `α′` that are paired in `w`, payloads related by `Sealed α α′` |
| `A ⇒ B` | for every future `w′ ⊒ w`, `j ≤ k`, related arguments at `A` give applications in `ℰ⟦B⟧ j w′` |
| `∀ B` | for every future `w′`, `j ≤ k`, types `A`, `A′` and relation `R` (Kripke, downward closed): `V ⦂∀ … [A]` and `V′ ⦂∀ … [A′]` are in `ℰ⟦B⟧ j w′ ρ[X ↦ (A, A′, R)]` |

`ℰ k w ρ A (M, M′)`: for every `j < k`, if `M` reaches the value `N` in
`j` steps, then `M′` reaches a value `N′` and some `w′ ⊒ w` (whose
embeddings follow both runs' store changes) has `𝒱 (k − j) w′ ρ A (N, N′)`;
if `M` reaches `blame` in `j` steps, then `M′` reaches `blame`.
One direction suffices: the free theorems relate a program to itself.

**Worlds.**  A world has the two store sizes and contents and a list
of entries `(α, α′, R)` that is a partial bijection on names.  Names
need not be paired: `(Λ V) [A]` allocates on the left while
`(V′ ⟨ ∀ᶜ c ⟩) [A′]` does not allocate on the right.

Worlds must store relations, not only names.  Example: `inst` at
`★ ⇒ ★` allocates `α := ★` with relation `𝒱⟦★⟧`; a name `β` created
later can tag a value that the instantiated function receives at `α`,
so `𝒱⟦★⟧` must be read in the current world, which must know `β`'s
relation.  A world type containing `World → Prop` is not strictly
positive (and would be Cantor-inconsistent even with resizing), so the
world is stratified by stage, with structural recursion only:

```text
Rel 0       = ⊤
Rel (suc k) = Rel k × (World k → Term → Term → Prop)
World k     = names, stores, entries carrying Rel k
⌊_⌋ : World (suc k) → World k     -- proj₁ on each entry: definitional
```

At stage `suc k`, `Sealed α α′` reads the top component of `α`'s
entry at `⌊ w ⌋`.  Truncation is a projection, so no function
extensionality is needed to compare truncated worlds.

## 5. Paper check of the cast cases

The cast lemma (same cast `c` on both sides, renamed by the name
environment `ν`; related values at `A` give casts in `ℰ⟦B⟧`), case by
case, with an arbitrary leaf relation at every name:

- `id`, `↦`, grounds, `ground`/`expand` factoring: as in the
  monomorphic proof.
- `X !` at a name pair `(α, α′)`: the result is related at `★` through
  the world entry; `R` is not inspected.
- `？X` from `★`: the value's tags `(β, β′)` are paired.  If `β = α`
  then `β′ = α′` and both untag; if `β ≠ α` then `β′ ≠ α′` (partial
  bijection) and both blame.  `R` is not inspected.
- `inst c`: both sides allocate `α := ★`, `α′ := ★`; the world gets
  `(α, α′, 𝒱⟦★⟧)`.  The value's ∀ clause at the name pair, then the
  reveal lemma (Section 6) from the name pair to `(★, ★, 𝒱⟦★⟧)`, then
  the cast lemma on `c [★/0]ᶜ` with compositionality
  `𝒱⟦A⟧ρ[X ↦ (★, ★, 𝒱⟦★⟧)] = 𝒱⟦A [★]⟧ρ`.  Termination needs a
  measure (`c [★/0]ᶜ` is not a subterm).
- `gen c` (the analogue of graduality's case 7, `gen` behind a right
  tag): given `A`, `A′`, `R` from the ∀ clause, both sides allocate
  `α := A`, `α′ := A′`; the world gets `(α, α′, R)`.  The cast `c` at
  the name pair uses only the `X !` and `？X` cases above, and the
  reveal lemma moves the result from the name pair to `(A, A′, R)`:
  unseal gives `R` one stage down (from `Sealed`), seal needs `R` now
  to give `Sealed` (downward closure).  `R` is not inspected.  A value
  tagged `α′` behind a right tag meets a projection only at `α′`'s
  partner, which the bijection settles.
- `∀ᶜ c`: **fails** for arbitrary `R` (Section 1).
- `bot-intro`: both blame.  `bot-elim`: no closed value has type
  `∀X. X`; the relation needs a typing hypothesis to exclude it, as
  the graduality relation's `𝒱ᵀ` does.

Replay worlds are not needed: no clause relates a left allocation to a
right allocation that has not happened yet, because names are paired
only when both sides allocate (Λ against Λ in the compatibility case,
`inst`/`gen` against the same cast), and every other allocation stays
unpaired.

## 6. Other lemmas

- Reveal/conceal lemma: `〖 α , A ↑ B 〗` maps `ℰ⟦B⟧ρ[X ↦ (α, α′)]` to
  `ℰ⟦B⟧ρ[X ↦ (A, A′, R)]`, and `makeConceal` the reverse, by induction
  on `B`; the `∀` case runs `β-reveal-∀`/`β-conceal-∀`, which allocate
  on both sides in step.
- Compositionality: `𝒱⟦B⟧ρ[X ↦ (ρ_L A, ρ_R A, 𝒱⟦A⟧ρ)] ⇔ 𝒱⟦B [A]⟧ρ`,
  used for type application (`R := 𝒱⟦A⟧ρ`) and for `inst`.
- Monotonicity in worlds and stages; the bind lemma for frames, with
  frames renamed along the right run's store changes.
- Reusable from `proof/LR/`: `Steps` (counted runs), `Determinism`,
  frames (`Frame`, `FrameProps`), type-in-term substitution and
  renaming (`proof/TypeInTermSubst`, `proof/TermRename`), store
  renamings (`StoreRen` in `World`).  Not reusable: the descriptor
  worlds, `Prefix`/replay machinery and `Desc`.

## 7. `--prop` plan (Phase 2, not started)

Expected friction, to be confirmed by the pilot: reduction and typing
live in `Set`, so the relation squashes them (`∥_∥` into `Prop`);
existentials over runs and worlds are `Prop`-valued records; equality
of terms stays in `Set` (`_≡_`) and is squashed where a clause needs
it; no large elimination from `Prop` means every case split happens on
the `Set`-level data (the terms and runs) before entering the relation.
