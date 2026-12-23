# Paper check: values under reflexive proxies are related (IdWrap ⊆ 𝒱)

> **Historical.**  This note describes the separate parametricity relation
> of Step 3 (`ParamWorld`, `ParamRelation`, `Resizing`, `proof/Param/`),
> which is retired.  Its files are at commit `c4b71b1a`.  Parametricity now
> comes from the guarantee's relation: [one-relation.md](one-relation.md).

A paper check, in the style of [param-paper-check.md](param-paper-check.md),
of the lemma that a free theorem which applies one argument to another
needs: a value under reflexive proxies is related by `𝒱`
(`ParamRelation.agda`) to the value without them.

**Status: mechanized** (draft PR #274); nothing in this note was found
false.  Where each part is:

| paper | Agda |
|---|---|
| the lemma, Sections 3, 5-7 | `wrapL𝒱`, `wrapLℰ`, `wrapR𝒱`, `wrapRℰ` in `proof/Param/ReflProxy.agda` |
| argument half, Section 6 | `argL`, `argR`, `argLR` (same file) |
| `ℰ-castL`, `ℰ-castR`, Section 10 | `ℰ-bindL`, `ℰ-bindR` in `proof/Param/BindSide.agda` (any frame) |
| typed `IdWrap`, Section 4 | `IdWrap T V W` in `proof/Param/FreeKit.agda`; corollary `idWrapL𝒱`, `idWrapR𝒱` |
| stage-indexed chosen relation | `Chosen A A′ P P-wk P-down` (P a `Post`) |
| relating the sealed f, Section 9 | `sfun𝒱`, `sealedApp`, with `ℰ-bindG` (`BindSide`) |
| composition, Section 9 | `free-comp`, `free-comp-base` in `FreeTheorems.agda` |

The counterexample of Section 4 is kept as `bad-wrap` in
`IdWrapRuns.agda`, now at the typed `IdWrap`: it is an `IdWrap` at
`ℕ ⇒ ℕ` (the type of `p`), so the corollary at `ℕ` does not apply.
One step differs from Section 9's sketch: the result half of the sealed
function is not a one-sided bind.  Its frame is Y's seal on both sides,
and the seal needs to know what `f a` returns, which `𝒱⟦B⟧` between
the two sides does not say; `ℰ-bindG` carries that fact about the left
program alongside the relation.

The runs marked "checked" are evaluated by `refl` in
[IdWrapRuns.agda](IdWrapRuns.agda) (`agda --safe notes/IdWrapRuns.agda`
from `GTSFNu/`, 7 s).  In this note

    F  = ΛX. ΛY. λf. λa. f a        : ∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y
    g  = λy. y                      : ℕ ⇒ ℕ
    I  = ΛX. λx. x                  : ∀X. X ⇒ X
    p  = id_ℕ → id_ℕ                : ℕ ⇒ ℕ  ⇝  ℕ ⇒ ℕ
    q  = ∀X. (id_X → id_X)          : ∀X. X ⇒ X  ⇝  ∀X. X ⇒ X

and `F [A] [B]` is the compiled pair of binders (`tyApp`, as in
`notes/ParamNuRuns.agda`, run 2).  `Refl⇝`, `IdWrap` and `refl-gen`
are `proof/Param/FreeKit.agda`'s: a reflexive proxy is
built from `id` at atoms, `↦` and `∀ᶜ`.


## Summary

1. **The lemma holds, with a typing premise.**  If `(V, V′) ∈ 𝒱⟦A⟧`
   and `q` is a reflexive proxy whose type is `A` read on the left
   (`σL ρ A ⇝ σL ρ A`), then `(V ⟨q⟩, V′) ∈ ℰ⟦A⟧`, and
   `(V ⟨q⟩, V′) ∈ 𝒱⟦A⟧` when `q` is a `↦` or a `∀ᶜ`; the mirror image
   holds on the right.  For every `A` (open; its variables read through
   `ρ`), every world, every interpretation and every stage
   (Section 3).
2. **Without the typing premise it is false.**  `$3 ⟨p⟩` is a value,
   and `IdWrap ($3) ($3 ⟨p⟩)` holds, but `$3 ⟨p⟩` is not related to
   `$3` at `ℕ` at any stage above 0 (checked: `bad-wrap`,
   `bad-unrelated`; Section 4).  `IdWrap` puts no condition on the
   proxy's type, so the corollary must use a typed variant.
3. **Key cases.**  At an atom the only reflexive proxy is `id`, which
   `β-id` removes: a proxy never sits at a variable or on a seal as a
   value, so the `Sealed` clause is never read under a proxy.  At `⇒`,
   `β-⇒` splits the proxy; the argument half is handled by induction
   (the argument is a value under a proxy) and the result half by a
   one-sided bind at a cast frame.  At `∀`, `β-∀•` opens the proxy at
   the clause's new name pair, and the body is handled like the result
   half.  Extra steps on the left only lower the stage that is owed;
   extra steps on the right are free (Sections 5-7).
4. **Composition** (checked, Section 1): `F [ℕ⇒ℕ] [ℕ⇒ℕ] (λh. h) g`
   returns `g ⟨p⟩ ⟨p⟩`, and `F [ℕ⇒ℕ] [ℕ⇒ℕ] (λh. λx. h x) g` returns
   `λx. (g ⟨p⟩ ⟨p⟩) x`, where `f g` returns `λx. g x`.  So "the result
   is `f a` under reflexive proxies" is false: the proxies are inside.
   What follows from the lemma is relational: if
   `F [A] [B] f a` returns `W`, then `f a` returns some `W′` with
   `(W, W′) ∈ 𝒱⟦B⟧` at every stage, so `W = W′` at a base type `B`
   (Section 9).
5. **The kit would need** (Section 10): the four lemma parts; a
   one-sided bind at a cast frame on each side (`ℰ-castL`, `ℰ-castR`;
   GTSFImp's `BindSide` is the template); a typed `IdWrap`; a chosen
   relation indexed by stage, for `Y`; and a lemma that relates a
   sealed function to `f` (the analogue of `idWrap𝒱`).


## 1. The runs

**Composition at `A = B = ℕ ⇒ ℕ`, `f = λh. h`** (checked:
`comp1-result`, `comp1-rules`).  The first binder's reveal (`α := A`)
and the second's (`β := B`, generated on `(A ⇒ β) ⇒ A ⇒ β`, which has
no `α`) are

    r₁ = ∀Y. (α♭ → id_Y) → α♯ → id_Y
    r₂ = (p → β♯) → p → β♭

and the run, with `F₁ = ΛY. λf. λa. f a` and
`f′ = f ⟨p → β♯⟩ ⟨α♭ → id_β⟩`, is

    ((νβ:=B. (να:=A. F α ⟨r₁⟩) β ⟨r₂⟩) · f) · g
    —→[α:=A]  ((νβ:=B. (F α) ⟨r₁⟩ β ⟨r₂⟩) · f) · g            ν-step
    —→        ((νβ:=B. F₁ ⟨r₁⟩ β ⟨r₂⟩) · f) · g                β-Λ•
    —→[β:=B]  (F₁ ⟨r₁⟩ β) ⟨r₂⟩ · f · g                        ν-step
    —→  (F₁ β) ⟨(α♭ → id_β) → α♯ → id_β⟩ ⟨r₂⟩ · f · g          β-∀•
    —→  (λf. λa. f a) ⟨(α♭ → id_β) → α♯ → id_β⟩ ⟨r₂⟩ · f · g    β-Λ•
    —→  (… · f ⟨p → β♯⟩) ⟨p → β♭⟩ · g                         β-⇒
    —→  ((λf. λa. f a) · f′) ⟨α♯ → id_β⟩ ⟨p → β♭⟩ · g          β-⇒
    —→  (λa. f′ a) ⟨α♯ → id_β⟩ ⟨p → β♭⟩ · g                    β
    —→  ((λa. f′ a) ⟨α♯ → id_β⟩ · g ⟨p⟩) ⟨β♭⟩                  β-⇒
    —→  ((λa. f′ a) · g ⟨p⟩ ⟨α♯⟩) ⟨id_β⟩ ⟨β♭⟩                   β-⇒
    —→  (f′ · g ⟨p⟩ ⟨α♯⟩) ⟨id_β⟩ ⟨β♭⟩                          β
    —→  (f ⟨p → β♯⟩ · g ⟨p⟩ ⟨α♯⟩ ⟨α♭⟩) ⟨id_β⟩ ⟨id_β⟩ ⟨β♭⟩       β-⇒
    —→  (f ⟨p → β♯⟩ · g ⟨p⟩) ⟨id_β⟩ ⟨id_β⟩ ⟨β♭⟩                seal-unseal
    —→  (f · g ⟨p⟩ ⟨p⟩) ⟨β♯⟩ ⟨id_β⟩ ⟨id_β⟩ ⟨β♭⟩                β-⇒
    —→  g ⟨p⟩ ⟨p⟩ ⟨β♯⟩ ⟨id_β⟩ ⟨id_β⟩ ⟨β♭⟩                      β
    —↠  g ⟨p⟩ ⟨p⟩                                 β-id β-id seal-unseal

`f` is called on `g ⟨p⟩ ⟨p⟩`.  The first `p` comes from `r₂`'s
codomain half (the argument `a`), the second from `r₂`'s domain half
(the argument of `f`).  Both are `r₂`'s walk of `A = ℕ ⇒ ℕ`, where `β`
does not occur, as in run 2 of the parametricity paper check.

**The proxies end up inside the result** (checked: `comp2-result`,
`direct2-result`, `comp2-five`, `direct2-five`).  With
`f = λh. λx. h x`:

    F [ℕ⇒ℕ] [ℕ⇒ℕ] f g   returns   λx. (g ⟨p⟩ ⟨p⟩) x
    f g                  returns   λx. g x

Applied to 5, both return 5.  The first is not the second under
proxies: it is a `λ`, not a cast.

**A `∀`-typed `A`** (checked: `comp3-result`, `use3-result`,
`use3-rules`, `direct3-result`).  At `A = B = ∀X. X ⇒ X`, `f = λh. h`
and `a = I`, the run returns `I ⟨q⟩ ⟨q⟩`.  Instantiated at `ℕ` and
applied to 5 it returns 5, by

    ν-step β-∀• β-∀• β-Λ• β-⇒ β-⇒ β-id β-⇒ β-id β β-id β-id seal-unseal

Each `q` is opened by `β-∀•` at the new name `α`, leaving `id_α → id_α`;
`β-⇒` splits it, and its halves `id_α` step away by `β-id`.  This is
the lemma's `∀` case on a concrete value.


## 2. The relation, as the lemma reads it

`𝒱 k w ρ A V V′` (`ParamRelation.agda` 140-187) at stage `suc k`:

* `‵ ι` (144-146): both are the same constant.
* `★` (147-150): both are injections (`Inj`: `W ⟨⌈idᵍ G⌉ !⟩`), with
  payloads related by `payload` at their grounds.
* `＇ X` (151-152): `Sealed` (119-124): both are sealed values
  `U ⟨α♯T⟩`, `U′ ⟨α′♯T′⟩` at the pair `ρ X`, payloads in the pair's
  relation.
* `A ⇒ B` (153-159): for every extension and related arguments, the
  applications are related by `ℰ`, at the same stage `suc k`.
* `` `∀ B `` (160-165): for every extension and every relation `r` of a
  new name pair, `V •` and `V′ •` are related by `ℰ (suc k)` at `B` in
  `newPair w′ r`.

Every clause also includes the clause at stage `k` in `⌊ w ⌋`.  `ℰ`
(189-205) is guarded by the left program: a left value needs a right
run to a related value; left blame needs right blame; a left step owes
`ℰ k` at `stepW χ ⌊ w ⌋`.  Right steps cost nothing.

The `⇒` and `∀` clauses read a value only by applying it.  The atom
clauses read its syntax (`$ κ`, `Inj`, `SealAt`).  So a proxy can only
hurt at an atom, which is where the typing premise matters.


## 3. The statement

For `q : μ ⊢ σL ρ A ⇝ σL ρ A` with `Refl⇝ q`, and
`q′ : μ′ ⊢ σR ρ A ⇝ σR ρ A` with `Refl⇝ q′`, for every
`k`, `w : World k m n`, `ρ : Interp Δ m n`, `A : Ty Δ`:

    wrapLℰ : Value V → Value V′ → 𝒱 k w ρ A V V′
      → ℰ k w ρ A (V ⟨ q ⟩) V′
    wrapL𝒱 : Inert q → Value V → Value V′ → 𝒱 k w ρ A V V′
      → 𝒱 k w ρ A (V ⟨ q ⟩) V′
    wrapRℰ : Value V → Value V′ → 𝒱 k w ρ A V V′
      → ℰ k w ρ A V (V′ ⟨ q′ ⟩)
    wrapR𝒱 : Inert q′ → Value V → Value V′ → 𝒱 k w ρ A V V′
      → 𝒱 k w ρ A V (V′ ⟨ q′ ⟩)

(These are the names of GTSFImp's closure lemma,
`GTSFImp/proof/Param/Closure.agda`, whose statement this is, minus the
conversions and the variable closure `Close`.)

* **Types.**  Any `A : Ty Δ`, open: its variables are read through `ρ`
  as names, so the proxy's type mentions the names `σL ρ X`.  The atoms
  are `‵ ι`, `★` and `＇ X` (`Types.agda` 218-221).
* **Directions.**  Both, separately; a proxy on each side follows by
  composing (`wrapLℰ` after `wrapR𝒱`, or the cast lemma when the two
  proxies are the same coercion).
* **`Inert q`** holds exactly when `q` is a `↦` or a `∀ᶜ`: a reflexive
  proxy is not an injection, a `ν` or a seal.  Then `V ⟨q⟩` is a value.
* **The typing premise** pins the proxy's shape to `A`: a reflexive
  proxy of type `T ⇝ T` is `id` if `T` is an atom, a `↦` if `T` is a
  function type, and a `∀ᶜ` if `T` is a `∀`.  (A reflexive `q : T ⇝ T′`
  has `T ≡ T′`, by induction on `Refl⇝`.)

**Corollary (IdWrap ⊆ 𝒱).**  Let `IdWrapAt T V W` be `IdWrap` with
every proxy of type `T ⇝ T`.  If `IdWrapAt (σL ρ A) V W`, `Value W`,
and `(V, V′) ∈ 𝒱 k w ρ A`, then `(W, V′) ∈ 𝒱 k w ρ A`.  By induction
on `IdWrapAt` with `wrapL𝒱`: if `W = W₀ ⟨q⟩` is a value then `W₀` is a
value and `q` is inert (`Value`'s only cast form is `_《_》`,
`CastTerms.agda` 99-101).  If `W` is not required to be a value, the
`ℰ` form follows by `ℰ-castL` (Section 6) applied once per proxy.  The
mirror image on the right is the same with `wrapR𝒱`.


## 4. The counterexample without the typing premise

`IdWrap a W` (`FreeKit.agda` 373-376) asks only `Refl⇝ q` of each
proxy.  Take `A = ℕ`, `a = $3`, `W = $3 ⟨p⟩`:

* `W` is a value: `p` is a function coercion, so it is inert
  (`bad-value`, checked);
* `IdWrap ($3) W` holds (`bad-wrap`, checked);
* `(W, $3) ∉ 𝒱 (suc k) w ρ ℕ`: the `ι` clause needs `W ≐ $ κ`
  (`bad-unrelated`, checked, at the empty interpretation).

The term is ill-typed (`p` casts from `ℕ ⇒ ℕ`, `$3` has type `ℕ`), and
no run of a typed program returns it.  The same happens at `★`
(`$3 ⟨ℕ!⟩ ⟨q⟩` is a value and not an `Inj`) and at a variable
(`U ⟨α♯⟩ ⟨p⟩` is a value and not `SealAt`).  At `⇒` and `∀` a
mis-typed proxy does no harm: `($3 ⟨q⟩) · W` and `(g ⟨p⟩) •` are stuck,
and `ℰ` relates a stuck left program to anything.

**Corrected statement**: the one of Section 3, with the proxy's type
pinned to the relation's type read on its side.  For `free-k`'s
conclusion this premise holds: the proxies there come from the
generator at `⇑ᵗ A` (`refl-gen`), so they have type `A` once
`replaceTy X R B ≡ B` is known for `X` not in `B`.  Alternatively,
type preservation gives `⊢ W ⦂ A`, and inverting `⊢⟨⟩` on
`a ⟨q₁⟩ … ⟨qₙ⟩` gives each `qᵢ` the type `A ⇝ A`.


## 5. Step indexing

* **Extra steps on the left.**  `ℰ (suc k)` owes `ℰ k` after each left
  step, and `ℰ-down`, `𝒱-down` (`proof/Param/Expr.agda` 111-137,
  `Mono.agda` 279) supply it.  So a proxy that adds left steps only
  lowers what is owed.  In the `𝒱` form nothing is lost: at `⇒` the
  proxy's own `β-⇒` is the step that `ℰ (suc k)` of the application
  pays for, and the induction hypothesis is used at `k`.  At an atom,
  `wrapLℰ` at `suc k` needs `𝒱` only at `k`.
* **Extra steps on the right.**  `ℰ-antiR` (`Expr.agda` 163-192) takes
  any right run, with allocations, at no cost.  A reflexive proxy's
  right steps (`β-id`, `β-⇒`, `β-∀•`) allocate nothing.
* **`𝒪`** (`FreeKit.agda` 88-94) has the same guard, so a free theorem
  read off by `ℰ-𝒪` and `adequate` takes the proxies' steps as part of
  the run whose length picks the stage.
* **Induction order.**  On the proxy (equivalently on `A`), and, for
  the clause's own stage-`k` conjunct, on `k` with the same proxy:
  lexicographic in `(q, k)`.


## 6. The proof, left side, case by case

**`id`, at `‵ ι`, `★` or `＇ X`.**  `V ⟨id⟩` is not a value and not
blame, and its only step is `β-id` to `V` (determinism).  So
`wrapLℰ (suc k)` is `ℰ-antiL k (β-id v) (ℰ-val k v v′ (𝒱-down A h))`,
as `idArgℰ` (`FreeKit.agda` 328-339) already does for an argument.
`wrapL𝒱` has no `id` case (`id` is not inert).

At `＇ X` this is the whole story: the only reflexive proxy at
`＇ (σL ρ X)` is `id`, so no proxy is ever a value at a variable
position, and `Sealed`'s `SealAt` view is never asked to see through
one.  A proxy can sit under a seal, as `g ⟨p⟩` does under `α♯` in
Section 1, but that is the payload, read by the pair's relation `r`.
The lemma says nothing about payloads; a free theorem that wants
proxies under seals chooses an `r` that allows them (`free-k`'s
`Wrap`).

**`c ↦ d`, at `A₁ ⇒ B₁`.**  `V ⟨c ↦ d⟩` is a value.  The stage-`k`
conjunct is the induction on `k`.  The function clause: for `w′ ⊒ w`
and `(W, W′) ∈ 𝒱 (suc k) w′ A₁` (values), show

    ℰ (suc k) w′ B₁ (wk V ⟨c ↦ d⟩ · W) (wk V′ · W′)

(`wk` the weakening along `e`; it renames `c`, `d`, which stay
reflexive, `Refl-ren`, and keeps their types equal to `σL (ρ ↑ᴵ e)` of
`A₁`, `B₁`).  The left steps by `β-⇒` to `(wk V · W ⟨c⟩) ⟨d⟩`; so
(`ℰ-antiL`) it suffices to show, at `k` and `⌊ w′ ⌋`,

    ℰ k ⌊w′⌋ B₁ ((wk V · W ⟨c⟩) ⟨d⟩) (wk V′ · W′)

* The cast frame `□ ⟨d⟩` is on the left only.  `ℰ-castL` (below)
  reduces it to the hole, `ℰ k ⌊w′⌋ B₁ (wk V · W ⟨c⟩) (wk V′ · W′)`,
  plus, for related values `(U, U′)` at `B₁` in later worlds and lower
  stages, `ℰ (U ⟨d⟩) U′`: that is `wrapLℰ` at `d` (smaller).
* The hole: `reflStep` (`FreeKit.agda` 433-437) splits on `c`.  If
  `c` is inert then `W ⟨c⟩` is a value and `(W ⟨c⟩, W′) ∈ 𝒱 k` by
  `wrapL𝒱` at `c` (smaller) on `𝒱-down`; then `appℰ` with `V`'s clause
  (`𝒱-down`, then monotonicity to `⌊ w′ ⌋`).  If `c = id` then one
  more left step (`β-id` under `ξ-·₂`) and `appℰ` at the stage below,
  as `idArgℰ`.

The argument half is contravariant only in its mode (`flipᵐ μ`);
`Refl⇝` does not look at modes, and its type is still `A₁`.

**`∀ᶜ c`, at `` `∀ B ``.**  `V ⟨∀ᶜ c⟩` is a value.  The `∀` clause: for
`w′ ⊒ w` and a relation `r`, show

    ℰ (suc k) (newPair w′ r) (extᴵ (ρ ↑ᴵ e)) B ((wk V ⟨∀ᶜ c⟩) •) (wk V′ •)

The left steps by `β-∀•` (pure; `stepW keep` is the identity) to
`(wk V •) ⟨c⟩`, where `c`'s variable 0 is the new left name.  It
suffices to show

    ℰ k ⌊newPair w′ r⌋ (extᴵ (ρ ↑ᴵ e)) B ((wk V •) ⟨c⟩) (wk V′ •)

which is `ℰ-castL` with the hole `ℰ-down` of `V`'s own `∀` clause at
the same `w′`, `e` and `r`, and the frame `wrapLℰ` at `c` (smaller).
`c`'s type is `σL (extᴵ (ρ ↑ᴵ e)) B`, since `σL (extᴵ ρ′)` sends 0 to
the new name and `suc X` to `suc (σL ρ′ X)`.  No `ν-step` is involved:
the clause applies `V` to a name that the clause itself provides; in a
program, the binder's `ν-step` comes first and then this clause is
used (`binderV`, `CastBind`).  The run `use3` (Section 1) is this case
twice over, at the name `α`: `β-∀•`, `β-∀•`, and then the leaves
`id_α` step away.

**No other cases.**  `Refl⇝` has three constructors.  Tags,
projections, `ν`, `ν̅`, seals and `bot` are not reflexive proxies.

**`ℰ-castL`.**  `ℰ k w ρ B M M′` together with "for every later world
`w₁` and stage `j ≤ k`, related values `(U, U′)` at `B` give
`ℰ j w₁ (U ⟨d⟩) U′`" gives `ℰ k w ρ B (M ⟨d⟩) M′`.  Its proof is
`ℰ-bind`'s (`proof/Param/Bind.agda` 126-) with the right frame removed:
if `M` is a value, the right runs to `V′` and the continuation applies,
after `ℰ-antiR` back over the right run; if `M` is blame, so is
`M ⟨d⟩` in one step; if `M` steps, so does `M ⟨d⟩` (`ξ-⟨⟩`, with `d`
renamed by the store change, which keeps it reflexive), by `plug-inv`
at the frame `cast d`.  `ℰ-bind` itself cannot be used: `Frame`
(`proof/LR/Frame.agda` 25-38) has no empty frame for the right side.


## 7. The proof, right side

The mirror image, with two differences.

* Every proxy step is a right step, taken by `ℰ-antiR` (pure, world
  unchanged), so no stage is lost anywhere, and the induction
  hypotheses are used at the same stage.
* At `⇒`: the right steps by `β-⇒` to
  `(wk V′ · W′ ⟨c′⟩) ⟨d′⟩`.  If `c′` is inert then
  `(W, W′ ⟨c′⟩) ∈ 𝒱 (suc k) w′ A₁` by `wrapR𝒱` at `c′`; if `c′ = id`
  then one more right step gives `W′`.  `appℰ` with `V`'s clause gives
  the hole, and `ℰ-castR` adds `□ ⟨d′⟩` on the right with `wrapRℰ` at
  `d′`.  At `∀`: `β-∀•` on the right, `V`'s clause for the hole,
  `ℰ-castR` with `wrapRℰ` at `c′`.

**`ℰ-castR`** is `ℰ-bind` with the left frame removed: a left value
`M` makes the right `M′ ⟨d′⟩` run to `V′ ⟨d″⟩` (`d″` renamed along the
run's allocations), then the continuation and `ℰ-antiR`; left blame
gives right blame through `blame-⟨⟩`; a left step is passed through
unchanged.


## 8. Concrete check of the hard cases

* **`id` at a variable**: `use3`, steps 7, 9, 11 and 12 (`β-id` on
  `id_α`, both inside the argument and on the result).
* **`∀ᶜ`**: `use3`, steps 2 and 3 (`β-∀•` on each `q`).
* **`↦`, argument and result**: `comp1`, where `g ⟨p⟩ ⟨p⟩` is the
  argument of `f` and, for `f = λh. h`, the result; `use3`, steps 6
  and 8.


## 9. The composition free theorem

**Statement (on paper).**  Let `⟨ 0 , ∅ , [] ⟩ ⊢ F ⦂ ∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`,
`A`, `B` closed, and `f`, `a` closed values with `⊢ f ⦂ A ⇒ B` and
`⊢ a ⦂ A`.  If `F [A] [B] · f · a —↠ W` and `Value W`, then
`f · a —↠ W′` for some value `W′` and, for every `j`, some world `w`
with `𝒱 j w ∅ᴵ B W W′`.  In particular, if `B = ‵ ι` then `W ≐ W′`.

On `comp2`: `W = λx. (g ⟨p⟩ ⟨p⟩) x` and `W′ = λx. g x`, related at
`ℕ ⇒ ℕ`.  The statement "`W` is `W′` under reflexive proxies" is false
there (Section 1).

**Proof outline.**  As `free-k`'s `Kfun`
(`proof/Param/FreeTheorems.agda`; `notes/parametricity.md`,
Section 10), with two chosen relations:

* `X`'s pair carries `R_X = {(a₁, a₁′) | IdWrapAt A a a₁ and
  IdWrapAt A a a₁′}` (both weakened), which holds of the payloads that
  `α♯` seals: `a ⟨p⟩` on the way in.
* `Y`'s pair carries `R_Y`: at stage `j`, `(U, U′) ∈ R_Y` if `f · a`
  run from the empty store returns some `V` with `𝒱 j w ∅ᴵ B U V` for
  some world `w`.  `U′` is not constrained.

1. The two binders, as in `Kfun`, reach `V •` (`V •` related at
   `(X ⇒ Y) ⇒ X ⇒ Y` under both pairs) wrapped in the generated
   coercions.
2. **The function argument.**  `f ⟨p → β♯⟩ ⟨α♭ → id_β⟩` must be related
   at `X ⇒ Y`.  Given an argument sealed at `α` with payloads
   `(a₂, a₂′) ∈ R_X`: `α♭` opens it, `p` wraps it, and `f` is called
   on `a₂ ⟨p⟩` (left) and `a₂′ ⟨p⟩` (right; `p` is the walk of `A`,
   here and below).
   * The right returns a value whenever the left does: `(f, f)` is
     related at `A ⇒ B` by the fundamental property, and
     `(a₂ ⟨p⟩, a₂′ ⟨p⟩)` at `A` by the lemma on both sides, starting
     from `(a, a)` (fundamental property again).
   * The left result `U` is in `R_Y`: `(a₂ ⟨p⟩, a)` is related at `A`
     by the left lemma alone, so `f · a₂ ⟨p⟩` and `f · a` are related
     by `ℰ⟦B⟧`; the left value `U` gives the right value `V`.
   * `β♯` seals `U`; then `id_β` steps away.
3. **The argument `a`** becomes `a ⟨p⟩ ⟨α♯⟩`, related at `X` because
   `a ⟨p⟩ ∈ R_X` (`applySeal`, `refl𝒪`).
4. **The result** is sealed at `β`; `β♭` opens it (`unsealAt`) to a
   payload `U ∈ R_Y`, and there are no proxies on the way out at `Y`
   (the generator puts only `β♭` and `id_β` there).  So `W = U`, and
   `R_Y` gives `W′ = V`.  The run of `f · a` is deterministic, so `W′`
   does not depend on `j`.

Without the lemma, step 2 fails twice: the right's termination and the
`R_Y` fact both need `f` to accept a proxied argument in place of `a`.
This is the step that free theorems whose result is an argument
(`free-k`) do not have.


## 10. What the kit would need

1. **The lemma**: `wrapLℰ`, `wrapL𝒱`, `wrapRℰ`, `wrapR𝒱` (Section 3),
   by induction on the proxy, with the corollary for `IdWrapAt`.
2. **One-sided bind at a cast frame**: `ℰ-castL`, `ℰ-castR`
   (Sections 6, 7).  GTSFImp's `proof/Param/BindSide.agda` (`ℰ-bindL`,
   `ℰ-bindR`, any frame) is the template; only the cast frame is needed.
3. **A typed `IdWrap`** (`IdWrapAt T`), and `refl-gen`/`refl-con`
   restated to give their proxies the type `B` (with `replaceTy X R B ≡ B`
   for `X` not in `B`), so that `free-k`'s `Wrap` relation carries
   types.  Or: type preservation and inversion of `⊢⟨⟩` (Section 4).
4. **A chosen relation indexed by stage** for `Y`: `Chosen`
   (`FreeKit.agda` 548-) takes a relation `P` that ignores the stage;
   `R_Y` reads `𝒱 j w B` in a world `w` of its own (existentially
   quantified, not the pair's).  It must be closed under going a stage
   down (by `𝒱-down`) and under weakening `U` (by allocating the new
   left names, unpaired, in its own world, then monotonicity).
5. **The closed arguments' fundamental property, moved into the
   current world**: `parametricity` gives `f`, `a` related at the empty
   world; they are needed at the binders' worlds and at worlds pairing
   the left store with the store of `f · a`'s run.  This needs every
   world to extend `∅ʷ` along its stores, if `Mono` does not have it
   already.
6. **The sealed-function lemma** of step 2: a function under
   `p → β♯` and then `α♭ → id_β` is related at `X ⇒ Y` when it maps
   `R_X` into `R_Y`; `idWrap𝒱` (`FreeKit.agda` 809-) is the special
   case `f = λx. x`, `X = Y`.

The relation (`ParamRelation`), the fundamental theorem and the cast
lemma do not change.
