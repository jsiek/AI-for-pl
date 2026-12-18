# GTSFImp: the dynamic gradual guarantee and parametricity

A briefing on what is proved in `GTSFImp/` (branch state = `origin/main`)
and a map into the Agda.  Every link points at the line that defines
the named thing; paths are relative to `GTSFImp/notes/`.

Everything below is checked by `make check` in `GTSFImp/`, which runs
`agda --safe All.agda` (with `--prop`) and a scan for postulates,
holes and unsafe pragmas.  There are no postulates.


# 1. Overview

GTSFImp is a gradually typed System F in which

* consistency `A ∼ B` is designed to agree with "having a common lower
  bound in imprecision", where imprecision includes the rule `∀⊑`
  that makes a universal less precise than its instance at `★`:

      ∀X. X ⇒ X  ⊑  ★ ⇒ ★

* a type application allocates a fresh type variable in a runtime type
  store (there is no `ν` binder in terms); the polymorphic body sees
  the new variable abstractly, and values crossing the boundary are
  sealed and unsealed by conversions `↑` / `↓`.

A concrete program that exercises all of this (from
`genExample` [Example.agda:163](../Example.agda)):

    ((λx:★. x) ⟨ gen X. (X! ↦ ？X) ⟩) [ℕ] 42   —↠   42

The dynamic identity is cast to `∀X. X ⇒ X`; instantiating it at `ℕ`
allocates `α := ℕ`, the argument `42` is sealed at `α`, tagged with
`α`, untagged, unsealed, and returned (trace in Section 6).

**The two headline results.**

1. The dynamic gradual guarantee:
   `dynamic-gradual-guarantee` [GradualGuarantee.agda:34](../GradualGuarantee.agda),
   whose conclusion is observational precision `⊑ᵒᵇˢ` (Section 9).
   Example: `(λx:ℕ. x) 3 ⊑ (λx:★. x) 3`; the left returns `3`, so the right must
   return `3` or `3` injected into `★` (it returns `3 ⟨ ℕ! ⟩`).
2. Relational parametricity for the cast calculus, with free theorems:
   `parametricity` [Parametricity.agda:41](../Parametricity.agda) and the free
   theorems in `FreeTheorems.agda`. Example: if `f : ∀X. X ⇒ X` and `f [ℕ] 3`
   returns a value, that value is `3`.

**What is new, in one paragraph.**  GTSFImp keeps the rule
`∀X. X ⇒ X ⊑ ★ ⇒ ★` and proves, for a single cast calculus,
the dynamic gradual guarantee (by a step-indexed Kripke logical
relation in the style of New, Jamner and Ahmed, with two step-counting
directions) and relational parametricity (by a second logical
relation).  Instantiation is side-effect free: it allocates a type
variable and wraps, but never runs a check and never blames.  Casts
between `∀` and non-`∀` types are `inst` and `gen` casts.  The
parametricity theorem is exact at base types and `★`
and holds "up to inert identity wrappers" at other types; two checked
counterexamples show why exactness fails there.  Both developments are
`--safe`: the parametricity relation is `Prop`-valued and takes
propositional resizing as a hypothesis (a record argument, not a
postulate).

Sources for this section: `GTSFImp/README.md`, `GTSFImp/Rationale.md`
(the design decisions), [parametricity.md](parametricity.md) and
[logrel-dgg.md](logrel-dgg.md).


# 2. Types and imprecision

## Syntax

    Type            A, B, C  ::=  X | ι | ★ | A ⇒ B | ∀X. A
    Base type       ι        ::=  ℕ | 𝔹
    Ground type     G, H     ::=  X | ι | ★ ⇒ ★ | ∀X. ★
    Atomic type              ::=  X | ι | ★
    Type context    Δ        ::=  ∅ | Δ, X

This file writes every variable and binder with a name (`∀X. A`,
`λx. N`, `ΛX. V`, `inst X. c`, ...) and substitution as `A[X:=B]`,
`N[x:=V]` and `c[X:=B]`.  A type context `Δ` is a list of distinct
type variables (`Δ, X` requires `X ∉ Δ`), and a type is well formed
in `Δ` if its free variables are in `Δ`.  The order is used only in
Section 10, where a world's right context must be a prefix of the
right context of each later world.

The Agda uses de Bruijn indices instead: types are `＇ X`, `‵ ι`, `★`,
`A ⇒ B`, `` `∀ A ``.  There a type context is just the number of type
variables in scope (`TyCtx = ℕ`), and `Ty Δ` is the types whose free
variables are below `Δ`.

* `TyCtx` [Types.agda:21](../Types.agda)
* `Ty` [Types.agda:46](../Types.agda)
* `Ground` [Types.agda:187](../Types.agda)
* `Atom` [Types.agda:218](../Types.agda)

## Imprecision (μ ⊢ A ⊑ B)

`A ⊑ B` means `A` is at least as precise as `B`.  The environment `μ`
marks each type variable `X⊑X` (it may only be compared with itself)
or `X⊑★` (it may be compared with `★`).  At top level every variable
is `X⊑X`: `A ⊑ B` is `idᵐ ⊢ A ⊑ B`.

All the rules (`_⊢_⊑_` [Imprecision.agda:44](../Imprecision.agda)):

    ---------- (★⊑★)    ---------- (ι⊑ι)    ---------- (X⊑X)
    μ ⊢ ★ ⊑ ★           μ ⊢ ι ⊑ ι           μ ⊢ X ⊑ X

    μ ⊢ A ⊑ A′    μ ⊢ B ⊑ B′                μ, X⊑X ⊢ A ⊑ B
    ------------------------ (⇒⊑⇒)          ------------------ (∀⊑∀)
    μ ⊢ A ⇒ B ⊑ A′ ⇒ B′                     μ ⊢ ∀X.A ⊑ ∀X.B

    μ ⊢ A ⊑ ★    μ ⊢ B ⊑ ★
    ---------------------- (⇒⊑★)    ---------- (ι⊑★)
    μ ⊢ A ⇒ B ⊑ ★                   μ ⊢ ι ⊑ ★

    ---------- (X⊑★)  μ(X) = X⊑★
    μ ⊢ X ⊑ ★

    μ, X⊑★ ⊢ A ⊑ B
    --------------- (∀⊑)  A not a variable, X occurs in A,
    μ ⊢ ∀X.A ⊑ B          X not free in B

    ------------- (∀★⊑★)      μ, X⊑X ⊢ A ⊑ ★
    μ ⊢ ∀X.★ ⊑ ★              --------------- (∀⊑★)  A ≠ ★
                              μ ⊢ ∀X.A ⊑ ★

    ------------------ (bot-elim)     -------------- (bot⊑★)
    μ ⊢ ∀X.X ⊑ ∀X.★                   μ ⊢ ∀X.X ⊑ ★

Example: the rule `∀⊑` lets a universal be less precise than
its instance at `★`:

        X⊑★ ⊢ X ⊑ ★  (X⊑★)      X⊑★ ⊢ X ⊑ ★  (X⊑★)
        ---------------------------------------- (⇒⊑⇒)
        X⊑★ ⊢ X ⇒ X ⊑ ★ ⇒ ★
        ---------------------------------------- (∀⊑)
        ⊢ ∀X. X ⇒ X ⊑ ★ ⇒ ★

Other examples, of the less obvious rules: `∀X. ℕ ⊑ ★` by `∀⊑★` (the body
does not use `X` at `★`), `∀X. ★ ⊑ ★` by `∀★⊑★`.  The last two rules
exist so that consistency coincides with a common lower bound for the
empty universal `∀X.X` (charter of `Imprecision.agda`).

Constructor locations: `∀⊑` [Imprecision.agda:84](../Imprecision.agda),
`∀⊑★` [Imprecision.agda:95](../Imprecision.agda),
`X⊑★` [Imprecision.agda:79](../Imprecision.agda).

Properties (statements at top level, proofs in `proof/`):

    Lemma (imprecise-star).  If A is closed then A ⊑ ★.
    Lemma (⊑-unique).  Any two derivations of μ ⊢ A ⊑ B are equal.
    Lemma (⊑-trans).  If μ ⊢ A ⊑ B and μ ⊢ B ⊑ C then μ ⊢ A ⊑ C.

* `imprecise-star` [ImprecisionProperties.agda:17](../ImprecisionProperties.agda)
* `⊑-unique` [ImprecisionProperties.agda:21](../ImprecisionProperties.agda)
* `⊑-trans` [ImprecisionComposition.agda:14](../ImprecisionComposition.agda)

Uniqueness matters later: the logical relation is indexed by
derivations, and e.g. `∀X. X ⇒ X ⊑ ★` has exactly one (by `∀⊑`; `∀⊑★`
would need `X ⊑ ★` at mode `X⊑X`).


# 3. Consistency and casts

## Modes

    Mode        v  ::=  X∼X | X∼★ | ★∼X | ★∼X∼★
    Env∼        μ  ::=  a vector of modes, one per type variable

* `∀ᶜ` binds its variable at `X∼X` (`extᵐ`), `inst` at `X∼★`
  (`instᵐ`), `gen` at `★∼X` (`genᵐ`).
* A function's domain is checked under `flip μ`, which swaps `X∼★`
  and `★∼X`.
* At top level, `A ∼ B` is `idᶜ ⊢ A ∼ B`, where every free variable
  is `★∼X∼★` ("cross" mode).
* `Var∼` [Consistency.agda:28](../Consistency.agda), `Env∼` is a `Vec`, so equal
  environments are equal as data (no function extensionality).

## Casts (μ ⊢ A ∼ B)

A derivation of `μ ⊢ A ∼ B` is a **cast**; the cast calculus applies
it to a term as `M ⟨ c ⟩`.  Variables `c`, `d` range over casts.

    Cast      c, d  ::=  id | c ↦ d | ∀ᶜX. c | c ! | ？ c | inst X. c
                       | gen X. c
                       | bot-elim | bot-intro

Rules (`_⊢_∼_` [Consistency.agda:250](../Consistency.agda)):

    ------------- (id)   A atomic
    μ ⊢ id : A ∼ A

    flip μ ⊢ c : A′ ∼ A    μ ⊢ d : B ∼ B′
    ------------------------------------- (↦)
    μ ⊢ c ↦ d : A ⇒ B ∼ A′ ⇒ B′

    μ, X∼X ⊢ c : A ∼ B
    -------------------------- (∀ᶜ)
    μ ⊢ ∀ᶜX. c : ∀X.A ∼ ∀X.B

    μ ⊢ c : A ∼ G
    -------------- (!)   G ground, μ ⊢ G ∼★, A ≠ ★
    μ ⊢ c ! : A ∼ ★

    μ ⊢ c : G ∼ B
    -------------- (？)  G ground, μ ⊢★∼ G, B ≠ ★
    μ ⊢ ？ c : ★ ∼ B

    μ, X∼★ ⊢ c : A ∼ B
    ------------------------ (inst)  A not a variable, X occurs in A,
    μ ⊢ inst X. c : ∀X.A ∼ B          X not free in B, B ≠ ★

    μ, ★∼X ⊢ c : A ∼ B
    ------------------------ (gen)   B not a variable, X occurs in B,
    μ ⊢ gen X. c : A ∼ ∀X.B           X not free in A, A ≠ ★

    ----------------------------- (bot-elim)
    μ ⊢ bot-elim : ∀X.X ∼ ∀X.★

    ----------------------------- (bot-intro)
    μ ⊢ bot-intro : ∀X.★ ∼ ∀X.X

The gates: `μ ⊢ G ∼★` holds for `★ ⇒ ★`, `ι`, `∀X.★`, and for a variable `X`
whose mode is `X∼★` or `★∼X∼★`; `μ ⊢★∼ G` is the mirror
(`_⊢_∼★` [Consistency.agda:153](../Consistency.agda)). Constructor locations:
`inst` [Consistency.agda:285](../Consistency.agda),
`gen` [Consistency.agda:293](../Consistency.agda),
`∀ᶜ` [Consistency.agda:264](../Consistency.agda),
`bot-intro` [Consistency.agda:305](../Consistency.agda).

Examples (`instId` [Example.agda:137](../Example.agda),
`genId` [Example.agda:160](../Example.agda)):

    inst X. (？X ↦ X!)  :  ∀X. X ⇒ X  ∼  ★ ⇒ ★
    gen X.  (X! ↦ ？X)  :  ★ ⇒ ★     ∼  ∀X. X ⇒ X

`inst` binds `X` in mode `X∼★`: `X` may be injected into `★` (`X!`)
in positive positions and projected (`？X`) in negative ones, where
the mode is flipped.  `gen` binds `X` in mode `★∼X`, the mirror.

Operations on casts used by reduction:

* `refl∼ A`: the identity cast at `A`, built from `id`, `↦`, `∀ᶜ`.
  `refl∼` [Consistency.agda:668](../Consistency.agda)
* `c[X:=C]`, for the body `c` of `∀ᶜX. c` (`X` at `X∼X`): substitute
  the type `C` for `X`; each `id X` becomes `refl∼ C`.  Example:
  `(id X ↦ id X)[X:=ℕ ⇒ ℕ] = (id ℕ ↦ id ℕ) ↦ (id ℕ ↦ id ℕ)`.
  `_[_]ᶜ` [Consistency.agda:1449](../Consistency.agda)
* `c[X:=★]`, for the body `c` of `inst X. c` (`X` at `X∼★`): close
  `X` at `★`; `X!` becomes `id ★`.
  Example: `(？X ↦ X!)[X:=★] = id ★ ↦ id ★`.  In the Agda this is a
  separate operation, `c [ ★/0 ]ᶜ`:
  `close-instᶜ` [Consistency.agda:1347](../Consistency.agda)

## Consistency and imprecision

    Theorem (consistency-iff-common-lower).
      If c : A ∼ B is cross-free then D ⊑ A and D ⊑ B for some D;
      if D ⊑ A and D ⊑ B for some D then A ∼ B.

`consistency-iff-common-lower` [ImprecisionConsistency.agda:17](../ImprecisionConsistency.agda).
Example: `∀X. X ⇒ X ∼ ★ ⇒ ★` and the common lower bound is `∀X. X ⇒ X` itself.
Cross-free (`CrossFree` [Consistency.agda:1485](../Consistency.agda)) means no
gate uses the `★∼X∼★` mode. It is needed: with a free variable `X`, the
declarative relation derives `X ∼ ★` by `(id X) !` through the cross gate, but
`X` has no lower bound below `★` because `⊑` marks free variables `X⊑X`.

`Consistency2.agda` defines an algorithmic consistency `A ∼ᵘ B` as
"the selector `lower?` finds a common lower bound"; it is what the
type checker uses.

    Theorem (consistent-star).  If A is closed then A ∼ ★.
    Theorem (consistency↔consistency2).
      If c : A ∼ B is cross-free then A ∼ᵘ B; if A ∼ᵘ B then A ∼ B.

* `_∼ᵘ_` [Consistency2.agda:417](../Consistency2.agda)
* `consistent-star` [ConsistencyProperties.agda:19](../ConsistencyProperties.agda)
* `consistency↔consistency2` [ConsistencyProperties.agda:22](../ConsistencyProperties.agda)


# 4. The source language

## Syntax and typing

    Term   L, M, N  ::=  x | λx:A. M | L ·[ℓ] M | ΛX. V | M [A] | κ
                       | L ⊕[op at ℓ] M
    Value  V        ::=  λx:A. M | κ | ΛX. M

The body of `ΛX. V` must be a value (so instantiation never runs
computation).  Applications and primitives carry a label `ℓ`; the
compiler drops it, and `blame` in the cast calculus has no label.

    Term context  Γ  ::=  ∅ | Γ, x:A

In Agda a term context is a list of types over `Δ`
(`TermCtx Δ = List (Ty Δ)`), with variables as de Bruijn indices;
here they are named, `x:A`.
The source typing judgment is `Δ ∣ Γ ⊢ M ⦂ A`: `Δ` gives the type
variables in scope and `Γ` the types of the term variables.

* `GTerm` [GradualTerms.agda:39](../GradualTerms.agda)
* `TermCtx` [TermCtx.agda:13](../TermCtx.agda)
* `_∣_⊢_⦂_` [GradualTerms.agda:81](../GradualTerms.agda)

Typing (`Δ ∣ Γ ⊢ M ⦂ A`), the rules that use consistency:

    Γ ⊢ L ⦂ A ⇒ B    Γ ⊢ M ⦂ A′
    --------------------------- (⊢·)   A ∼ A′
    Γ ⊢ L ·[ℓ] M ⦂ B

    Γ ⊢ L ⦂ ★    Γ ⊢ M ⦂ A′
    ----------------------- (⊢·★)  A′ ∼ ★
    Γ ⊢ L ·[ℓ] M ⦂ ★

    Value V    Γ, X ⊢ V ⦂ A
    ----------------------- (⊢Λ)   X occurs in A
    Γ ⊢ ΛX. V ⦂ ∀X. A

    Γ ⊢ M ⦂ ∀X. B
    ----------------- (⊢•)
    Γ ⊢ M [A] ⦂ B[X:=A]

    Γ ⊢ L ⦂ A    Γ ⊢ M ⦂ B
    ------------------------------ (⊢⊕)  A ∼ arg(op), B ∼ arg(op)
    Γ ⊢ L ⊕[op at ℓ] M ⦂ res(op)

plus the usual rules for variables, `λ` and constants.  Note `⊢Λ`'s
side condition: the bound variable must occur in the body's type.
`GradualTypeCheck.agda` is a type checker for this judgment.

## Source precision (M ⊑ M′)

The judgment `μ ∣ γ ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p` carries the imprecision derivation
`p : μ ⊢ A ⊑ B` of the two types
(`_∣_⊢ᴳ_⊑_⦂_⊑_∶_` [GradualTermImprecision.agda:103](../GradualTermImprecision.agda)).
The rules, by name:

* `x⊑xᴳ`, `ƛ⊑ƛᴳ`, `κ⊑κᴳ`, `⊕⊑⊕ᴳ`: structural.
* `·⊑·ᴳ` (both operators functions), `·⊑·★ᴳ` (left a function, right
  at `★`), `·★⊑·★ᴳ` (both at `★`).
* `Λ⊑Λᴳ`: both sides `Λ`, at `∀⊑∀`.
* `Λ⊑ᴳ`: a left `ΛX. V` against any right term `N′`, at `∀⊑`; the
  body is compared with `N′` under `X⊑★`:

        X⊑★ ∣ γ′ ⊢ᴳ V ⊑ N′ ⦂ A ⊑ B ∶ p
        ------------------------------------- (Λ⊑ᴳ)  A not a variable,
        μ ∣ γ ⊢ᴳ ΛX. V ⊑ N′ ⦂ ∀X.A ⊑ B ∶ ∀⊑ p          X occurs in A

* `[]⊑[]ᴳ`: both sides instantiate.  `[]⊑ᴳ`: only the left
  instantiates, at a type `T ⊑ ★`:

        M ⊑ M′ ⦂ ∀X.A ⊑ B ∶ ∀⊑ p    μ ⊢ T ⊑ ★
        -------------------------------------- ([]⊑ᴳ)
        M [T] ⊑ M′ ⦂ A[X:=T] ⊑ B

Rule locations:
`Λ⊑ᴳ` [GradualTermImprecision.agda:156](../GradualTermImprecision.agda),
`[]⊑ᴳ` [GradualTermImprecision.agda:176](../GradualTermImprecision.agda).

Examples
(`id-prec` [GradualGuaranteeExamples.agda:146](../GradualGuaranteeExamples.agda)):

    (λx:ℕ. x) 3  ⊑  (λx:★. x) 3     at ℕ ⊑ ★  (by ι⊑★)

and, using `∀⊑` on terms (rule `Λ⊑ᴳ`):

    ΛX. λx:X. x  ⊑  λx:★. x         at ∀X. X ⇒ X ⊑ ★ ⇒ ★


# 5. The cast calculus

## Syntax

    Term       L, M, N  ::=  x | λx. N | L · M | ΛX. V | M ⦂∀X.B [A]
                           | $κ
                           | M ⊕[op] N | M ⟨ c ⟩ | M ↑ c↑ | M ↓ c↓ | blame
    Conv↑      c↑, d↑   ::=  unseal X R | c↓ ↦↑ d↑ | ∀↑X. c↑ | id↑ A
    Conv↓      c↓, d↓   ::=  seal X R   | c↑ ↦↓ d↓ | ∀↓X. c↓ | id↓ A
    Store      Σ        ::=  ∅ | Σ, X | Σ, X := A

* `λx. N` has no type annotation; a type application `M ⦂∀X.B [A]`
  records the universal `∀X.B` that it instantiates.
* `M ⟨ c ⟩` applies the cast `c : μ ⊢ A ∼ B`.
* `M ↑ c↑` (reveal) and `M ↓ c↓` (conceal) are conversions; a
  variable over conversions always carries its arrow, `c↑` or `c↓`:
  `unseal X R : X ⇒↑ R` and `seal X R : R ⇒↓ X`.  The representation
  `R` is recorded in the conversion.
* A store entry is `X` (bound by an enclosing `ΛX`, `store-lift`) or
  `X := A` (allocated at run time, `store-bind`).  Reduction never
  reads the store; only its size matters.

Links: `Term` [CastTerms.agda:40](../CastTerms.agda),
`Conv↑` [Conversion.agda:44](../Conversion.agda),
`Conv↓` [Conversion.agda:58](../Conversion.agda),
`TyStore` [TyStore.agda:15](../TyStore.agda).

## Generated conversions

A type application wraps the body in a conversion generated from the
body's type.

`B⟪X↑R⟫` unseals `X` in positive positions and seals it in
negative ones; `B⟪R↓X⟫` is the mirror (it is
`makeConceal X R B` in the Agda).  Writing `B[X:=R]`
for `B` with `X` replaced by `R` (`replaceTy`):

    B⟪X↑R⟫  :  Conv↑ B (B[X:=R])
    B⟪R↓X⟫  :  Conv↓ (B[X:=R]) B

The two are defined by mutual recursion on `B`:

    X⟪X↑R⟫          =  unseal X R
    Y⟪X↑R⟫          =  id↑ Y                 if Y ≠ X
    ι⟪X↑R⟫          =  id↑ ι
    ★⟪X↑R⟫          =  id↑ ★
    (A ⇒ B)⟪X↑R⟫    =  A⟪R↓X⟫ ↦↑ B⟪X↑R⟫
    (∀Y. A)⟪X↑R⟫    =  ∀↑Y. A⟪X↑R⟫

    X⟪R↓X⟫          =  seal X R
    Y⟪R↓X⟫          =  id↓ Y                 if Y ≠ X
    ι⟪R↓X⟫          =  id↓ ι
    ★⟪R↓X⟫          =  id↓ ★
    (A ⇒ B)⟪R↓X⟫    =  A⟪X↑R⟫ ↦↓ B⟪R↓X⟫
    (∀Y. A)⟪R↓X⟫    =  ∀↓Y. A⟪R↓X⟫

In the `∀` cases `Y` is chosen distinct from `X` and not free in `R`
(the Agda shifts `X` and `R` under the binder, `Fin.suc X`, `⇑ᵗ R`).
The function case swaps to the other function on the domain,
which is where the polarity flips.  The generator walks the whole type,
so where `X` does not occur it leaves identity conversions such as
`id↓ ℕ ↦↑ id↑ ℕ` rather than a single `id↑ (ℕ ⇒ ℕ)`; these matter for
parametricity (Section 11).

Examples:

    (α ⇒ α)⟪α↑ℕ⟫  =  seal α ℕ ↦↑ unseal α ℕ
                         : Conv↑ (α ⇒ α) (ℕ ⇒ ℕ)

    ((ℕ⇒ℕ) ⇒ β ⇒ (ℕ⇒ℕ))⟪β↑𝔹⟫
        =  (id↑ ℕ ↦↓ id↓ ℕ) ↦↑ (seal β 𝔹 ↦↑ (id↓ ℕ ↦↑ id↑ ℕ))

* `〖_,_↑_〗` [Conversion.agda:77](../Conversion.agda)
  (written `_⟪_↑_⟫` here)
* `makeConceal` [Conversion.agda:88](../Conversion.agda)
  (written `_⟪_↓_⟫` here)

## Values

    Value V, W  ::=  λx. N | ΛX. V | $κ
                   | V ⟨ c ⟩   if c is inert
                   | V ↑ c↑    if c↑ is  _ ↦↑ _  or  ∀↑ _
                   | V ↓ c↓    if c↓ is  seal X R,  _ ↦↓ _  or  ∀↓ _
    Inert c     ::=  (id G) ! | c ↦ d | ∀ᶜX. c | gen X. c   (c GenSafe)
    GenSafe c   ::=  c ↦ d | ∀ᶜX. c | inst X. c | gen X. c (c GenSafe)

`GenSafe` keeps a check that could fail (a projection) out from under a
suspended `gen`; an `inst` may sit there because instantiation never
fails (`Rationale.md`, "Instantiation does not perform observable
computation").

* `Value` [CastTerms.agda:126](../CastTerms.agda)
* `Inert` [CastTerms.agda:85](../CastTerms.agda)
* `GenSafe` [CastTerms.agda:62](../CastTerms.agda)

## Typing (⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A)

A cast-calculus context `⟨ Δ , Σ , Γ ⟩` has three parts: the type
context `Δ`; a store `Σ` with one entry per type variable of `Δ`
(`TyStore Δ`); and a term context `Γ`
over `Δ`, as in the source.  Going under `ΛX` adds `X` to `Δ` and a
lifted entry `X` to `Σ` (`⇑ᵉᵗ`), while an allocation adds `α` to `Δ`
and `α := A` to `Σ` (`_,ˢ_`); in the Agda both also shift `Γ`.  In
the rules below `Γ ⊢ M ⦂ A` abbreviates `⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A`.

* `Ctx` [CastTerms.agda:142](../CastTerms.agda)

The rules that differ from System F
(`_⊢_⦂_` [CastTerms.agda:174](../CastTerms.agda)):

    Γ ⊢ M ⦂ A    c : μ ⊢ A ∼ B
    -------------------------- (⊢⟨⟩)
    Γ ⊢ M ⟨ c ⟩ ⦂ B

    Γ ⊢ M ⦂ A    Σ ⊢↑ c↑       (c↑ : Conv↑ A B)
    ----------------------- (⊢reveal)
    Γ ⊢ M ↑ c↑ ⦂ B

    Γ ⊢ M ⦂ A    Σ ⊢↓ c↓       (c↓ : Conv↓ A B)
    ----------------------- (⊢conceal)
    Γ ⊢ M ↓ c↓ ⦂ B

    Value V    ⟨ Δ, X , Σ, X , Γ ⟩ ⊢ V ⦂ A
    ------------------------------------- (⊢Λ)
    Γ ⊢ ΛX. V ⦂ ∀X. A

    Γ ⊢ L ⦂ ∀X. C
    ------------------------ (⊢•)
    Γ ⊢ L ⦂∀X.C [A] ⦂ C[X:=A]

    ------------------- (⊢blame)
    Γ ⊢ blame ⦂ A

`Σ ⊢↑ c↑` checks that every `unseal X R` in `c↑` has `Σ ∋ X ⦂ R`
(`_⊢↑_` [Conversion.agda:128](../Conversion.agda)). The cast rule does not check
the cast's mode environment `μ` against anything: a cast carries its own modes.


# 6. Reduction

## Pure reduction (M —→ N)

`_—→_` [Reduction.agda:152](../Reduction.agda):

    $κ ⊕[op] $κ′              —→  $κ″                           (δ-⊕)
    (λx. N) · V               —→  N[x:=V]                       (β)
    V ⟨ id A ⟩                —→  V                             (β-id)
    (V ⟨ c ↦ d ⟩) · W         —→  (V · (W ⟨ c ⟩)) ⟨ d ⟩         (β-⇒)
    (V ⟨ ∀ᶜX. c ⟩) ⦂∀X.B [C]  —→  (V ⦂∀X.A [C]) ⟨ c[X:=C] ⟩      (β-∀)
                                    if ∀ᶜX. c : ∀X.A ∼ ∀X.B
    V ⟨ c ! ⟩                 —→  V ⟨ c ⟩ ⟨ (id G) ! ⟩          (ground)
                                    if c : A ∼ G and A ≠ G
    V ⟨ ？ c ⟩                —→  V ⟨ ？(id G) ⟩ ⟨ c ⟩          (expand)
                                    if c : G ∼ B and G ≠ B
    V ⟨ G! ⟩ ⟨ ？G ⟩          —→  V                             (tag-untag)
    V ⟨ G! ⟩ ⟨ ？H ⟩          —→  blame         if G ≠ H        (tag-untag-bad)
    V ⟨ bot-intro ⟩           —→  blame                         (blame-bot-intro)
    (V ↑ (c↓ ↦↑ d↑)) · W      —→  (V · (W ↓ c↓)) ↑ d↑           (β-reveal-⇒)
    (V ↓ (c↑ ↦↓ d↓)) · W      —→  (V · (W ↑ c↑)) ↓ d↓           (β-conceal-⇒)
    V ↑ id↑ A                 —→  V                             (id-reveal)
    V ↓ id↓ A                 —→  V                             (id-conceal)
    (V ↓ seal X R) ↑ unseal X R  —→  V                          (conceal-reveal)

plus blame propagation: `blame-·₁`, `blame-·₂`, `blame-•`, `blame-⟨⟩`,
`blame-reveal`, `blame-conceal`, `blame-⊕₁`, `blame-⊕₂`.

Tags at variables are compared by name: `tag-untag-bad` covers
`V ⟨ α! ⟩ ⟨ ？β ⟩` with `α ≠ β`.  `β-∀` is the only rule that
substitutes a type into a cast; it allocates nothing.

## Store-changing reduction (M —→[ χ ] N)

A step carries a store change

    χ  ::=  keep | α := A

where `α := A` allocates the type variable `α`, which must be fresh
(not in `Δ`), and binds it to `A` in the store.  The change names the
variable, and the result of the step refers to it.  In the Agda the
change is `bind A`, with no name: the new variable is always de Bruijn
index 0 and the old parts are shifted.
`_—→[_]_` [Reduction.agda:310](../Reduction.agda):

    M —→ N
    -------------- (pure-step)
    M —→[keep] N

    (ΛX. V) ⦂∀X.B [A]
      —→[α:=A]  V[X:=α] ↑ B[X:=α]⟪α↑A⟫                     (β-Λ)
    V ⟨ inst X. c ⟩
      —→[α:=★]  ((V ⦂∀X.A [α]) ↑ A[X:=α]⟪α↑★⟫)
                  ⟨ c[X:=★] ⟩                              (β-inst)
    (V ⟨ gen X. c ⟩) ⦂∀X.B [C]
      —→[α:=C]  V ⟨ c[X:=α] ⟩ ↑ B[X:=α]⟪α↑C⟫               (β-gen)
                  if GenSafe c
    (V ↑ ∀↑X. c↑) ⦂∀X.B [A]
      —→[α:=A]  ((V ⦂∀X.C [α]) ↑ c↑[X:=α])
                  ↑ B[X:=α]⟪α↑A⟫                           (β-reveal-∀)
    (V ↓ ∀↓X. c↓) ⦂∀X.B [A]
      —→[α:=A]  ((V ⦂∀X.C [α]) ↓ c↓[X:=α])
                  ↑ B[X:=α]⟪α↑A⟫                           (β-conceal-∀)

(here `inst X. c : ∀X.A ∼ B`, `gen X. c : A ∼ ∀X.B`,
`∀↑X. c↑ : Conv↑ (∀X.C) (∀X.B)`, and `α` is fresh), and congruence
rules `ξ-·₁`, `ξ-·₂`, `ξ-•`, `ξ-⟨⟩`, `ξ-reveal`, `ξ-conceal`, `ξ-⊕₁`,
`ξ-⊕₂`, which carry `χ` (in the Agda they also shift the parts that
did not step).

* `β-Λ` [Reduction.agda:318](../Reduction.agda)
* `β-inst` [Reduction.agda:324](../Reduction.agda)
* `β-gen` [Reduction.agda:335](../Reduction.agda)
* `β-reveal-∀` [Reduction.agda:346](../Reduction.agda)
* `β-conceal-∀` [Reduction.agda:355](../Reduction.agda)
* `β-∀` [Reduction.agda:177](../Reduction.agda)

Design point: instantiation (`β-Λ`, `β-inst`, `β-gen`, `β-reveal-∀`,
`β-conceal-∀`) allocates and wraps, but never blames and never runs a
check; every check sits outside a suspended `gen` (`GenSafe`).

## Multi-step reduction (M —↠[ χs ] N)

A run records the list of its store changes, in order:

    χs  ::=  [] | χ ∷ χs

    ---------------- (↠-refl)
    M —↠[ [] ] M

    M —→[ χ ] N    N —↠[ χs ] P
    --------------------------- (↠-step)
    M —↠[ χ ∷ χs ] P

Each step's change applies to the store left by the steps before it,
so a variable allocated by an earlier step may appear in later
changes (in the `inst` trace below, `α := ★` and then `β := α`).
`M —↠ N` means `M —↠[ χs ] N` for some `χs`.

* `_—↠[_]_` [Reduction.agda:441](../Reduction.agda)

## A worked trace: sealing and unsealing through `gen`

The program from Section 1 (`genExample` [Example.agda:163](../Example.agda)),
with `c = α! ↦ ？α` after allocation:

       ((λx. x) ⟨ gen X. (X! ↦ ？X) ⟩) ⦂∀X.(X ⇒ X) [ℕ] · 42
    —→[α:=ℕ]  ((λx. x) ⟨ c ⟩ ↑ (seal α ℕ ↦↑ unseal α ℕ)) · 42     β-gen
    —→  (((λx. x) ⟨ c ⟩) · (42 ↓ seal α ℕ)) ↑ unseal α ℕ        β-reveal-⇒
    —→  (((λx. x) · ((42 ↓ seal α ℕ) ⟨ α! ⟩)) ⟨ ？α ⟩)
          ↑ unseal α ℕ                                         β-⇒
    —→  ((42 ↓ seal α ℕ) ⟨ α! ⟩ ⟨ ？α ⟩) ↑ unseal α ℕ            β
    —→  (42 ↓ seal α ℕ) ↑ unseal α ℕ                            tag-untag
    —→  42                                                     conceal-reveal

The `gen` variable stays in the cast as a runtime tag `α`; the
allocation's reveal seals the argument at `α` (negative position) and
unseals the result (positive position).  Agda checks the rule at every
step (`genExample-rules` [Example.agda:281](../Example.agda), using
`evalRules` [Eval.agda:547](../Eval.agda)), and each intermediate term
above was compared with the evaluator's run (`evalTerms`).

## A worked trace: `inst` allocates twice

From `instExample` [Example.agda:140](../Example.agda), with `f = ΛX. λx. x`,
`v = 42⟨ℕ!⟩`, `r↑ = (seal β α ↦↑ unseal β α)` and
`s↑ = (seal α ★ ↦↑ unseal α ★)`:

       ((f ⟨ inst X. (？X ↦ X!) ⟩) · v) ⟨ ？ℕ ⟩
    —→[α:=★]  (((f ⦂∀X.(X⇒X) [α]) ↑ s↑) ⟨ id ★ ↦ id ★ ⟩ · v)
                ⟨ ？ℕ ⟩                                      β-inst
    —→[β:=α]  ((((λx. x) ↑ r↑) ↑ s↑) ⟨ id ★ ↦ id ★ ⟩ · v) ⟨ ？ℕ ⟩  β-Λ
    —→  ((((λx. x) ↑ r↑) ↑ s↑) · (v ⟨ id ★ ⟩)) ⟨ id ★ ⟩ ⟨ ？ℕ ⟩   β-⇒
    —→  ((((λx. x) ↑ r↑) ↑ s↑) · v) ⟨ id ★ ⟩ ⟨ ？ℕ ⟩             β-id
    —→  ((((λx. x) ↑ r↑) · (v ↓ seal α ★)) ↑ unseal α ★)
          ⟨ id ★ ⟩ ⟨ ？ℕ ⟩                                   β-reveal-⇒
    —→  ((((λx. x) · (v ↓ seal α ★ ↓ seal β α)) ↑ unseal β α)
          ↑ unseal α ★) ⟨ id ★ ⟩ ⟨ ？ℕ ⟩                     β-reveal-⇒
    —→  (((v ↓ seal α ★ ↓ seal β α) ↑ unseal β α)
          ↑ unseal α ★) ⟨ id ★ ⟩ ⟨ ？ℕ ⟩                     β
    —→  ((v ↓ seal α ★) ↑ unseal α ★) ⟨ id ★ ⟩ ⟨ ？ℕ ⟩         conceal-reveal
    —→  v ⟨ id ★ ⟩ ⟨ ？ℕ ⟩                                    conceal-reveal
    —→  v ⟨ ？ℕ ⟩                                             β-id
    —→  42                                                     tag-untag

(`β-id` fires on the argument first because `ξ-·₂` reduces the
argument `v ⟨ id ★ ⟩` before the application.)

The `inst` variable is closed at `★` in the cast (`X!` became `id ★`)
and is represented only by the seals of the allocation's reveal: the
`ℕ` tag passes through the abstract boundary and the final projection
succeeds (`Rationale.md`, "Instantiation closes consistency at star";
the run confirms `(？X ↦ X!)[X:=★] = id ★ ↦ id ★`).  Agda checks the
rule at every step (`instExample-rules` [Example.agda:285](../Example.agda)),
and each term above was compared with the evaluator's run.

A blaming run (`blameExample` [Example.agda:215](../Example.agda)): the
non-parametric `λx. λy. y : ★ ⇒ ★ ⇒ ★` cast by `gen X. gen Y. …` to
`∀X.∀Y. X ⇒ Y ⇒ X` and run at `[ℕ] [𝔹] 42 true` returns its second argument,
which carries `Y`'s tag; the result projection checks `X`'s tag, and
`tag-untag-bad` blames.  The run takes 20 steps; Agda checks the rule at
each (`blameExample-rules` [Example.agda:290](../Example.agda)): `β-gen`,
`β-reveal-∀`, `β-gen` allocate `X` and `Y`; reveals and the
`β-⇒`/`β` pairs pass `42` and `true` in under their seals and tags;
`tag-untag-bad` fires on `true`'s `Y` tag against `？X`; three
`blame-reveal` steps propagate blame out through the reveals.

## Observations of a run

    Convergesᶜ M      =  M —↠ N for some N that is a value or blame
    Divergesᶜ M       =  not (Convergesᶜ M)
    DivergeOrBlameᶜ M =  every N with M —↠ N is blame or steps
    ConstOrInj ι κ V  =  V is $κ, or V is $κ ⟨ c ! ⟩ injected at ι

* `Convergesᶜ` [Reduction.agda:476](../Reduction.agda)
* `Divergesᶜ` [Reduction.agda:481](../Reduction.agda)
* `DivergeOrBlameᶜ` [Reduction.agda:485](../Reduction.agda)
* `ConstOrInj` [Reduction.agda:494](../Reduction.agda)


# 7. Compilation

`compileᴱ` (`compileᴱ` [Elaborate.agda:36](../Elaborate.agda)) translates a
typing derivation; a cast goes wherever the typing used consistency:

    ⟦ x ⟧                =  x
    ⟦ λx:A. M ⟧          =  λx. ⟦ M ⟧
    ⟦ L ·[ℓ] M ⟧         =  ⟦ L ⟧ · (⟦ M ⟧ ⟨ eager (sym e) ⟩)
                              (⊢·, e : A ∼ A′)
    ⟦ L ·[ℓ] M ⟧         =  (⟦ L ⟧ ⟨ ？(id ★ ↦ id ★) ⟩) · (⟦ M ⟧ ⟨ eager e ⟩)
                              (⊢·★, e : A′ ∼ ★)
    ⟦ ΛX. V ⟧            =  ΛX. ⟦ V ⟧
    ⟦ M [A] ⟧            =  ⟦ M ⟧ ⦂∀X.B [A]        (M : ∀X. B)
    ⟦ κ ⟧                =  $κ
    ⟦ L ⊕[op at ℓ] M ⟧   =  (⟦ L ⟧ ⟨ eager e₁ ⟩) ⊕[op] (⟦ M ⟧ ⟨ eager e₂ ⟩)

Casts are inserted even when trivial (`3 ⟨ id ℕ ⟩`, removed by `β-id`). The cast
on a dynamic operator is always
`dynamic-function-cast` [Elaborate.agda:33](../Elaborate.agda).
`Compile.compile` is `compileᴱ` with `eager` left out, together with its
typing.

Example (README; checked in `notes/ParamCounterexample.agda`):

    (λh:∀X. X ⇒ X. h) (ΛX. λx:X. x)
      ~>  (λh. h) · ((ΛX. λx. x) ⟨ ∀ᶜX. (id X ↦ id X) ⟩)
      —↠  (ΛX. λx. x) ⟨ ∀ᶜX. (id X ↦ id X) ⟩

The application inserts the reflexive cast at `∀X. X ⇒ X`; the run returns it as
a value
(`pass-result` [notes/ParamCounterexample.agda:101](ParamCounterexample.agda)).

**Eager normal form.** `eager` (`eager` [EagerCast.agda:117](../EagerCast.agda))
rewrites every `gen Y. inst X. d` to `inst X. gen Y. d`, and the new
cast has the type of the old one (in the Agda, `d` is renamed to
exchange the two de Bruijn variables). Example: the compiled cast
`inst Y. gen Z. ((Z!) ↦ (？Y ↦ Y!)) : ∀Y. ★ ⇒ Y ⇒ Y ∼ ∀Z. Z ⇒ ★ ⇒ ★`
(`notes/cast-reachability.md`, row 1). Without it the more precise program could
instantiate a paired variable before the less precise one does
([logrel-dgg.md](logrel-dgg.md), Section 2). `proof/LR/EagerCast.agda` defines
the predicate `Eager` [proof/LR/EagerCast.agda:45](../proof/LR/EagerCast.agda).

    Theorem (compileᴱ-⊢).  If Δ ∣ Γ ⊢ M ⦂ A then
      ⟨ Δ , Σ , Γ ⟩ ⊢ compileᴱ M⊢ ⦂ A, for every store Σ.

* `compileᴱ-⊢` [CompileTyping.agda:24](../CompileTyping.agda)
* `compileᴱ-⊢-closed` [CompileTyping.agda:30](../CompileTyping.agda)


# 8. Baseline metatheory

    Theorem (progress).  If ⟨ Δ , Σ , ∅ ⟩ ⊢ M ⦂ A then M is a value,
      or M —→[ χ ] N for some χ and N, or M = blame.

    Theorem (preservation).  If ⟨ Δ , Σ , ∅ ⟩ ⊢ M ⦂ A and M —→[ χ ] N
      then ⟨ χ ▷ (Δ , Σ) , ∅ ⟩ ⊢ N ⦂ A, where
        keep ▷ (Δ , Σ)    =  (Δ , Σ)
        α:=B ▷ (Δ , Σ)    =  (Δ, α , Σ, α := B).
      (multi-preservation: preservation with —↠[ χs ] for —→[ χ ].)

    Theorem (det).  If M —→[ χ₁ ] N₁ and M —→[ χ₂ ] N₂ then the store
      changes and the results agree, up to the choice of the fresh
      name (in the Agda, exactly).

    Theorem (det-↠-value).  Two runs of M to values agree.

    Theorem (↠-value-blame).  No M runs both to a value and to blame.

* `progress` [TypeSafety.agda:24](../TypeSafety.agda)
* `preservation` [TypeSafety.agda:32](../TypeSafety.agda)
* `multi-preservation` [TypeSafety.agda:39](../TypeSafety.agda)
* `det` [Determinism.agda:22](../Determinism.agda)
* `det-↠-value` [Determinism.agda:30](../Determinism.agda)
* `↠-value-blame` [Determinism.agda:38](../Determinism.agda)

Results over different store sizes are compared as dependent pairs, so
no heterogeneous equality is needed.  The imprecision and consistency
properties are in Sections 2 and 3.


# 9. The dynamic gradual guarantee

## Statement

`dynamic-gradual-guarantee` [GradualGuarantee.agda:34](../GradualGuarantee.agda).
Let `μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p` be closed, and `M⊢`, `M′⊢` any typing
derivations. Write `N = compileᴱ M⊢` and `N′ = compileᴱ M′⊢` (the
prime marks the less precise side).  Then `N ⊑ᵒᵇˢ N′ ⦂ A ⊑ B`.

*Observational precision* `N ⊑ᵒᵇˢ N′ ⦂ A ⊑ B`
(`_⊑ᵒᵇˢ_⦂_⊑_` [ObservationalPrecision.agda:29](../ObservationalPrecision.agda)),
for closed cast-calculus programs `N : A` and `N′ : B`, is a record
with four fields:

    1. (left-value) If N —↠ V and V is a value, then N′ —↠ V′ for
       some value V′, and if A = ι then V = $κ and ConstOrInj ι κ V′.
    2. (left-diverges) If Divergesᶜ N then Divergesᶜ N′.
    3. (right-value) If N′ —↠ V′ and V′ is a value, then either
       N —↠ V for some value V (and if B = ι then V = V′ = $κ for some
       κ), or N —↠ blame.
    4. (right-diverges) If Divergesᶜ N′ then DivergeOrBlameᶜ N.

Observational precision observes constants only, not the logical
relation, so the relation stays out of the audit surface.  The relation itself
relates final values at every type (`RelAt` in the proof).  The
guarantee is stated for every typing derivation of `M` and `M′`.

## Examples

From `GradualGuaranteeExamples.agda`, each pair compiled by `compileᴱ`
and run by `Eval`:

* `(λx:ℕ. x) 3  ⊑  (λx:★. x) 3` at `ℕ ⊑ ★`. Left returns `3`; part 1 says the
  right returns `3` or `3` injected; it returns `3 ⟨ ℕ! ⟩`
  (`id-three` [GradualGuaranteeExamples.agda:185](../GradualGuaranteeExamples.agda)).
* `(λx:ℕ. x) 3 + 1  ⊑  (λx:★. x) 3 + 1` at `ℕ ⊑ ℕ`. The right returns `4`; part
  3 says the left also returns `4`
  (`add-part3` [GradualGuaranteeExamples.agda:224](../GradualGuaranteeExamples.agda)).
* The more precise program blames:

      (λx:ℕ. x) ((λy:★. y) true)  ⊑  (λx:★. x) ((λy:★. y) true)

  The left casts `true ⟨ 𝔹! ⟩` to `ℕ`, and `tag-untag-bad` blames; the right
  returns `true ⟨ 𝔹! ⟩`. Part 3 at the right's run must take its blame branch
  (`b-part3` [GradualGuaranteeExamples.agda:268](../GradualGuaranteeExamples.agda)).


# 10. The logical relation for the DGG (proof/LR/)

Design note: [logrel-dgg.md](logrel-dgg.md).  Its Sections 6.1 to 6.10
are the first paper design; Section 6.11 replaces semantic relations
by descriptors, and that is what the Agda defines.  Below is what the
Agda defines.

## Route

    source precision  --(elaboration-preserves-precision)-->
    cast-calculus precision  --(fundamental)-->
    semantic judgment  --(closedℰ)-->
    ℰ at the initial world  --(adequacy)-->  ⊑ᵒᵇˢ

So `dgg` has three pieces: precision of compilation, the fundamental
lemma, and adequacy.

* `elaboration-preserves-precision` [proof/LR/Meta.agda:56](../proof/LR/Meta.agda)
* `fundamental` [proof/LR/Fundamental.agda:21](../proof/LR/Fundamental.agda)
* `adequacy` [proof/LR/Adequacy.agda:383](../proof/LR/Adequacy.agda)
* `dgg` [proof/LR/Guarantee.agda:79](../proof/LR/Guarantee.agda)

## Two-context type precision (Φ ⊢ A ⊑ B)

The left type `A` and the right type `B` have separate type contexts,
`Δ` and `Δ′`.  A correspondence `Φ` lists the left type variables and
says how each relates to the right:

    Φ  ::=  ∅ | Φ, X⊑Y | Φ, X⊑★ | Φ, X dead

* `X⊑Y`: the left `X` is paired with the right `Y` (bound by `∀⊑∀`).
* `X⊑★`: `X` is left-only, compared with `★` (bound by `∀⊑`, or by a
  left-only `ΛX`).
* `X dead`: `X` is compared with nothing (bound by `∀⊑★`).

The left context `Δ` is all the variables of `Φ`; the right context
`Δ′` is the `Y`s of its pairs.  (The Agda also has `gonly`, a left-only
`X` beside a right `Y` that nothing pairs; it is used only inside the
cast lemma.)

The rules are those of Section 2, except for variables and the rules
that bind one:

    (X⊑Y) ∈ Φ                  (X⊑★) ∈ Φ
    ---------- (X⊑Y)           ---------- (X⊑★)
    Φ ⊢ X ⊑ Y                  Φ ⊢ X ⊑ ★

    Φ, X⊑Y ⊢ A ⊑ B
    ------------------- (∀⊑∀)
    Φ ⊢ ∀X.A ⊑ ∀Y.B

    Φ, X⊑★ ⊢ A ⊑ B
    --------------- (∀⊑)   A not a variable, X occurs in A
    Φ ⊢ ∀X.A ⊑ B

    Φ, X dead ⊢ A ⊑ ★
    ------------------ (∀⊑★)
    Φ ⊢ ∀X.A ⊑ ★

`∀⊑★` stands for two rules of Section 2, `∀★⊑★` and `∀⊑★`: it has no
side condition `A ≠ ★`, so `∀X. ★ ⊑ ★` is `∀⊑★` at `★⊑★`.  Examples:
`∀X. ℕ ⊑ ★` and `∀X. ★ ⇒ ★ ⊑ ★`.

*Why this rule:* it is for a `∀` below `★` whose body never compares
`X` with anything.  Section 2 writes its premise at mode `X⊑X`; there
`X ⊑ ★` is not derivable and the right type `★` has no `X`, so `X`
cannot occur free in `A`.  `X dead` says that directly, and no rule
reads a dead variable.  The rule differs from `∀⊑` in what the right
value is: under `∀⊑★` it is a polymorphic value injected at `∀★`, and
both sides instantiate; under `∀⊑` (where `X` occurs in `A`, so the
two rules never apply to one type) only the left does.  *Why one rule
here and two in Section 2:* the logical relation has one clause for
each rule, and the two clauses were the same up to the body's
derivation; Section 2 keeps its two rules, and the translations between
the judgments split and join them (`forget`, `back`).

`∀⊑` extends only the left context: `B` gains no variable.  Example:

    X⊑★ ⊢ X ⊑ ★ (X⊑★)     X⊑★ ⊢ X ⊑ ★ (X⊑★)
    ---------------------------------------- (⇒⊑⇒)
    X⊑★ ⊢ X ⇒ X ⊑ ★ ⇒ ★
    ---------------------------------------- (∀⊑)
    ∅ ⊢ ∀X. X ⇒ X ⊑ ★ ⇒ ★

In the Agda, `Φ : Corr Δ Δ′` is de Bruijn: `[]` is `∅`, and `pair Φ`,
`only Φ`, `dead Φ` extend `Φ` with `X⊑Y`, `X⊑★`, `X dead`.

The single-context relation of Section 2 allows `X ⊑ X` for every
variable, which admits a counterexample to catch-up
(`notes/denotational-dgg.md`, Section 8, risk 4).

* `Corr` [proof/LR/Precision.agda:31](../proof/LR/Precision.agda)
* `forget` [proof/LR/PrecisionImp.agda:133](../proof/LR/PrecisionImp.agda)
* `back` [proof/LR/PrecisionImp.agda:257](../proof/LR/PrecisionImp.agda)
* `_⊢_⊑_` [proof/LR/Precision.agda:89](../proof/LR/Precision.agda)

## Cast-calculus term precision

The judgment is `Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p`: under the
correspondence `Φ` and a context `γ` of entries `x : A ⊑ A′`, `M`
is at least as precise as `M′`, at the types `A ⊑ B` with derivation
`p : Φ ⊢ A ⊑ B`.  The rules `x⊑x`, `ƛ⊑ƛ`, `·⊑·`, `Λ⊑Λ`, `•⊑•`, `κ⊑κ`
and `⊕⊑⊕` are congruences: the left and right terms have the same
form, and the
types are related by the matching precision rule (`Λ⊑Λ` extends `Φ`
with `X⊑Y`).  The other four rules are not congruences.

A `Λ` on the left alone, at `∀⊑` (the term-level counterpart of the
type rule `∀⊑`):

    Φ, X⊑★ ∣ γ ⊢ V ⊑ N′ ⦂ A ⊑ B ∶ p
    ------------------------------------- (Λ⊑)   V a value,
    Φ ∣ γ ⊢ ΛX. V ⊑ N′ ⦂ ∀X.A ⊑ B ∶ ∀⊑ p          A not a variable,
                                                  X occurs in A

A type application on the left alone, at a type `T ⊑ ★`:

    Φ ∣ γ ⊢ M ⊑ M′ ⦂ ∀X.A ⊑ B ∶ ∀⊑ p    Φ ⊢ T ⊑ ★
    ---------------------------------------------- (•⊑)
    Φ ∣ γ ⊢ M ⦂∀X.A [T] ⊑ M′ ⦂ A[X:=T] ⊑ B ∶ r

(for any `r : Φ ⊢ A[X:=T] ⊑ B`).   (surprising? or doesn't matter because uniqueness?)
Casts on both sides, at any eager casts whose types are related:

    Φ ∣ γ ⊢ M ⊑ M′ ⦂ C ⊑ C′ ∶ p    Φ ⊢ A ⊑ A′
    ------------------------------------------ (⟨⟩⊑⟨⟩)   c : C ∼ A,
    Φ ∣ γ ⊢ M ⟨ c ⟩ ⊑ M′ ⟨ c′ ⟩ ⦂ A ⊑ A′                c′ : C′ ∼ A′,
                                                        both eager

   (where's the : p in the conclusion? -Jeremy)


A cast on the right alone, only the one that elaboration inserts on an
operator of type `★`:

    Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ ★ ∶ p    Φ ⊢ A ⊑ ★ ⇒ ★
    ------------------------------------------------- (⊑⟨⟩)
    Φ ∣ γ ⊢ M ⊑ M′ ⟨ ？(id ★ ↦ id ★) ⟩ ⦂ A ⊑ ★ ⇒ ★

The two-sided rule does not relate the casts to each other, only
their types; the cast lemma has to cover every pair of eager casts at
related types.

* `_∣_⊢_⊑_⦂_⊑_∶_` [proof/LR/CastPrecision.agda:101](../proof/LR/CastPrecision.agda)
* `Λ⊑` [proof/LR/CastPrecision.agda:128](../proof/LR/CastPrecision.agda)
* `•⊑` [proof/LR/CastPrecision.agda:144](../proof/LR/CastPrecision.agda)
* `⟨⟩⊑⟨⟩` [proof/LR/CastPrecision.agda:164](../proof/LR/CastPrecision.agda)
* `⊑⟨⟩` [proof/LR/CastPrecision.agda:176](../proof/LR/CastPrecision.agda)

## What the relation must handle

The value relation `𝒱ᵈₙ⟦ p ⟧ w δ Vl Vr` relates a left value to a less
precise right value at the precision derivation `p`.  Each of its
indices, and each auxiliary definition below, answers one difficulty:

* **Two directions `d`.**  The guarantee has two halves: if the left
  returns a value then so does the right; if the right returns a value
  then the left returns one or blames.  A step-indexed relation proves
  each half by counting the steps of the program whose run is assumed:
  `≺` counts the left's steps and `≻` the right's (as in New, Jamner
  and Ahmed).
* **A stage `n`.**  `★` contains functions on `★`, so the relation at
  `★` refers to itself; the stage (a step index) drops there.
* **Worlds `w`.**  Both programs allocate type names as they run
  (`β-Λ`, `β-inst`, `β-gen`), at different times and in different
  numbers.  A world records the names each side has allocated, and what
  a left value injected at a name, `W ⟨ α! ⟩`, is related to.  Related
  values must stay related as the programs run on, so the function and
  `∀` clauses quantify over future worlds.
* **Codes.**  A `∀` value is related if its instantiations are
  related for every relation that the bound variable might stand for,
  as in parametricity.  Quantifying over relations into `Set` inside a
  definition into `Set` needs an impredicative universe, which Agda
  with `--safe` lacks.  So the `∀` clauses quantify over codes
  (descriptors in the Agda), syntax that names a relation, and read
  the named relation only at lower stages.
* **Interpretations `δ`.**  `p` has free type variables; `δ` says
  what each one is on each side and which relation its values are in.
* **The guard `G`.**  In `≻` the left's steps are not counted, so a
  left-only step (a projection `？α`, a reveal, an instantiation) must
  take values related at stage `n` to values related at stage `n`.
  Such steps happen at precisions into `★`, and `G` makes the relation
  there read a lower stage, or stage `n` itself on a smaller left term,
  so that the definition stays well founded.

## Replay: the right may allocate first

Replay fixes a problem with an earlier design of worlds, which the
Agda used before replay (`notes/logrel-dgg.md`, Section 7,
Design (W)).  We start with that design; the next section gives the
current one.  In the earlier design a world `w` has three parts:

* the names of the left store, oldest first;
* the names of the right store, oldest first;
* for each left name `α`, its **partner**: the right name `β` that
  corresponds to it, if any.  The partner says what a left value
  injected at `α`, `W ⟨ α! ⟩`, is related to: a right value injected
  at `β`, `W′ ⟨ β! ⟩`, with `W` and `W′` related.

A **future** of `w` is a world `w′` whose stores extend those of `w`
and whose partners agree with those of `w` on the old left names.
When a program allocates, the new name is added to the end of its
store, so a run from `w` arrives at a future of `w`.

**Values are related by their uses.**  A simulation follows the two
programs' actual runs and matches them step by step.  A logical
relation instead says when two *values* are related, by what happens
when each is used: two functions are related if applying them to
related arguments gives related results, and two `∀` values are
related if instantiating them gives related results.  These uses are
hypothetical: the definition quantifies over every future world in
which a use might start.  So a proof that knows "`Vl` and `Vr` are
related" learns something about runs that start from any future it
picks, not about a run that the programs performed.

Leaving out stages and directions, two terms `Ml` and `Mr` are related
in `w` if, whenever the left runs to a value, the right runs to a
value too, and the two values are related in the world where the runs
arrive.  In the diagrams below reduction is vertical, precision is
horizontal, and a world is written `left store / right store`; the
left run is given, and the right run and the bottom row are what the
relation promises:

    Ml               Mr                       w
     |                |
     | ↠              | ↠
     v                v
    Ul        ⊑      Ur                       a future of w

For `Vl` and `Vr` related in `w`, the two `∀` clauses say:

* `∀⊑∀`, at `∀X.A ⊑ ∀X.B`: for every future `w′` of `w`, every
  relation for `X`, and type arguments `T`, `T′` for it, the two
  instantiations, both started from `w′`, are related terms:

      Vl ⦂∀X.A [T]     Vr ⦂∀X.B [T′]          w′
       |                |
       | ↠              | ↠
       v                v
      Ul        ⊑      Ur                     a future of w′
                (at A ⊑ B, X read by the chosen relation)

* `∀⊑`, at `∀X.A ⊑ B` with `X` compared with `★` (for example
  `∀X. X⇒X ⊑ ★⇒★`): the right does not instantiate, and each left
  instantiation is related to `Vr` itself:

      Vl ⦂∀X.A [T]     Vr                     w′
       |                |
       | ↠              | 0
       v                v
      Ul        ⊑      Vr                     a future of w′
                (at A ⊑ B, with X ⊑ ★)

In the `∀⊑∀` clause the left and the right instantiate at the same
time, both from `w′`.  The programs need not do that.  A right cast
`inst X. c` allocates when the cast runs, while the left's matching
cast `∀ᶜX. c′` is a value and allocates nothing; the left allocates
only at each later type application.  So the right can allocate a name
long before the left allocates its partner.  Example
(`notes/logrel-dgg.md`, Section 7, Obstacle O1), with `left ⊑ right`:

    G      =  (λg:∀X.X⇒X. g) (λy:★. y)
    left   =  (λf:∀X.X⇒X. (λn:ℕ. f [𝔹] true) (f [ℕ] 3)) G
    right  =  (λf:★⇒★.    (λn:★. f true)     (f 3))     G

Both sides compute `G` to `V = (λy. y) ⟨ gen X. (X! ↦ ？X) ⟩`, and
then cast it to `f`'s parameter type:

* Left: `V ⟨ ∀ᶜX. (id X ↦ id X) ⟩` is a value.  Then `f [ℕ]`
  allocates `α₁ := ℕ` and `f [𝔹]` allocates `α₂ := 𝔹` (`β-gen`).
* Right: `V ⟨ inst X. c ⟩` allocates `β₁ := ★` (`β-inst`), and its
  instantiation `V ⦂∀X.(X⇒X) [β₁]` allocates `β₂ := β₁` (`β-gen`),
  all before `f` is called.  The result is one value `W′`, which both
  calls of `f` use, and which tags its argument with `β₂!`.

Inside `λy. y`, the left's `3`, sealed and tagged `α₁!`, meets the
right's `3` tagged `β₂!`; later the left's `true` tagged `α₂!` meets
the right's `true` tagged `β₂!`.  So the world must give both `α₁` and
`α₂` the partner `β₂`.

**An attempted proof, with the earlier design of worlds.**  We're trying
prove the case of the cast lemma (see "The cast lemma" below) for a
left `∀ᶜ` cast against a right `inst` cast, for the two casts of this
example.  Let `w` be the world with both stores empty and
`Vl = V ⟨ ∀ᶜX. (id X ↦ id X) ⟩`.  Then:

    Hypothesis.  V and V are related values
                 at ∀X.X⇒X ⊑ ∀X.X⇒X, in w.
    Goal.        Vl and V ⟨ inst X. c ⟩ are related terms
                 at ∀X.X⇒X ⊑ ★⇒★, in w.

The hypothesis holds by the fundamental lemma, since `V` is the value
of `G` on both sides.  The goal is an instance of the expression
relation's diagram above.  `Vl` is a value, so the left takes 0 steps;
the right runs as follows, where `s = (β₁ ⇒ β₁)⟪β₁↑★⟫`:

    Vl                V ⟨ inst X. c ⟩                     w : [] / []
     |                 |
     | 0               | β₁ := ★
     |                 v
     |                ((V ⦂∀X.(X⇒X) [β₁]) ↑ s) ⟨ c[X:=★] ⟩
     |                 |
     |                 | β₂ := β₁
     v                 v
    Vl        ⊑       W′ = (U₂ ↑ s) ⟨ c[X:=★] ⟩           [] / [β₁, β₂]

Here `U₂` is the result of the program's instantiation
`V ⦂∀X.(X⇒X) [β₁]`, which allocated `β₂`.  What remains of the goal
is the bottom row: the values `Vl` and `W′` related at
`∀X. X⇒X ⊑ ★⇒★`, in the world `[] / [β₁, β₂]`, which is a `∀⊑`
clause.  For each left instantiation `Vl ⦂∀X.(X⇒X) [T]` it must relate
the left's result to `W′`, and so to `U₂` inside it.

To do so the proof uses the hypothesis, which is a `∀⊑∀` clause.
After `β-∀` the left's instantiation is `V ⦂∀X.(X⇒X) [T]`, and to use
the clause the proof picks a future `w″` of `w` and the right type
argument `β₁`, the one `W′` was built with.  The clause then speaks
about the run of `V ⦂∀X.(X⇒X) [β₁]` **started from `w″`**.  That is a
second run of the right instantiation: the program never performs it;
the clause quantifies over it.  It reproduces the program's run, and
arrives at `U₂`, only if it allocates the name that the program's run
allocated, `β₂`; which name it allocates depends on `w″`.

For the first instantiation, `f [ℕ]`, the proof can pick
`w″ = [] / [β₁]`, the world just after `β-inst`.  From there the
right's allocation takes the next name, `β₂`, so the clause's run is
the program's run, and the clause's proof gives `α₁` the partner `β₂`.

The second instantiation, `f [𝔹]`, starts at `w₂ = [α₁] / [β₁, β₂]`,
with `α₁ ↦ β₂`.  Using the clause at `w₂` itself gives this
(`Ul` and `U₃` are the two results):

    V ⦂∀X.(X⇒X) [𝔹]   V ⦂∀X.(X⇒X) [β₁]          w₂ : [α₁] / [β₁, β₂]
     |                 |
     | α₂ := 𝔹         | β₃ := β₁
     v                 v
    Ul        ⊑       U₃                  [α₁, α₂] / [β₁, β₂, β₃], α₂ ↦ β₃
              (the ∀⊑∀ clause for V against V, at w₂)

Where the partner `α₂ ↦ β₃` comes from: the clause's result world
gives the new left name `α₂` a partner, chosen by the clause's proof
(see `Arrive` below).  `Ul` injects its argument at `α₂` and `U₃`
injects its argument at `β₃`, so for `Ul` and `U₃` to be related the
partner of `α₂` is `β₃`.  The right's new name is not chosen by the
proof: the world fixes it, and from `w₂` an allocation takes a name
after `β₂`.

So the clause relates `Ul` to `U₃`, with `α₂ ↦ β₃`.  But the program
holds `U₂`, which injects its argument at `β₂`; the program needs
`α₂ ↦ β₂`, and nothing relates `Ul` to `U₂`.  Renaming `β₃` to `β₂`
does not help: `β₂` is already in the store, so the renaming would
merge two names.  Nor can the proof pick a `w″` whose right store is
`[β₁]`, the right store before the program's instantiation ran, as it
did for `f [ℕ]`: `w″` must have `w₂`'s left store and partners, so
that its result combines with what the proof already knows about
`α₁`, and `α₁`'s partner `β₂` is not a name of the right store `[β₁]`.
In the earlier design of worlds no such world exists.

**The fix: replay.**  The world gets a fourth part: the right
**reservations**, a list of right names that come after the names of
the right store.  A **reserved** name is one that partners may name
but that the right program has not yet allocated.  At an allocation
the right takes the oldest reserved name, and a new name only if none
is reserved.

The proof now picks for `w″` a *replay world* `wᵣ`: the left store and
partners of `w₂`, but the right store as it was when the cast ran,
`[β₁]`, with the names the right allocated since, here `β₂`, reserved:

    V ⦂∀X.(X⇒X) [𝔹]   V ⦂∀X.(X⇒X) [β₁]     wᵣ : [α₁] / [β₁] (β₂ reserved)
     |                 |
     | α₂ := 𝔹         | β₂ := β₁  (the oldest reserved name)
     v                 v
    Ul        ⊑       U₂                       [α₁, α₂] / [β₁, β₂], α₂ ↦ β₂
              (the ∀⊑∀ clause for V against V, at wᵣ)

The right instantiation `V ⦂∀X.(X⇒X) [β₁]` has now appeared in three
runs, from three worlds:

| run              | right store       | allocates    | result | α₂'s partner |
|------------------|-------------------|--------------|--------|--------------|
| program, at cast | [β₁]              | β₂           | U₂     | (none yet)   |
| attempt, at w₂   | [β₁, β₂]          | β₃, new      | U₃     | β₃           |
| replay, at wᵣ    | [β₁], β₂ reserved | β₂, reserved | U₂     | β₂           |

The crux is the third column, since the partner of `α₂` follows it.
The replay and the program's run start from the same term,
`V ⦂∀X.(X⇒X) [β₁]`, and the same right store, `[β₁]`, and both
allocate `β₂`.  By determinism of reduction the replay is then the
program's run step for step, so it arrives at the program's own `U₂`,
and the clause's proof gives `α₂` the partner `β₂`, as the program
needs.

Finally, moving the reserved names into the store gives back a future
of `w₂`, and monotonicity carries the result there.

For this to work, the right names of a world, its store followed by
its reservations, may grow only at their end, so that the oldest
reserved name is the one the original run allocated.  A cast
`inst X. inst Y. c` allocates for both binders at once; there the
inner binder's clause is also used at a replay world, one inside the
outer binder's replay.

## Worlds

In this section `α` ranges over left store names and `β` over right
names.  A world (`World` [proof/LR/World.agda:117](../proof/LR/World.agda))

    w  =  ⟨ ΔL , ΔR , ΘR , ΣR , partner ⟩

has five parts:

* `ΔL`, the names of the left store, oldest first.  Reduction never
  reads a store's contents (Section 5), so the world records only the
  names, which left values mention in seals and injections.
* `ΔR`, the names of the right store, oldest first.
* `ΘR`, the right **reservations**: the **reserved** names, oldest
  first, which come after the names of `ΔR`.  The right program
  allocates them next, so that a right run can be replayed from the
  store it started from.  The world is **ordinary** if `ΘR` is empty.
  *Why:* see Replay above (`notes/logrel-dgg.md`, Section 7,
  Design (W)).  The Agda keeps instead one list of all the right
  names, `ΔR, ΘR` here (the field `ΔR`, the "scope"), with the right
  store (`storeR`) a prefix of it
  (`Prefix` [proof/LR/World.agda:53](../proof/LR/World.agda)).
* `ΣR`, the right store's contents: a store over `ΔR` (Section 5), in
  which right terms are typed.  *Why:* the cast lemma needs right
  values to be typed.  An ill-typed right value such as `$0` passes
  the `∀⊑∀` clause at low stages, but a right `inst` cast on it gets
  stuck.  Typing needs the contents: `V ↑ unseal β R` is typed only
  where the store binds `β := R`.
* `partner` (the field `tag` in the Agda), which gives every
  `α ∈ ΔL` a partner `partner(α)`: how a left value injected at the
  ground `α` relates to a right value of type `★`.
  *Why:* the `★⊑★` clause meets left values `W ⟨ α! ⟩`.  What `W` must
  be related to depends on the instantiation that allocated `α`, not
  on any type in `p`, so the world records it.

A partner is

    Partner  π  ::=  (β, e) | (none, e)

where `e` is an entry, a code that describes the values of `α` (see
"Codes", next section).

* `(β, e)` is for a name allocated on both sides: the right value is
  injected at the ground `β` too, and the two payloads are related by
  `e`.
* `(none, e)` is for a left-only name: the right value itself is
  related to the left payload by `e`.

The entry also describes the left values sealed by `α`: in the
fundamental lemma a type variable closed by the store name `α` reads
its values by that entry (`FundI`).  "Examples: partners", in the
value relation, works two partners through.

* `Tag` [proof/LR/Desc.agda:73](../proof/LR/Desc.agda)
  (`Partner` here)

Left terms are over `ΔL` and right terms over `ΔR`; partners,
codes and interpretations may name any right name, of
`ΔR, ΘR`.

An **extension** `e : w′ ⊒ w`
(`_⊒_` [proof/LR/World.agda:139](../proof/LR/World.agda)), where
`w′ = ⟨ ΔL′ , ΔR′ , ΘR′ , ΣR′ , partner′ ⟩`, is an injective,
order-preserving renaming `ρL : ΔL → ΔL′` such that

1. `ΔR` is a prefix of `ΔR′`, and `ΔR, ΘR` is a prefix of
   `ΔR′, ΘR′`;
2. `partner′(ρL(α)) = ρL(partner(α))` for every `α ∈ ΔL`;
3. every entry of `ΣR` is an entry of `ΣR′`.

`ρL(−)` renames the left names in a term, type, partner or code and
leaves the right names alone: the left store may be renamed, while the
right store and the list of all right names only grow at their new
ends.  (The Agda, being de Bruijn, also has renamings `ρR` of all the
right names and `ρS` of the right store;
`Grows` and `Coh` force both to be the inclusions, which are the
identity on names.)

*Why each condition.*  Extensions are the futures in which related
values must stay related, so the relation is closed under them.
Condition 2 keeps what old left names relate to, and 3 keeps right
terms typed.  The right grows only at its new end because a replay
allocates the oldest reserved name: if an extension could insert a name
among older ones, the replayed run would allocate a different name than
the one the related value mentions (`notes/logrel-dgg.md`, Gap G1).

## Codes

A **code** is syntax that names a relation between left values and
right values.  Codes describe the values of a store name (an entry,
which the world's partners hold) and the relation at which a `∀` clause
instantiates.  The **decoding relation** `Vl ⊑ᴾ⟦ S ⟧ Vr` says which
values the code `S` relates.  It takes a relation `P` for the code's
core; the value relation (below) says which `P` an entry and a `∀`
clause use.  Codes and their decoding are a universe of codes in the
usual Agda sense.  Codes are syntax so that the `∀` clauses can
quantify over them (see "What the relation must handle").

Codes are over a left store `ΔL` and right names `ΔR, ΘR`, with
`α ∈ ΔL` and `β ∈ ΔR, ΘR`:

    Code     S  ::=  lseal α S | K                left layers
    RCode    K  ::=  rseal β K | rtag β K | D     right layers
    Desc     D  ::=  desc(p, env, envR)           the core
    Entry    e  ::=  lseal α S                    a code with a left layer

In the core `desc(p, env, envR)`, `p : Φ ⊢ A ⊑ A′` is a two-context
precision derivation over contexts `Δ` and `Δ′` of its own; `env`
gives each `X ∈ Δ` an entry, and `envR` gives each `Y ∈ Δ′` a type
over `ΔR, ΘR`.  An entry describes the values of one store name.

The left layers come first.  The two sides are checked independently,
so the order between a left layer and a right layer carries no
meaning; it matches the Agda, which keeps the two kinds of layer in
two lists.

**Types.**  A code describes left values of type `leftTy(S)` and right
values of type `rightTy(S)`:

    leftTy(lseal α S)  =  α              rightTy(lseal α S)  =  rightTy(S)
    leftTy(rseal β K)  =  leftTy(K)      rightTy(rseal β K)  =  β
    leftTy(rtag β K)   =  leftTy(K)      rightTy(rtag β K)   =  ★
    leftTy(desc(p, env, envR))   =  A[X := leftTy(env(X))]   (X ∈ Δ)
    rightTy(desc(p, env, envR))  =  A′[Y := envR(Y)]         (Y ∈ Δ′)

**Decoding.**  There is one rule per form of code, named after it:

      Vl ⊑ᴾ⟦ S ⟧ Vr
    ───────────────────────────────────────────── (lseal α)
      Vl ↓ seal α leftTy(S)  ⊑ᴾ⟦ lseal α S ⟧  Vr

      Vl ⊑ᴾ⟦ K ⟧ Vr
    ───────────────────────────────────────────── (rseal β)
      Vl  ⊑ᴾ⟦ rseal β K ⟧  Vr ↓ seal β rightTy(K)

      Vl ⊑ᴾ⟦ K ⟧ Vr    c : C ∼ β
    ───────────────────────────────────────────── (rtag β)
      Vl  ⊑ᴾ⟦ rtag β K ⟧  Vr ⟨ c ! ⟩

      P(D) Vl Vr
    ───────────────────────────────────────────── (core)
      Vl  ⊑ᴾ⟦ D ⟧  Vr

So a proof that a code relates two values has the shape of the code:
one rule per layer, and then `P` at the core.

The representation in each seal is the type of the code under it: the
seal of `lseal α S` hides a value of type `leftTy(S)`, which is the
next left seal's name or the core's left type.  *Why:* a seal records
its representation (`seal α R`), and `conceal-reveal` fires on
`(V ↓ seal α R) ↑ unseal α R′` only if `R = R′`, so the rules check
representations: related sealed values then unseal together.

*Why each form.*

* A code may have several left layers because instantiating at a name
  seals twice.  If `f ⦂∀X.B [α]` runs, `β-Λ` allocates `β := α`, and an
  argument of type `α`, already `W ↓ seal α R`, is sealed again at
  `β`: `(W ↓ seal α R) ↓ seal β α`, described by `lseal β (lseal α K)`.
* Every entry has at least one left layer, so reading an entry always
  removes a seal from the left value; this keeps the relation well
  founded (see "Well-foundedness").  A `∀` clause instantiates at any
  code, with or without a left layer: at `ℕ` it uses
  `desc(ι⊑ι, ∅, ∅)`, whose left type is `ℕ`, and for `f ⦂∀X.B [α]` it
  needs a code `lseal α K`, whose left type is `α`.
* Right layers include injections (`rtag`) because a left-only
  variable bound by a right `gen` reaches the right as
  `(Wr ↓ seal β R′) ⟨ β! ⟩` while the left value is only sealed
  (`notes/logrel-dgg.md`, Gap D2).

**Well-formedness.**  `WF(D)`, for `D = desc(p, env, envR)` and
`p : Φ ⊢ A ⊑ A′`, holds if

* for every `X⊑Y` in `Φ`, the first right layer of `env(X)` is
  `rseal β` with `envR(Y) = β`: a paired variable is sealed on the
  right too, by the name its right type names;
* for every right variable `Y` of `Φ` that nothing pairs (`gonly`),
  `envR(Y) = ★`.

A code `S` is **well formed**, `WF(S)`, if its core is.  It is
**right-star**, `OnlyS(S)`, if moreover its right values have type
`★`: its first right layer is an `rtag`, or it has no right layer and
`A′ = ★`.  Renaming a code renames every name in it.

*Why:* the two conditions of `WF` make every right type of the core a
name or `★` (a paired variable's right type is the name that seals
it), so a conversion at a fresh name passes over the code's right
values unchanged; the conversion lemmas need this.  `OnlyS` is for the
`∀⊑` clause: at `X⊑★` the right side does not instantiate, so `X`'s
right values are values of type `★` (`notes/logrel-dgg.md`, Gaps D1
and D2).

**Examples.**  The four shapes of entry from the charter of
`Desc.agda`, with `D` a core:

    shared name            lseal α (rseal β D)
    left-only name         lseal α D
    after a right inst     lseal α (rseal β₂ (rseal β₁ D))
    after a right gen      lseal α (rtag β (rseal β D))

Below, each is decoded on the values that the programs of Section 6
produce.  An entry's `P` reads the core by the value relation one
stage down (see "Entries" in the value relation), written `𝒱` here;
`⊑` is `⊑ᴾ` with that `P`.

*1. A shared name.*  Both programs are

    (ΛX. λx. x) ⦂∀X.(X⇒X) [ℕ] · 42

The left's `β-Λ` allocates `α := ℕ`, the right's allocates `β := ℕ`,
and `β-reveal-⇒` seals each argument, so inside `λx. x` the left has
`42 ↓ seal α ℕ` and the right has `42 ↓ seal β ℕ`.  With
`D = desc(ι⊑ι, ∅, ∅)`:

      𝒱⟦ ι⊑ι ⟧ 42 42
    ──────────────────────────────────────────────────── (core)
      42  ⊑⟦ D ⟧  42
    ──────────────────────────────────────────────────── (rseal β)
      42  ⊑⟦ rseal β D ⟧  42 ↓ seal β ℕ
    ──────────────────────────────────────────────────── (lseal α)
      42 ↓ seal α ℕ  ⊑⟦ lseal α (rseal β D) ⟧  42 ↓ seal β ℕ

The seals' representations are the types of the codes under them:
`ℕ = rightTy(D)` and `ℕ = leftTy(rseal β D)`.  The code does not
relate `42 ↓ seal α ℕ` to `7 ↓ seal β ℕ` (the core fails), nor to
`42 ↓ seal β′ ℕ` for another name `β′` (the rule `rseal β` needs a
seal at `β`), nor to `42` (no rule removes a right seal that is not
there).

*2. A left-only name.*  The left is the `gen` program of Section 6,

    ((λx. x) ⟨ gen X. (X! ↦ ？X) ⟩) ⦂∀X.(X ⇒ X) [ℕ] · 42

and the right does not instantiate: `(λx. x) · (42 ⟨ ℕ! ⟩)`.  The
left allocates `α := ℕ`, and the right allocates nothing.  Inside
`λx. x` the left has `(42 ↓ seal α ℕ) ⟨ α! ⟩` and the right has
`42 ⟨ ℕ! ⟩`.  The code relates the left's payload to the whole right
value (why the payload: see "Examples: partners" in the value
relation).  With `D = desc(ι⊑★, ∅, ∅)`, and no right layer:

      𝒱⟦ ι⊑★ ⟧ 42 (42 ⟨ ℕ! ⟩)            (by 𝒮⟦ ι⊑★ ⟧)
    ──────────────────────────────────────────────────── (core)
      42  ⊑⟦ D ⟧  42 ⟨ ℕ! ⟩
    ──────────────────────────────────────────────────── (lseal α)
      42 ↓ seal α ℕ  ⊑⟦ lseal α D ⟧  42 ⟨ ℕ! ⟩

*3. A right `inst`.*  The left is the program of example 1, and the
right is the `inst` program of Section 6 with `v = 42 ⟨ ℕ! ⟩`:

    left   (ΛX. λx. x) ⦂∀X.(X⇒X) [ℕ] · 42
    right  ((ΛX. λx. x) ⟨ inst X. (？X ↦ X!) ⟩) · v

The left allocates `α := ℕ`.  The right allocates `β₁ := ★` (`β-inst`)
and then `β₂ := β₁` (`β-Λ`), and inside `λx. x` it has
`v ↓ seal β₁ ★ ↓ seal β₂ β₁`, sealed twice.  With
`D = desc(ι⊑★, ∅, ∅)`, `K₁ = rseal β₁ D`, `K₂ = rseal β₂ K₁` and
`e = lseal α K₂`:

      𝒱⟦ ι⊑★ ⟧ 42 v
    ──────────────────────────────────────────────────── (core)
      42  ⊑⟦ D ⟧  v
    ──────────────────────────────────────────────────── (rseal β₁)
      42  ⊑⟦ K₁ ⟧  v ↓ seal β₁ ★
    ──────────────────────────────────────────────────── (rseal β₂)
      42  ⊑⟦ K₂ ⟧  v ↓ seal β₁ ★ ↓ seal β₂ β₁
    ──────────────────────────────────────────────────── (lseal α)
      42 ↓ seal α ℕ  ⊑⟦ e ⟧  v ↓ seal β₁ ★ ↓ seal β₂ β₁

The representations are `★ = rightTy(D)`, `β₁ = rightTy(K₁)` and
`ℕ = leftTy(K₂)`: each right seal hides a value of the type of the
code under it, so the right value unseals exactly as the right
program will unseal it.

*4. A right `gen`.*  The left is again the program of example 1, and
the right is the `gen` program of example 2.  The right allocates
`β := ℕ`, and inside `λx. x` it has `(42 ↓ seal β ℕ) ⟨ β! ⟩`, sealed
and then injected (`β!` is `(id β)!`, so `c = id β : β ∼ β`).  With
`D = desc(ι⊑ι, ∅, ∅)`, `K₁ = rseal β D`, `K₂ = rtag β K₁` and
`e = lseal α K₂`:

      𝒱⟦ ι⊑ι ⟧ 42 42
    ──────────────────────────────────────────────────── (core)
      42  ⊑⟦ D ⟧  42
    ──────────────────────────────────────────────────── (rseal β)
      42  ⊑⟦ K₁ ⟧  42 ↓ seal β ℕ
    ──────────────────────────────────────────────────── (rtag β)
      42  ⊑⟦ K₂ ⟧  (42 ↓ seal β ℕ) ⟨ β! ⟩
    ──────────────────────────────────────────────────── (lseal α)
      42 ↓ seal α ℕ  ⊑⟦ e ⟧  (42 ↓ seal β ℕ) ⟨ β! ⟩

*5. A core with its own variables.*  A core may have a type that names
other store names, whose values are described by their own entries.
Both programs are

    (ΛY. λg. (ΛX. λx. x) ⦂∀X.(X⇒X) [Y ⇒ Y] · g)
      ⦂∀Y.((Y⇒Y)⇒(Y⇒Y)) [ℕ] · (λz. z)

The outer instantiations allocate `α₁ := ℕ` and `β₁ := ℕ`, described
as in example 1 by `e₁ = lseal α₁ (rseal β₁ desc(ι⊑ι, ∅, ∅))`.  The
outer reveal wraps the argument `λz. z`, giving the left
`gl = (λz. z) ↓ (unseal α₁ ℕ ↦↓ seal α₁ ℕ)` and the right
`gr = (λz. z) ↓ (unseal β₁ ℕ ↦↓ seal β₁ ℕ)`.  The inner
instantiations allocate `α₂ := α₁ ⇒ α₁` and `β₂ := β₁ ⇒ β₁`, so the
arguments of the inner `λx. x` are `gl ↓ seal α₂ (α₁ ⇒ α₁)` and
`gr ↓ seal β₂ (β₁ ⇒ β₁)`, described by

    e₂  =  lseal α₂ (rseal β₂ D₂)
    D₂  =  desc(⇒⊑⇒ X⊑Y X⊑Y, env = {X ↦ e₁}, envR = {Y ↦ β₁})
           for the derivation X⊑Y ⊢ X ⇒ X ⊑ Y ⇒ Y
    leftTy(D₂)  = (X ⇒ X)[X := leftTy(e₁)] = α₁ ⇒ α₁
    rightTy(D₂) = (Y ⇒ Y)[Y := β₁]         = β₁ ⇒ β₁

The code `e₂` is a tree: its layers, then the derivation
`⇒⊑⇒ X⊑Y X⊑Y`, with the entry `e₁` at each variable.  The core is
read by `𝒱`, whose clauses follow the derivation, and `𝒱` reads each
variable by decoding its entry, so the proof that `e₂` relates the two
arguments has the same tree shape.  Each node says what it checks:

    lseal α₂             (lseal α₂)  left:  gl ↓ seal α₂ (α₁ ⇒ α₁)
    └─ rseal β₂          (rseal β₂)  right: gr ↓ seal β₂ (β₁ ⇒ β₁)
       └─ ⇒⊑⇒            𝒱⟦ ⇒⊑⇒ ⟧ gl gr: for related arguments,
          │                 related results
          ├─ X⊑Y ↦ e₁    the arguments, by decoding e₁:
          │  └─ lseal α₁   (lseal α₁)  left:  42 ↓ seal α₁ ℕ
          │     └─ rseal β₁  (rseal β₁)  right: 42 ↓ seal β₁ ℕ
          │        └─ ι⊑ι      (core)  42 and 42
          └─ X⊑Y ↦ e₁    the results, by decoding e₁, as for the
                         arguments

`gl` and `gr` are related: applied to `42 ↓ seal α₁ ℕ`, `gl` unseals
it (`β-conceal-⇒`, `conceal-reveal`), returns `42`, and seals the
result, giving `42 ↓ seal α₁ ℕ`; `gr` does likewise at `β₁`, and `e₁`
relates the two results.  If the right were instead
`(λz. 7) ↓ (unseal β₁ ℕ ↦↓ seal β₁ ℕ)`, it would return
`7 ↓ seal β₁ ℕ`, which `e₁` does not relate to `42 ↓ seal α₁ ℕ`.
`WF(D₂)` holds: the first right layer of `env(X)` is `rseal β₁`, and
`β₁ = envR(Y)`.

**In the Agda.**  The Agda stores a code's layers as two lists,
outermost first, around the core:

    here                          Agda
    lseal α₁ (… (rseal β₁ (… D))) sdesc αs ωs D (SDesc), with
                                    αs = [α₁, …], ωs = [rseal β₁, …]
    lseal α S                     seals α αs ωs D (Entry)
    rseal β, rtag β               the wrappers rseal β, rtag β (Wrap)
    leftTy(S), rightTy(S)         leftTyS, rightTyS (by repL, repR);
                                    entryTy for an entry
    ⊑ᴾ⟦ S ⟧                       peelL then peelR in an entry,
                                    peelSL then peelSR in a relation

* `Wrap` [proof/LR/Desc.agda:56](../proof/LR/Desc.agda)
* `Desc` [proof/LR/Desc.agda:60](../proof/LR/Desc.agda)
* `Entry` [proof/LR/Desc.agda:67](../proof/LR/Desc.agda)
* `leftTy` [proof/LR/Desc.agda:84](../proof/LR/Desc.agda)
* `repL` [proof/LR/Desc.agda:92](../proof/LR/Desc.agda)
* `SDesc` [proof/LR/Desc.agda:145](../proof/LR/Desc.agda)
* `WFDesc` [proof/LR/Desc.agda:181](../proof/LR/Desc.agda)
* `OnlyS` [proof/LR/Desc.agda:202](../proof/LR/Desc.agda)

## Interpretations

A **relation over names**, `R : RelΩ Δ₀ Δ₀′`, for a list `Δ₀` of
left names and a list `Δ₀′` of right names
(`RelΩ` [proof/LR/World.agda:163](../proof/LR/World.agda)), gives for
every stage `k`, world `w`, and injective order-preserving renamings
`τL : Δ₀ → ΔL(w)` and `τR : Δ₀′ → ΔR(w), ΘR(w)`, a relation `R k w τL τR`
between left terms over `ΔL(w)` and right terms over `ΔR(w)`.  The
renamings say where the names that `R` was built over sit in `w`, so
a relation built in one world can be read in a later one.

An **interpretation** `δ` of a correspondence `Φ` over `Δ`, `Δ′` at a
world `w` (`Interp` [proof/LR/Relation.agda:108](../proof/LR/Relation.agda))
has three parts:

    δl(X)      a type over ΔL(w), for each X ∈ Δ
    δr(Y)      a type over ΔR(w), ΘR(w), for each Y ∈ Δ′
    rel(X)     X's relation, for each X ∈ Δ

    VarRel  l  ::=  syn e | sem R     (R : RelΩ ΔL(w) (ΔR(w), ΘR(w)))

`δl(A)` substitutes `δl(X)` for every `X` in `A`, and `δr(B)` likewise.
A `syn` relation is a store variable's entry, read on demand; a `sem` relation
is built by a `∀` clause for its bound variable.

*Why:* `δl` and `δr` give the type annotations of instantiations and
the types at which right arguments are typed; the relation says which
values the variable relates.  There are two kinds of relation because
there are two kinds of variable.  The fundamental lemma closes a term's
type variables with store names, whose values are sealed, so an entry
describes them.  A `∀` clause's bound variable is instantiated at a
type `T` that need not be a name, so its values need not be sealed,
and reading them cannot remove a seal; instead the clause builds a
relation that reads its code only below the clause's stage.

The interpretations used below:

    ∅                     for Φ = ∅
    envI(env, envR)       δl(X) = leftTy(env(X)), δr = envR and
                          rel(X) = syn(env(X)): a core's own
    δ, X⊑Y ↦ (T, T′, l)   extends δl, δr and rel
    δ, X⊑★ ↦ (T, l)       extends δl and rel
    δ, X dead ↦ T         extends δl; the relation is sem ⊤, never read
    δ↑e                   for e : w′ ⊒ w: ρL applied to δl and to each
                          syn relation, and sem R to sem R′ where
                          R′ k w″ τL τR = R k w″ (τL ∘ ρL) τR

## Shapes of values

* A right value `Vr` is **typed at `T` in `w`**, `Typed_w(T, Vr)`, if
  every name in `T` is in `ΔR` and `⟨ ΔR , ΣR , ∅ ⟩ ⊢ Vr ⦂ T`
  (`Typedᴿ` [proof/LR/Relation.agda:205](../proof/LR/Relation.agda)).
  *Why:* the function clause asks for typed right arguments, since the
  fundamental lemma's `λ` case types the substituted body, and the
  cast lemma assumes a typed right value (see `ΣR` above).  Results of
  runs are typed by preservation, so no other clause asks.
* `V` is an **injection at the ground `G`** if `V = W ⟨ c ! ⟩` with
  `c : C ∼ G`, where `G ::= ι | ★⇒★ | ∀★ | α`.
* `injOf(p, Vr)`
  (`injOf` [proof/LR/Relation.agda:240](../proof/LR/Relation.agda)),
  the ground at which a left-only `∀` into `★` says its right value is
  injected, holds if
  - `p = ⇒⊑★ q r` and `Vr` is an injection at `★⇒★`;
  - `p = ∀⊑ q` and `injOf(q, Vr)`;
  - `p = ∀⊑★ q` and `Vr` is an injection at `∀★`;
  - `p` is any other derivation.

  *Why:* the body predicts the ground, and without this the `∀⊑` clause
  into `★` says nothing about the right value.  Example: the left
  `ΛX. λx. x` and the right `$0 ⟨ ℕ! ⟩` at `∀X. X ⇒ X ⊑ ★`.  In `≺`
  at stage 1 the clause would hold, since the left's instantiation
  takes the one counted step whatever the right is.  Yet a right cast
  `？(★ ⇒ ★)` blames while the left is a value.  `injOf` requires the
  right value to be injected at `★⇒★`, as the body `X ⇒ X ⊑ ★`
  predicts (`notes/logrel-dgg.md`, Section 7, F1).

## The value relation 𝒱ᵈₙ⟦ p ⟧ w δ Vl Vr

Directions
(`Dir` [proof/LR/Relation.agda:101](../proof/LR/Relation.agda)):
`d ::= ≺ | ≻`; `≺` counts the left program's steps, `≻` the right
program's.  For `p : Φ ⊢ A ⊑ A′`, an interpretation `δ` of `Φ` at `w`,
a left value `Vl` over `ΔL(w)` and a right value `Vr` over `ΔR(w)`,
`𝒱ᵈₙ⟦ p ⟧ w δ Vl Vr` is defined below, mutually with the clauses at
`★` (`𝒮`), the guarded relations `G` and `Gᵇ`, entries and the
semantic relations (`sem`) (`𝒱`
[proof/LR/Relation.agda:353](../proof/LR/Relation.agda)). A clause leaves
`w` and `δ` implicit when it does not change them, and "everything" and
"nothing" are the full and the empty relation. `ℰᵈₙ⟦ p ⟧` and `ℰᵈₙ[ 𝒲 ]` are
the expression relation (next section).

The clauses for `⇒` read their arguments, and the clauses for `∀`
instantiate, in every future: they quantify over an extension
`e : w′ ⊒ w` and a stage `n′ ≤ n`, and a `∀` clause also over a code
`S` over `w′`, at whose types it instantiates.  In them,

    δ′ = δ↑e      Vl′ = ρL(Vl)      T = leftTy(S)      T′ = rightTy(S)

Where a clause asks that a right type name only names of `ΔR(w′)`, it
holds vacuously for the `S` where that fails.  *Why:* such an
instantiation names a reserved name, which the right program has not
allocated yet, so it cannot be one the right program performs.

**In both directions:**

    𝒱ᵈₙ⟦ ι⊑ι ⟧ Vl Vr  iff  Vl = Vr = $κ for some κ

    𝒱ᵈₙ⟦ X⊑Y ⟧ Vl Vr and 𝒱ᵈₙ⟦ X⊑★ ⟧ Vl Vr  iff
        entryᵈₙ(e) Vl Vr           if rel(X) = syn e
        R n w id id Vl Vr          if rel(X) = sem R

    𝒱ᵈₙ⟦ ⇒⊑⇒ p q ⟧ Vl Vr, for p : Φ ⊢ A ⊑ A′ and q : Φ ⊢ B ⊑ B′,  iff
      for all e, n′, and values Wl, Wr with 𝒱ᵈₙ′⟦ p ⟧ w′ δ′ Wl Wr and
      Typed_w′(δr(A′), Wr),
        ℰᵈₙ′⟦ q ⟧ w′ δ′ (Vl′ · Wl) (Vr · Wr)

    𝒱ᵈₙ⟦ ∀⊑∀ p ⟧ Vl Vr, for p : Φ, X⊑Y ⊢ A ⊑ B,  iff  for all e, n′,
      and S with WF(S), if T′ and ∀Y. δr(B) name only names of ΔR(w′),
        ℰᵈₙ′⟦ p ⟧ w′ (δ′, X⊑Y ↦ (T, T′, sem(relBelowSᵈₙ′(S))))
          (Vl′ ⦂∀X.δl′(A) [T])  (Vr ⦂∀Y.δr(B) [T′])

    𝒱ᵈₙ⟦ ∀⊑ p ⟧ Vl Vr, for p : Φ, X⊑★ ⊢ A ⊑ B and d = ≺ or B ≠ ★,
      iff  if B = ★ then injOf(p, Vr), and
      for all e, n′, and S with OnlyS(S),
        ℰᵈₙ′⟦ p ⟧ w′ (δ′, X⊑★ ↦ (T, sem(onlyRelSᵈₙ′(S))))
          (Vl′ ⦂∀X.δl′(A) [T])  Vr

    𝒱ᵈₙ⟦ bot-elim ⟧ = 𝒱ᵈₙ⟦ bot⊑★ ⟧ = nothing

**At `★`.**  The other rules have right type `★`.  `≺` reads them by
the clauses `𝒮`, and `≻` through the guard, as it does `∀⊑` into `★`:

    𝒱≺ₙ⟦ p ⟧ = 𝒮≺ₙ⟦ p ⟧      𝒱≻ₙ⟦ p ⟧ = Gₙ⟦ p ⟧
        for p = ★⊑★, ι⊑★, ⇒⊑★ q r, ∀⊑★ q
    𝒱≻ₙ⟦ ∀⊑ q ⟧ = Gₙ⟦ ∀⊑ q ⟧                   into ★

The clauses at `★`:

    𝒮ᵈₙ⟦ ★⊑★ ⟧ Vl Vr  iff  Vl = W ⟨ c ! ⟩ is an injection at G, and
      G = α:    if partner(α) = (β, e): Vr = Wr ⟨ c′ ! ⟩ is an injection at
                β and entryᵈₙ(e) W Wr;
                if partner(α) = (none, e): entryᵈₙ(e) W Vr
      G = ι:    Vr = W ⟨ c′ ! ⟩ is an injection at ι and W = $κ
      G = ★⇒★:  n = 0, or n = k + 1 and 𝒮ᵈₖ⟦ ⇒⊑★ ★⊑★ ★⊑★ ⟧ ∅ W Vr
      G = ∀★:   n = 0, or n = k + 1 and 𝒮ᵈₖ⟦ ∀⊑★ ★⊑★ ⟧ ∅ W Vr

    𝒮ᵈₙ⟦ ι⊑★ ⟧ Vl Vr  iff  Vl = $κ and Vr = $κ ⟨ c ! ⟩ is an injection
                           at ι, for some κ

    𝒮ᵈₙ⟦ ⇒⊑★ p q ⟧ Vl Vr  iff  Vr = Wr ⟨ c ! ⟩ is an injection at ★⇒★
                               and 𝒱ᵈₙ⟦ ⇒⊑⇒ p q ⟧ Vl Wr

    𝒮ᵈₙ⟦ ∀⊑★ p ⟧ Vl Vr, for p : Φ, X dead ⊢ A ⊑ ★,  iff
      Vr = Wr ⟨ c ! ⟩ is an injection at ∀★, and for all e, n′, and S
      with WF(S), if T′ names only names of ΔR(w′),
        ℰᵈₙ′⟦ p ⟧ w′ (δ′, X dead ↦ T)
          (Vl′ ⦂∀X.δl′(A) [T])  (Wr ⦂∀X.★ [T′])

In `𝒮ᵈₙ⟦ ⇒⊑★ p q ⟧`, `⇒⊑⇒ p q` relates `A ⇒ B` to `★ ⇒ ★`.  The
`∀⊑★` clause instantiates both sides at `S`'s two types, as `∀⊑∀`
does.  The two payloads of `★` are these two clauses at `★⊑★`, one
stage down and at the empty interpretation: an injected function is
read as a function at `★ ⇒ ★ ⊑ ★`, and an injected `∀` as a `∀` at
`∀X. ★ ⊑ ★`.
*Why the left ground decides `★⊑★`:* where it is a name, its partner
says what the right holds, which need not be injected at a name at all
(a left-only name has a partner `(none, e)`); at the other grounds the
right must be injected at the left's ground.

**The guard.**  In `≻` the left's steps are not counted, and left-only
operations (a projection `？α`, a reveal, an instantiation) happen at
precisions whose right type is `★`.  The guarded relation `G`
(`G` [proof/LR/Relation.agda:389](../proof/LR/Relation.agda)) reads
stage `k` at stage `k + 1`, or stage `k + 1` on a smaller left term:

    G₀⟦ p ⟧            =  everything
    Gₖ₊₁⟦ ★⊑★ ⟧        =  𝒮≻ₖ₊₁⟦ ★⊑★ ⟧    (its payloads drop a stage)
    Gₖ₊₁⟦ ι⊑★ ⟧        =  𝒮≻ₖ₊₁⟦ ι⊑★ ⟧
    Gₖ₊₁⟦ X⊑★ ⟧        =  𝒱≻ₖ₊₁⟦ X⊑★ ⟧    (the relation)
    Gₖ₊₁⟦ p ⟧          =  𝒮≻ₖ⟦ p ⟧         for p = ⇒⊑★ q r, ∀⊑★ q
    Gₖ₊₁⟦ bot⊑★ ⟧      =  nothing
    Gₖ₊₁⟦ p ⟧          =  𝒱≻ₖ⟦ p ⟧         for every other p, except
                                            ∀⊑ into ★:

    Gₖ₊₁⟦ ∀⊑ p ⟧ Vl Vr, for p : Φ, X⊑★ ⊢ A ⊑ ★,  iff  injOf(p, Vr),
      and for all e, n′ ≤ k + 1, and S with OnlyS(S),
        ℰ≻ₙ′[ Gᵇ⟦ p ⟧ (δ′, X⊑★ ↦ (T, sem(onlyRelS≻ₙ′₋₁(S)))) ]
          (Vl′ ⦂∀X.δl′(A) [T])  Vr

The last clause is the guarded `∀⊑` clause: its body is read by `Gᵇ`
at stage `n′`, and the new variable's relation one stage down
(`n′ − 1`).  *Why not one stage down, as the other rules into `★`:*
the body, say `X ⇒ X ⊑ ★`, is itself read through the guard, so the
stage would drop twice for one guard, and the fundamental lemma's `•⊑`
case at `B = ★` fails (`notes/logrel-dgg.md`, Section 7, F2).
`Gᵇ` (`Gᵇ` [proof/LR/Relation.agda:407](../proof/LR/Relation.agda))
is `G` at a body of a left-only `∀` into `★`.  A body is not a
variable and its bound variable occurs in it, so `★⊑★`, `ι⊑★`, `X⊑★`
and `bot⊑★` are not bodies.  *Why a separate `Gᵇ`:* at one stage
`Gᵇ` calls itself only on a smaller body, which the termination checker
accepts; reading the body by `G` or `𝒱` allows a cycle at one stage
through a relation (F2).

    Gᵇ₀⟦ p ⟧           =  everything
    Gᵇₖ₊₁⟦ p ⟧         =  Gₖ₊₁⟦ p ⟧        for p = ⇒⊑★ q r, ∀⊑ q, ∀⊑★ q
    Gᵇₖ₊₁⟦ p ⟧         =  nothing          for p = ★⊑★, ι⊑★, X⊑★, bot⊑★

**Entries.**  An entry is decoded by the rules for `⊑ᴾ⟦ S ⟧` (see
"Codes"), with
the core read one stage down (mode `later`), or, in `≻` with no right
layer, by `G` at the entry's own stage `n` (mode `guarded`):

    entryᵈₙ(e) Vl Vr  iff  Vl ⊑ᴾ⟦ e ⟧ Vr,  with P = contentsᵈₙ,ₘ,
        where m = guarded if d = ≻ and e has no right layer,
        and m = later otherwise

    contentsᵈ₀,later(D)         =    everything
    contentsᵈₖ₊₁,later(D)       =    𝒱ᵈₖ⟦ p ⟧ (envI(env, envR))
    contentsᵈₙ,guarded(D)       =    Gₙ⟦ p ⟧ (envI(env, envR))
        for D = desc(p, env, envR)

*Why two modes:* the step that pays for dropping a stage must be
counted.  In `≺` the left's unseal is counted; in `≻` a right layer
is removed by a counted right step (`conceal-reveal` or `tag-untag`).
In `≻` with no right layer (a left-only variable) only the left
moves, uncounted, so the contents are read at the entry's own stage,
by `G`; this is well founded because the left value lost a seal.

**Examples: partners.**  The `★⊑★` clause reads a left value injected
at a name `α` by `partner(α)` (the case `G = α`).  The examples use
the programs and entries of examples 1 and 2 in "Codes".

*A shared name.*  If the body of example 1 also injects `x` into `★`,
the two results are `(42 ↓ seal α ℕ) ⟨ α! ⟩` and
`(42 ↓ seal β ℕ) ⟨ β! ⟩`, in the world

    w  =  ⟨ [α] , [β] , [] , (β := ℕ) , partner(α) = (β, e) ⟩
    e  =  lseal α (rseal β desc(ι⊑ι, ∅, ∅))

They are related at `★⊑★`: the left ground is `α`, and
`partner(α) = (β, e)` asks the right to be injected at `β` and the
two payloads to be related by `e`, which holds by the derivation of
example 1.  With `partner(α) = (β′, e)` instead, these two values are
unrelated, since the right is not injected at `β′`.  This is what goes
wrong in the attempted proof of "Replay" above: the clause's world
gives `α₂` the partner `β₃`, while the program's value is injected at
`β₂`.

*A left-only name.*  In example 2 the left has
`(42 ↓ seal α ℕ) ⟨ α! ⟩` and the right has `42 ⟨ ℕ! ⟩`, in the world

    w  =  ⟨ [α] , [] , [] , ∅ , partner(α) = (none, e) ⟩
    e  =  lseal α desc(ι⊑★, ∅, ∅)

The left ground is `α` and its partner is `(none, e)`, so `e` relates
the left's payload `42 ↓ seal α ℕ` to the whole right value
`42 ⟨ ℕ! ⟩`, by the derivation of example 2.

**Semantic relations (`sem`).**  A `∀` clause gives its bound variable a `sem`
relation, built from the code `S` it instantiates at and defined only
below the instantiation stage `n′`.  At stage `k`, world `w″` and
renamings `τL`, `τR`, write `τ(S)` for `S` renamed, and for a core
`D = desc(p, env, envR)` write `δ_D = envI(env, envR)`:

    relBelowᵈₙ′ k w″ D        =  𝒱ᵈₖ⟦ p ⟧ w″ δ_D  if k < n′,
                                  nothing otherwise
    relGₙ′ k w″ D             =  Gₖ⟦ p ⟧ w″ δ_D   if k ≤ n′,
                                  nothing otherwise
    laterΩ(R) 0 w″ τL τR       =  everything
    laterΩ(R) (k+1) w″ τL τR   =  R k w″ τL τR

*Why below `n′`:* in the counted direction the instantiation takes a
counted step before the body's values are compared, so the relation is
read only below `n′`.  It is empty above `n′`, not full, so that the
relation stays downward closed in the stage.

The relations decode the layers of `τ(S)` by the rules for `⊑ᴾ⟦ S ⟧`, and
read the core as follows.  A paired variable's relation reads the core
below `n′`.  A left-only variable's relation does too in `≺`; in `≻` it
reads the core by `G` up to `n′` if `S` has no right layer, and one
stage down if it has one, for the reasons of the two modes of an
entry:

    relBelowSᵈₙ′(S) k w″ τL τR  iff  ⊑ᴾ⟦ τ(S) ⟧,
        with P = relBelowᵈₙ′ k w″
    onlyRelSᵈₙ′(S) k w″ τL τR   iff  ⊑ᴾ⟦ τ(S) ⟧,  with
        P = relBelow≺ₙ′ k w″           if d = ≺
        P = relGₙ′ k w″                if d = ≻, S has no right layer
        P = laterΩ(relBelow≻ₙ′) k w″   if d = ≻, S has a right layer

**Well-foundedness.**  `𝒱` recurses on `p` at one stage.  Every entry
has a left seal, so it is read one stage down (`later`), or by `G` at
the entry's own stage after peeling a seal (`guarded`).  `G` reads its
own stage only through partners and entries, which peel the left term,
or through the guarded `∀⊑` clause, whose body `Gᵇ` reads its own stage
only at a smaller body and whose relation is bounded one stage down; every
other call drops the stage.  The semantic relations (`sem`) recurse on the
bound `n′`.

In the Agda the clauses above are split into the functions below:
the `⇒⊑⇒` clause is `funRel`, the `∀⊑∀` clause `allPair`, the `∀⊑`
clause `allOnly` (guarded, `allOnlyG`), the clauses at `★` are `star`
(with `starGround` for the cases on `G`, `tagRel` for `G = α`, and
`baseInj`), `funStar` and `allDeadStar` (with `allDead`), and a relation is
read by `varRel`.  The signatures use `Rel w`, a relation between left
terms over `ΔL(w)` and right terms over `ΘR(w)`, and `IRel Δ Δ′`, such
a relation at every world `w` and interpretation at `w`.
Decoding `⊑ᴾ⟦ S ⟧` is `peelL` then `peelR` in an entry, and `peelSL`
then `peelSR` in a relation.

* `peelSL` [proof/LR/Relation.agda:250](../proof/LR/Relation.agda)
* `peelSR` [proof/LR/Relation.agda:264](../proof/LR/Relation.agda)
* `varRel` [proof/LR/Relation.agda:429](../proof/LR/Relation.agda)
* `entry` [proof/LR/Relation.agda:434](../proof/LR/Relation.agda)
* `peelL` [proof/LR/Relation.agda:439](../proof/LR/Relation.agda)
* `peelR` [proof/LR/Relation.agda:446](../proof/LR/Relation.agda)
* `contents` [proof/LR/Relation.agda:452](../proof/LR/Relation.agda)
* `star` [proof/LR/Relation.agda:460](../proof/LR/Relation.agda)
* `starGround` [proof/LR/Relation.agda:464](../proof/LR/Relation.agda)
* `tagRel` [proof/LR/Relation.agda:474](../proof/LR/Relation.agda)
* `funRel` [proof/LR/Relation.agda:482](../proof/LR/Relation.agda)
* `funStar` [proof/LR/Relation.agda:492](../proof/LR/Relation.agda)
* `relBelow` [proof/LR/Relation.agda:498](../proof/LR/Relation.agda)
* `relG` [proof/LR/Relation.agda:510](../proof/LR/Relation.agda)
* `onlyRel` [proof/LR/Relation.agda:521](../proof/LR/Relation.agda)
* `relBelowS` [proof/LR/Relation.agda:529](../proof/LR/Relation.agda)
* `allPair` [proof/LR/Relation.agda:537](../proof/LR/Relation.agda)
* `onlyRelS` [proof/LR/Relation.agda:554](../proof/LR/Relation.agda)
* `allOnly` [proof/LR/Relation.agda:563](../proof/LR/Relation.agda)
* `allOnlyG` [proof/LR/Relation.agda:578](../proof/LR/Relation.agda)
* `allDead` [proof/LR/Relation.agda:597](../proof/LR/Relation.agda)
* `allDeadStar` [proof/LR/Relation.agda:608](../proof/LR/Relation.agda)

## The expression relation

Counted reduction `M —→ᵏ[ χs ] N`
(`_—→^_[_]_` [proof/LR/Steps.agda:42](../proof/LR/Steps.agda)) is
exactly `k` steps of `—→[ χ ]`, each counted, pure or store-changing.

The expression relation is generic in a value relation `𝒲` that gives,
for every stage `n′ ≤ n` and extension `e : w′ ⊒ w`, a relation
`𝒲ₙ′(e)` between left terms over `ΔL(w′)` and right terms over
`ΔR(w′)` (`VRel`).  `ℰᵈₙ[ 𝒲 ] w Ml Mr`
(`ℰᵍ` [proof/LR/Relation.agda:291](../proof/LR/Relation.agda)) holds
if one of these holds:

    in ≺:
      (out)     Ml —→ⁿ[ χs ] N for some χs and N;
      (blame)   Ml —→ᵏ[ χs ] blame for some k < n;
      (values)  Ml —→ᵏ[ χsL ] Vl and Mr —↠[ χsR ] Vr, where Vl, Vr
                are values, k + n′ = n, and Arrive(𝒲ₙ′, χsL, χsR, Vl, Vr).

    in ≻:
      (out)     Mr —→ⁿ[ χs ] N for some χs and N;
      (blame)   Ml —↠[ χs ] blame;
      (values)  Ml —↠[ χsL ] Vl and Mr —→ᵏ[ χsR ] Vr, where Vl, Vr
                are values, k + n′ = n, and Arrive(𝒲ₙ′, χsL, χsR, Vl, Vr).

A right `blame` is never allowed unless the left also blames.

`Arrive(𝒲ₙ′, χsL, χsR, Vl, Vr)`
(`Arrive` [proof/LR/Relation.agda:280](../proof/LR/Relation.agda))
holds if `𝒲ₙ′(e) Vl Vr` for some extension `e : w′ ⊒ w` into a world
`w′` over the two final stores, namely:

* `ΔL(w′)` is `ΔL(w)` followed by the names that `χsL` allocates, and
  `ρL` is the inclusion;
* `ΔR(w′)` is `ΔR(w)` followed by the names that `χsR` allocates, and
  `ΣR(w′)` is `ΣR(w)` with the bindings of `χsR` added;
* `χsR` allocates the reserved names of `w` first, oldest first, and
  then new names; `ΘR(w′)` is the rest of `ΘR(w)`, the names that
  `χsR` did not allocate
  (`Steps` [proof/LR/World.agda:79](../proof/LR/World.agda));
* `partner(w′)` agrees with `partner(w)` on the names of `ΔL(w)`, and
  gives the new left names any partners (they are existentially
  chosen).

*Why:* the right's allocations are fixed by the world, so the relation
can never identify two right names.  The new left names' partners
are chosen by whoever proves `ℰ`: a left `gen` instantiated at `C`
allocates `α` and injects its argument values at `α`, and the proof
sets `partner(α)` to say what those values are related to.

The expression relation at a derivation reads `𝒱` in each future:

    ℰᵈₙ⟦ p ⟧ w δ  =  ℰᵈₙ[ 𝒲 ] w,   where 𝒲ₙ′(e) = 𝒱ᵈₙ′⟦ p ⟧ w′ (δ↑e)

(`ℰ` [proof/LR/Relation.agda:617](../proof/LR/Relation.agda)).  The
cast lemma and the fundamental lemma's environments also ask for the
right value to be typed (see `Typed` above for why):

    𝒱ᵀᵈₙ⟦ p ⟧ w δ Vl Vr  iff  Typed_w(δr(A′), Vr) and 𝒱ᵈₙ⟦ p ⟧ w δ Vl Vr

(`𝒱ᵀ` [proof/LR/Relation.agda:627](../proof/LR/Relation.agda)).

## The fundamental lemma

The semantic judgment `Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ p`
(`_∣_⊨_⊑_⦂_⊑_∶_` [proof/LR/Semantic.agda:112](../proof/LR/Semantic.agda)) says:
the right term is typed, and for every direction, stage `n`, world `w`,
embeddings `ηL`, `ηR` of the term's type variables into the stores,
interpretation `δ` satisfying `FundI`, and closing substitutions related by `𝒢`,

    ℰᵈₙ⟦ p ⟧ w δ (close ηL σL M) (close ηR σR M′).

`FundI` (`FundI` [proof/LR/Semantic.agda:63](../proof/LR/Semantic.agda)) fixes
the fundamental lemma's interpretations: every type variable is a store
variable, every relation a syntactic entry, a paired variable's store variable
has its right variable as partner, a left-only one has none. `𝒢`
(`𝒢` [proof/LR/Semantic.agda:89](../proof/LR/Semantic.agda)) relates the
substitutions pointwise, right values typed.

    Theorem (fundamental).
      If Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p then Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ p.

`fundamental` [proof/LR/Fundamental.agda:21](../proof/LR/Fundamental.agda), one
compatibility lemma per rule: `compat-x`, `compat-κ`, `compat-ƛ`, `compat-·`,
`compat-⊕`, `compat-Λ⊑Λ`, `compat-Λ⊑`, `compat-•⊑•`, `compat-•⊑`, `compat-⟨⟩`,
`compat-⊑⟨⟩`. The hardest are:

* `compat-Λ⊑` [proof/LR/CompatLamOnly.agda:541](../proof/LR/CompatLamOnly.agda):
  a left-only `Λ`.
* `compat-•⊑` [proof/LR/CompatTyApp.agda:423](../proof/LR/CompatTyApp.agda): a
  left-only type application, via the substitution lemma
  (`𝒱-tyapp` [proof/LR/SubstLemma.agda:1160](../proof/LR/SubstLemma.agda) for
  `•⊑•`).
* `compat-⟨⟩`, via the cast lemma.

Supporting lemmas: Kripke monotonicity and downward closure
(`proof/LR/Monotone.agda`), the bind lemma
(`ℰ-bind` [proof/LR/Expression.agda:478](../proof/LR/Expression.agda)), backward
reduction
(`ℰ-anti-≺` [proof/LR/Expression.agda:140](../proof/LR/Expression.agda) and
`ℰ-anti-≻`), uniqueness of two-context derivations
(`proof/LR/PrecisionUnique.agda`).

## The cast lemma

`CastLemma` [proof/LR/CastLemma.agda:727](../proof/LR/CastLemma.agda): for eager
casts `c : ν ⊢ C ∼ A` and `c′ : ν′ ⊢ C′ ∼ A′`, derivations `p : C ⊑ C′` and
`r : A ⊑ A′`, and hypotheses `h` about the interpretation
(`CastHyp` [proof/LR/CastLemma.agda:248](../proof/LR/CastLemma.agda)),

    if Vl, Vr are values and 𝒱ᵈₙ⟦ p ⟧ Vl Vr (Vr typed) then
       ℰᵈₙ⟦ r ⟧ (Vl ⟨ c closed by δl ⟩) (Vr ⟨ c′ closed by the right ⟩).

It is proved by well-founded recursion on `castSize c + castSize c′`
(`castLemma` [proof/LR/CastInduction.agda:799](../proof/LR/CastInduction.agda)),
dispatching on the left cast's head
(`step` [proof/LR/CastInduction.agda:780](../proof/LR/CastInduction.agda)) and
then on the right's:

* `id`: from the variables' hypotheses (`rowId`).
* `↦` against `↦`, `c′ !`, `？ c′`: both `β-⇒`, or the right's
  `ground` / `expand` step first (`case↦↦`, `case↦!`, `case↦？`).
* `∀ᶜ` against `∀ᶜ` (`caseAllPair`, `caseAllOnly`), `inst` (case 6,
  `case6R` [proof/LR/Case6.agda:933](../proof/LR/Case6.agda); and `∀instOnly` by
  closing the right's `inst` at `★` first, below), `gen` (case 7,
  `case7` [proof/LR/Case7.agda:1329](../proof/LR/Case7.agda)), `↦`, `c′ !`,
  `？ c′`.
* `!` against `!` (`case!!`); `？` against `？` (`case？？`).
* `inst` against `inst`
  (`caseInstInst` [proof/LR/CaseInstInst.agda:502](../proof/LR/CaseInstInst.agda):
  both allocate `★`, the pair clause, the pair reveal, the hypothesis at the
  bodies closed at `★`), or a left-only `inst` against a moving right cast (case
  4, `caseInstOnly`).
* `gen` against `gen`
  (`caseGenGen` [proof/LR/CaseGenGen.agda:825](../proof/LR/CaseGenGen.agda),
  case 1), `gen` against a right value cast or `inst` (case 5, `CaseGen`), and
  `genInstPair`.
* `bot-elim` (empty: no closed value of `∀X.X`) and `bot-intro` (the
  left blames).
* Many rows are impossible by the shapes of precision
  (`proof/LR/Positions.agda`).

The two rows that blocked longest, left `∀ᶜ` or `gen` against a right
`inst` into `∀⊑∀`, are closed by one lemma ([outer-replay.md](outer-replay.md)):
close the right's `inst` at `★` first (`closeQ`, which turns the
paired variable into a left-only one), then apply the induction
hypothesis at the closed right cast; the replay of the right's run
sits inside a value-level lemma `V6`.

* `closeQ` [proof/LR/CaseBClose.agda:102](../proof/LR/CaseBClose.agda)
* `V6` [proof/LR/CaseBClose.agda:142](../proof/LR/CaseBClose.agda)

The rows were found to be reachable by compiled programs
([cast-reachability.md](cast-reachability.md)); for example the right cast
`inst Y. gen Z. ((Z!) ↦ (？Y ↦ Y!))` arises from
`(λf:∀Z. Z ⇒ ★ ⇒ ★. f[ℕ] 3 true) (h ∀Y. ★ ⇒ Y ⇒ Y)`. The right cast alone (rule
`⊑⟨⟩`) needs only `？(id ★ ↦ id ★)`
(`castLemmaR` [proof/LR/CastLemmaR.agda:34](../proof/LR/CastLemmaR.agda)); the
left cast alone is
`castLemmaL` [proof/LR/CastInductionL.agda:176](../proof/LR/CastInductionL.agda).

## The conversion lemmas

A reveal turns values related with `X` read as a store variable into
values related with `X` read as its representation; a conceal goes
back (`RevC` [proof/LR/ConvMain.agda:781](../proof/LR/ConvMain.agda)):

    if 𝒱ᵈₖ⟦ p ⟧ δs Vl Vr then
       ℰᵈₖ⟦ p ⟧ δt (Vl ↑ A⟪α↑R⟫) (the right's reveal of Vr)

by induction on `p`
(`revC` [proof/LR/ConvMain.agda:900](../proof/LR/ConvMain.agda),
`conC` [proof/LR/ConvMain.agda:950](../proof/LR/ConvMain.agda)); at `★` the
right is not converted (`rev★`, `con★`). The converted variable can be paired,
left-only, dead, or none (a store variable no variable of `Φ` stands for).
Because generated conversions leave identity proxies where the variable does not
occur, every other relation must be closed under such conversions; this closure
(the "oracle", `Oracle`
[proof/LR/ConvLemma.agda:369](../proof/LR/ConvLemma.agda), established at every
bound by `oracle-all`
[proof/LR/ConvClose.agda:2132](../proof/LR/ConvClose.agda)) and the lemma are
proved together by induction on the stage bound. The identity-cast lemma
(`identityCast` [proof/LR/IdentityCast.agda:860](../proof/LR/IdentityCast.agda))
says `refl∼ T` is related to the identity.

## From the fundamental lemma to the guarantee

* `closedℰ` [proof/LR/Guarantee.agda:62](../proof/LR/Guarantee.agda): at
  `Φ = []`, the initial world and the empty interpretation, related closed
  programs are in `ℰᵈₙ` for both directions and every `n`.
* Adequacy (`adequacy` [proof/LR/Adequacy.agda:383](../proof/LR/Adequacy.agda)),
  by determinism: if `ℰᵈₙ` relates two closed programs at the initial
  world for both directions and every `n`, then they are related by
  `⊑ᵒᵇˢ`.  If the left reaches `V` in `k` steps,
  `ℰ≺ (k + n + 1)` can only be its third disjunct, so the right reaches a value
  related at stage `n`
  (`rightOf` [proof/LR/Adequacy.agda:223](../proof/LR/Adequacy.agda));
  `leftOf` is the mirror in `≻`, where the left may blame. Divergence (parts 2
  and 4) is the contrapositive of convergence on the other side.
* The observation at a base type is read off `𝒱` at stage 0: at
  `ι⊑ι` both values are `$κ`, at `ι⊑★` (in `≺`) the right value is
  `$κ ⟨ ι! ⟩`, and into a base type only `ι⊑ι` applies.


# 11. Parametricity

Design note: [parametricity.md](parametricity.md).

## Free theorems

"Returns" means "if the run reaches a value"; blame and divergence are
allowed.  Each result is exact at base types and `★` (the `-atom`
variants) and up to identity wrappers elsewhere (`IdWrap`, defined
under "Interpretations, identity wrappers, closure" below).  Every
theorem takes `res : Resizing`.

* `∀X. X ⇒ X`: if `f [A] V` returns `W`, then `W` is `V` up to identity wrappers
  (`free-id` [Parametricity.agda:52](../Parametricity.agda)); exactly `V` at an
  atomic `A` (`free-id-atom` [Parametricity.agda:60](../Parametricity.agda));
  also for compiled source programs
  (`free-id-compileᴱ` [Parametricity.agda:68](../Parametricity.agda)).
* `∀X. X ⇒ X ⇒ X`: `f [A] a b` returns `a` or `b`
  (`free-choice` [FreeTheorems.agda:81](../FreeTheorems.agda)). Example:
  `sel [ℕ] 1 2` returns `1`
  (`runSel-term` [ParametricityExamples.agda:183](../ParametricityExamples.agda)).
  Relationally, for any `P` with `P a a′` and `P b b′`, the result at `A′` is
  related by `P`
  (`free-choice-rel` [FreeTheorems.agda:53](../FreeTheorems.agda)). Example:
  with `P = {(1, true), (2, false)}`, `sel [𝔹] true false` returns `true`
  (`resultSel𝔹` [ParametricityExamples.agda:212](../ParametricityExamples.agda)).
* `∀X. ∀Y. X ⇒ Y ⇒ X`: `f [A] [B] a b` returns `a`
  (`free-k` [FreeTheorems.agda:129](../FreeTheorems.agda)). Example:
  `k2 [ℕ ⇒ ℕ] [𝔹] g true` returns `g` in two identity conversions
  (`runK-term` [ParametricityExamples.agda:237](../ParametricityExamples.agda)).
* `∀X. X ⇒ ι`: `f [A] a` and `f [A′] a′` return the same constant
  (`free-const` [FreeTheorems.agda:152](../FreeTheorems.agda)). Example:
  `konst [ℕ] 3` returns `true`, so `konst [ℕ ⇒ ℕ] g` returns `true`
  (`runKonst-term` [ParametricityExamples.agda:261](../ParametricityExamples.agda)).
* `∀X. X`: `f [A]` never returns a value
  (`free-empty` [FreeTheorems.agda:167](../FreeTheorems.agda)). Example:
  `(ΛX. 0 ⟨ ℕ! ⟩) ⟨ bot-intro ⟩ [ℕ]` blames
  (`bottom-blames` [ParametricityExamples.agda:290](../ParametricityExamples.agda)).
* `∀X. (X ⇒ X) ⇒ X ⇒ X`: `f [A] (λx. x) z` returns `z`
  (`free-iter-id` [FreeTheorems.agda:197](../FreeTheorems.agda)). Example:
  `twice [ℕ] (λx. x) 3` returns `3`
  (`resultTwice` [ParametricityExamples.agda:315](../ParametricityExamples.agda)).

Not stated: "`f` returns" (e.g. `ΛX. λx. λy. blame : ∀X. X ⇒ X ⇒ X`
blames at every instance), and iteration with an arbitrary step
function `s` (it would need `s` related to itself at `X ⇒ X`, a
hypothesis about the internal relation; only the identity is proved
related, `idRel`).

## The fundamental theorem

    Theorem (parametricity).  If ⟨ 0 , ∅ , ∅ ⟩ ⊢ M ⦂ A then for every
      stage k, ℰ k ∅ʷ ∅ᴵ A M M.

    Theorem (parametricity-compileᴱ).  If 0 ∣ [] ⊢ M ⦂ A then for
      every k, ℰ k ∅ʷ ∅ᴵ A (compileᴱ M⊢) (compileᴱ M⊢).

* `parametricity` [Parametricity.agda:41](../Parametricity.agda)
* `parametricity-compileᴱ` [Parametricity.agda:46](../Parametricity.agda)
* The open form:
  `fundamental` [proof/Param/Fundamental.agda:42](../proof/Param/Fundamental.agda),
  for terms typed in a source-shaped store (`liftsᵗ Δ`: every type variable
  bound by an enclosing `ΛX`), conclusion `Sem Γ M A`
  (`Sem` [proof/Param/Compat.agda:146](../proof/Param/Compat.agda)): for every
  stage, world, pair of embeddings of the term's type variables as name pairs
  that are paired in the world
  (`Paired` [proof/Param/Compat.agda:122](../proof/Param/Compat.agda)), and
  related closing substitutions, the two closings are in `ℰ`.

## Resizing, and why it is a hypothesis

    record Resizing : Set₂ where
      resize : Prop₁ → Prop
      up     : P → resize P
      down   : resize P → P

`Resizing` [Resizing.agda:22](../Resizing.agda). The `∀` clause quantifies over
worlds (in `Set₁`) and over relations, so it lands in `Prop₁`; `resize` brings
it back to `Prop`. Resizing is used at four places only: the `⇒` and `∀`
clauses, the value case of `ℰ` (an existential world), and `Sealed` (an
existential relation). Only `Prop₁` is resized into `Prop`; `Set₁` is never
resized into `Set`.

Soundness ([parametricity.md](parametricity.md), Section 3,
"Soundness of the hypothesis"): in the set-theoretic model with
excluded middle, every proposition denotes `∅` or `{•}`, so `resize P`
can denote `P` and `up`, `down` are identities.  This is propositional
resizing (HoTT Book, Axiom 3.5.5, consistent and implied by excluded
middle); Gilbert, Cockx, Sozeau and Tabareau (POPL 2019, Section 4.2)
justify an impredicative strict `Prop` as resizing is justified
here; Werner, Miquel and
Werner, Barras, and Carneiro give set-theoretic models of
impredicative proof-irrelevant `Prop`.  It is not provable (Uemura
gives a model where it fails), hence a hypothesis.  No paper gives a
model of exactly Agda 2.8.0 with `--safe --prop`.

## Worlds: stratified, with name pairs

A world (`WorldOf` [ParamWorld.agda:119](../ParamWorld.agda)) at store sizes
`m`, `n` is a list of pairs `⟪ ℓL , ℓR , r ⟫` of names, given by level (position
from the oldest, which allocation never changes), each with a relation, and two
invariants: the pairs form a partial bijection (`wf`) and name existing
variables (`bnd`). So allocation leaves the pairs alone (`allocL`, `allocR`),
and the next allocated names are in no pair (`fresh-new`); `pairW` links two
names.

The relations are stratified by stage
(`Rel` [ParamWorld.agda:213](../ParamWorld.agda)):

    Rel 0        =  ⊤
    Rel (k + 1)  =  Rel k × (relation reading a World k, Kripke)
    World k      =  worlds whose pairs carry Rel k
    ⌊ w ⌋        :  World (k + 1) → World k   (proj₁ on every pair)

Why: `inst` at `★ ⇒ ★` allocates `α := ★` with relation `𝒱⟦★⟧`, and a
name created later can tag a value the instantiated function then
receives at `α`, so the world must store relations that read the
world.  `World → Prop` inside the world type is not strictly positive
(and would be Cantor-inconsistent even with resizing); stratifying by
the stage is plain structural recursion, and truncation is a
projection, so no function extensionality is needed.

* `World` [ParamWorld.agda:231](../ParamWorld.agda)
* `_⊒_` [ParamWorld.agda:196](../ParamWorld.agda): the stores grow and pairs are
  added in front.
* `pairW` [ParamWorld.agda:177](../ParamWorld.agda)

## Interpretations, identity wrappers, closure

An entry is `sem T T′ R κ`: the variable's left and right types and a Kripke
semantic relation (`SemRel` [ParamRelation.agda:54](../ParamRelation.agda),
`Entry` [ParamRelation.agda:66](../ParamRelation.agda)). An interpretation is a
`Vec` of entries (`Interp` [ParamRelation.agda:71](../ParamRelation.agda)), so
pointwise equal interpretations are equal. A name pair `(α, α′)` of the world is
read as the entry `sem α α′ (SealedS ℓ ℓ′)`.

Identity wrappers:

    Refl c        c built from id, ↦, ∀ᶜ only (= refl∼ T)
    SealFree c↑   a conversion built from id↑, id↓, ↦↑, ↦↓, ∀↑, ∀↓
                  (no seal, no unseal)
    IdStep T V W  W = V ⟨ c ⟩, V ↑ c↑ or V ↓ c↓ with one inert
                  identity wrapper whose source type is T
    IdWrap T V W  W is V under zero or more IdSteps at T

    P V V′
    --------------------- (base)
    Close T T′ P V V′

    IdStep T V W    Close T T′ P V V′
    --------------------------------- (wrapL)
    Close T T′ P W V′

    IdStep T′ V′ W′    Close T T′ P V V′
    ------------------------------------ (wrapR)
    Close T T′ P V W′

* `Refl` [ParamRelation.agda:113](../ParamRelation.agda)
* `SealFree↑` [ParamRelation.agda:125](../ParamRelation.agda)
* `IdStep` [ParamRelation.agda:143](../ParamRelation.agda)
* `Close` [ParamRelation.agda:162](../ParamRelation.agda)
* `IdWrap` [ParamRelation.agda:171](../ParamRelation.agda)

Examples, from `ParametricityExamples.agda`, each run evaluated
by `Eval`:

    f = (ΛX. λx. x) ⟨ ∀ᶜX. (id X ↦ id X) ⟩     : ∀X. X ⇒ X
    g = λy. y                                  : ℕ ⇒ ℕ
    c = id ℕ ↦ id ℕ

    f [ℕ] 3       —↠  3                    (exact)
    f [ℕ ⇒ ℕ] g   —↠  g ⟨ c ⟩ ⟨ c ⟩         (up to identity wrappers)

* `resultℕ` [ParametricityExamples.agda:115](../ParametricityExamples.agda)
* `runFun-term` [ParametricityExamples.agda:130](../ParametricityExamples.agda)

The second run, from [parametricity.md](parametricity.md), Section 1:

       (f ⦂∀X.(X ⇒ X) [ℕ ⇒ ℕ]) · g
    —→  ((ΛX. λx. x) ⦂∀X.(X ⇒ X) [ℕ ⇒ ℕ]) ⟨ c ↦ c ⟩ · g     β-∀
    —→[α:=ℕ⇒ℕ]  ((λx. x) ↑ (seal α ↦↑ unseal α)) ⟨ c ↦ c ⟩ · g
                                                          β-Λ
    —→  (((λx. x) ↑ (seal α ↦↑ unseal α)) · (g ⟨ c ⟩)) ⟨ c ⟩  β-⇒
    —↠  (g ⟨ c ⟩) ⟨ c ⟩                       reveal, β, unseal

`β-∀` substitutes `ℕ ⇒ ℕ` for `X`, turning each `id X` into
`refl∼ (ℕ ⇒ ℕ) = c`, so the cast
becomes `c ↦ c`; `c` is an inert function cast, so `g` comes back
wrapped twice.  This is checked in
`run-result` [notes/ParamCounterexample.agda:80](ParamCounterexample.agda).

A second source of wrappers, with no casts at all
(`run-result` [notes/ParamConvCounterexample.agda:62](ParamConvCounterexample.agda)):

    k2 = ΛX. ΛY. λx. λy. x       : ∀X. ∀Y. X ⇒ Y ⇒ X

    k2 [ℕ ⇒ ℕ] [𝔹] g true
      —↠  g ↓ (id↑ ℕ ↦↓ id↓ ℕ) ↑ (id↓ ℕ ↦↑ id↑ ℕ)     (3 allocations)

The second reveal is generated over `(ℕ⇒ℕ) ⇒ β ⇒ (ℕ⇒ℕ)`, in which `X`
is already `ℕ ⇒ ℕ`; `_⟪β↑𝔹⟫` walks through `X`'s positions and
leaves identity conversions there.

**Decision (A′), as in the Agda.**  The language is unchanged; the
relation reads a type variable up to inert identity casts and
identity conversions.  The rejected alternative (C) would have changed
`_⟪_↑_⟫` to emit `id↑ C` where the variable does not occur, which
touches type safety, `Eval` and the graduality proof.

The closure is typed at `T`, `T′`: an untyped closure would put
`W ⟨ ℕ! ⟩ ⟨ id ★ ↦ id ★ ⟩` into `𝒱⟦★⟧`.  Typed, it adds nothing at an
atomic type, which is why the free theorems are exact there.  The
alternative (A), closing under identity casts only, is refuted by the
`k2` run above.

## The relation 𝒱 k w ρ A V V′ and ℰ k w ρ A M M′

Both `Prop`-valued (`𝒱` [ParamRelation.agda:235](../ParamRelation.agda),
`ℰ` [ParamRelation.agda:291](../ParamRelation.agda)). Stage 0 relates
everything; stage `k + 1` includes stage `k` at `⌊ w ⌋`, so downward closure
holds by definition. At stage `k + 1`, besides `𝒱 k ⌊w⌋ ρ A V V′`:

    ι        V = V′ = $κ with κ : ι
    ★        V = W ⟨ G! ⟩, V′ = W′ ⟨ G′! ⟩, and payload k w G G′ W W′:
               ι, ι:          ι = ι′ and W = W′ = $κ with κ : ι
               ★⇒★, ★⇒★:      𝒱 k ⌊w⌋ ∅ (★ ⇒ ★) W W′
               ∀★, ∀★:        𝒱 k ⌊w⌋ ∅ (∀X.★) W W′
               α, α′:         Sealed w α α′ W W′
               otherwise:     false
    X        var k w (ρ X) V V′  =  Close T T′ (R (k+1) w T T′) V V′
               where ρ X = sem T T′ R
    A ⇒ B    resize (for all w′ ⊒ w and values W, W′ with
               𝒱 (k+1) w′ A W W′:  ℰ (k+1) w′ B (V · W) (V′ · W′))
    ∀X. B    resize (for all w′ ⊒ w, types T, T′, and Kripke R:
               ℰ (k+1) w′ (ρ, X ↦ sem T T′ R) B
                 (V ⦂∀X.B [T]) (V′ ⦂∀X.B [T′]))

    Sealed w α α′ V V′  =  resize (some r with (α, α′, r) paired in w,
                           V = U ↓ seal α T, V′ = U′ ↓ seal α′ T′, and
                           r reads (T, T′, U, U′) at ⌊ w ⌋)

    ℰ (k+1) w ρ A M M′  =
         (if M is a value then resize (M′ —↠ V′, a value, and some
            w′ ⊒ w whose left store is w's has 𝒱 (k+1) w′ A M V′))
       ∧ (if M = blame then M′ —↠ blame)
       ∧ (if M —→[χ] M₁ then ℰ k (⌊w⌋ after χ) A M₁ M′)

`ℰ` is guarded by the left program's steps only; one direction
suffices because the free theorems relate a program to itself.  A
stuck left term is related to anything.

* `Sealed` [ParamRelation.agda:208](../ParamRelation.agda)
* `SealedS` [ParamRelation.agda:218](../ParamRelation.agda)
* `payload` [ParamRelation.agda:270](../ParamRelation.agda)

## The main lemmas (proof/Param/)

* Kripke monotonicity:
  `mono𝒱` [proof/Param/Mono.agda:225](../proof/Param/Mono.agda).
* Values, blame and anti-reduction in `ℰ`:
  `ℰ-antiR` [proof/Param/Expr.agda:135](../proof/Param/Expr.agda) (right steps
  are free and forget right allocations and pairs) and `ℰ-antiL`.
* Bind: `ℰ-bind` [proof/Param/Bind.agda:126](../proof/Param/Bind.agda);
  one-sided
  `ℰ-bindL` [proof/Param/BindSide.agda:91](../proof/Param/BindSide.agda),
  `ℰ-bindR` [proof/Param/BindSide.agda:190](../proof/Param/BindSide.agda).
* Pairs record representation types:
  `PairRel` [proof/Param/Pairs.agda:72](../proof/Param/Pairs.agda) (needed
  because `conceal-reveal` fires only when the seal's and the unseal's types
  agree).
* Reveal and conceal, one-sided and generic in a kit:
  `revL` [proof/Param/Reveal.agda:372](../proof/Param/Reveal.agda),
  `concL` [proof/Param/Reveal.agda:401](../proof/Param/Reveal.agda),
  `revR` [proof/Param/RevealR.agda:490](../proof/Param/RevealR.agda); two-sided
  at a name pair:
  `rev2ℰ` [proof/Param/RevealPair.agda:218](../proof/Param/RevealPair.agda).
  Shape of `revL`:

      SetupL ρI ρO i α T → kit at i → 𝒱 k w ρI B V V′
        → ℰ k w ρO B (V ↑ (σL ρI B)⟪α↑T⟫) V′

  (`ρI` reads the variable at position `i` as `α`, `ρO` as `T`.)  At `∀` the left
  allocates `β` and the lemma is applied twice, at `i + 1` and at `0`.
* Closure under identity wrappers:
  `wrapLℰ` [proof/Param/Closure.agda:206](../proof/Param/Closure.agda),
  `wrapRℰ` [proof/Param/ClosureR.agda:55](../proof/Param/ClosureR.agda);
  `Refl c` gives `Refl (c[X:=C])`
  (`Refl-[]` [proof/Param/Closure.agda:118](../proof/Param/Closure.agda)). At an
  identity `∀↑` wrapper the closure lemma uses the one-sided reveal.
* Type renaming of the relation:
  `𝒱-ren` [proof/Param/Ren.agda:103](../proof/Param/Ren.agda).
* Compositionality:
  `ℰ-comp` [proof/Param/Comp.agda:306](../proof/Param/Comp.agda),
  `ℰ (ρ, X ↦ 𝒱⟦A⟧ρ) B M M′` gives `ℰ ρ (B[X:=A]) M M′`, with
  `RA` [proof/Param/Comp.agda:225](../proof/Param/Comp.agda) (`𝒱⟦A⟧ρ` as a
  semantic relation) and
  `fromClose` [proof/Param/Comp.agda:253](../proof/Param/Comp.agda) (`Close`
  adds nothing to `RA`, the place where decision (A′) is used).
* Compatibility:
  `compat-Λ` [proof/Param/CompatTyAbs.agda:224](../proof/Param/CompatTyAbs.agda)
  (both sides `β-Λ`, pair the new names, `rev2ℰ`),
  `compat-•` [proof/Param/CompatTyApp.agda:156](../proof/Param/CompatTyApp.agda),
  `compat-↑` [proof/Param/CompatConv.agda:62](../proof/Param/CompatConv.agda)
  (conversions in source-shaped terms are seal-free),
  `compat-⟨⟩` [proof/Param/CompatCast.agda:80](../proof/Param/CompatCast.agda).
* The cast lemma, by induction on `castSize`:
  `CastLemma` [proof/Param/CastVar.agda:399](../proof/Param/CastVar.agda)
  (statement),
  `cast-lemma` [proof/Param/CastLemma.agda:98](../proof/Param/CastLemma.agda);
  the polymorphic cases:
  - `case∀` [proof/Param/CastAll.agda:303](../proof/Param/CastAll.agda): `β-∀`
    on both sides; the opened
    cast `c[X:=T]` has `refl∼ T` leaves, handled by the closure lemma.
    This is the case that failed before decision (A′).
  - `caseGen` [proof/Param/CastGen.agda:317](../proof/Param/CastGen.agda):
    `β-gen` on both sides, the
    new names paired with `PairRel T T′ R`, then `rev2ℰ`.
  - `caseInst` [proof/Param/CastInst.agda:352](../proof/Param/CastInst.agda):
    `β-inst` on both sides,
    the names paired with `PairRel ★ ★ (RA ρ ★)`, the value's `∀`
    clause at the pair, `rev2ℰ`, `ℰ-comp`, then the lemma at
    `c[X:=★]` (no larger, hence induction on size).
  - `X!` at a name pair: related at `★` through the world's pair; `？X`:
    the partial bijection gives "both untag or both blame".
* Free-theorem kit:
  `instℰ` [proof/Param/FreeKit.agda:238](../proof/Param/FreeKit.agda) (type
  application at an arbitrary entry, for any term related at `∀`, so `f` need
  not be a value),
  `adequate` [proof/Param/FreeKit.agda:308](../proof/Param/FreeKit.agda) (the
  left run to a value gives a related right run),
  `idRel` [proof/Param/FreeKit.agda:182](../proof/Param/FreeKit.agda).


# 12. What is unusual about the proofs

Each point with the place in the Agda or notes that supports it.

* **`∀⊑` and parametricity together.**  `∀X. X ⇒ X ⊑ ★ ⇒ ★` is a rule
  of imprecision (Section 2), consistency is "common lower bound", and
  the guarantee and parametricity both hold for GTSFImp's one cast
  calculus.
  The calculus pays with `inst` / `gen` casts, and the guarantee
  with the eager normal form of compiled casts (Section 7).

* **Runtime type allocation instead of `ν`.**  A type application
  allocates `α := A` in a global store (`β-Λ`, `β-inst`, `β-gen`,
  `β-reveal-∀`, `β-conceal-∀`); terms have no `ν` binder.  Reduction
  never reads the store, so in both logical relations a store is just
  its size.  Instantiation is side-effect free: it allocates and wraps
  but never blames (Section 6).

* **An observational guarantee.**  The public statement observes only
  constants (`ConstOrInj` in part 1, equal constants in part 3), not
  the logical relation, so the audit surface is the language and the
  compiler, not the relation.  The proof relates final values at every
  type.  Example: part 1 at `(λx:ℕ. x) 3 ⊑ (λx:★. x) 3` says exactly
  "3 or 3 injected".

* **Codes instead of semantic relations (DGG).**  The `∀`
  clauses must quantify over relations, and the fundamental lemma
  instantiates them with `𝒱⟦ q ⟧`.  A `Set`-valued relation quantified
  inside `Set` lands in `Set₁`, so with `--safe` and no impredicative
  universe `𝒱⟦ q ⟧` would not be among the relations quantified over.
  The DGG relation therefore quantifies over **codes** (descriptors
  in the Agda), first
  order syntax (a precision derivation plus an environment of seal
  lists), and builds the new variable's semantic relation (`sem`) from the
  code at stages below the clause's own.  Worlds then hold
  partners' codes and need no staging ([logrel-dgg.md](logrel-dgg.md),
  Section 6.11).

* **`Prop` plus resizing as a hypothesis (parametricity).**  The
  parametricity relation instead keeps genuinely semantic relations:
  it is `Prop`-valued, and the quantifications over worlds and
  relations are resized from `Prop₁` to `Prop` by a record argument
  `res : Resizing`, so the development stays `--safe` and postulate
  free.  Codes (for the guarantee) and resizing (for
  parametricity) are two answers to one impredicativity problem, side
  by side.

* **Stratified worlds.**  Parametricity worlds must store relations
  that read worlds.  `Rel (k+1) = Rel k × (World k → … → Prop)` is
  structural recursion on the stage, avoiding the non-positive (and
  Cantor-inconsistent) `World → Prop` inside `World`; truncation
  `⌊_⌋` is a projection.

* **Two step-counting directions.**  The DGG uses two expression
  relations (`≺` counts the left's steps, `≻` the right's), as in New,
  Jamner and Ahmed, because the guarantee is asymmetric in blame and
  divergence.  In `≻` every relation into `★` is guarded (`G`), since
  left-only casts, reveals and instantiations at `★` are not counted.

* **Identity-wrapper closure as a relation-only repair.**  Two checked
  counterexamples (`f [ℕ ⇒ ℕ] g` returns `g ⟨ c ⟩ ⟨ c ⟩`; `k2` returns
  `g` in identity conversions) show that exact parametricity fails at
  non-atomic instances in this calculus.  The fix changes only the
  relation (`Close`, `IdWrap`), not the language or the DGG proof.  The
  observable content is unchanged: identity wrappers behave as the
  identity in every context ([parametricity.md](parametricity.md),
  Section 1, "What the example does not show").

* **Exactness where it can hold.**  Free theorems are exact at base
  types and `★` (`-atom` variants) because the typed closure adds no
  wrapper at an atomic type; elsewhere "up to identity wrappers".
  Blame and divergence are always allowed outcomes, so `∀X. X` reads
  as "every instance blames or diverges".

* **No function extensionality.**  Mode environments (`Env∼`) and
  parametricity interpretations are vectors; order-preserving
  embeddings are canonical (`ε↪ᵗ` for the empty context), so the
  renaming laws hold on the nose; world truncation is a projection.
  The `--prop` pilot found that interpretations as functions made
  `∅ᴵ ↑ᴵ ⊒-refl` differ from `∅ᴵ` (no η on an empty domain).

* **Findings of the `--prop` pilot** ([parametricity.md](parametricity.md),
  Section 7): `𝒱`, `ℰ`, `var`, `payload` are mutually recursive
  *functions*, so no data type may be defined inside the block (its
  constructors would mention `𝒱` negatively); existentials,
  conjunction and `Close` are generic `Prop` types defined outside.
  Reduction, typing and term equality stay in `Set`; results read off
  the relation are squashed (`∥ IdWrap … ∥`) and use `Prop` equality
  `≐`.  `--prop` is infective, so `All.agda` needs it.

* **Rows proved, not assumed.**  The cast lemma's induction has no
  open hypotheses; the two longest-blocked rows were shown reachable by
  compiled programs before being proved
  ([cast-reachability.md](cast-reachability.md),
  [outer-replay.md](outer-replay.md)).  A proposed redefinition of the
  `∀` clauses was checked on paper and rejected
  ([decoupled-forall.md](decoupled-forall.md)).


# 13. Where to start reading the Agda

1. `README.md`, then this file.
2. The language: `Types.agda`, `Imprecision.agda`, `Consistency.agda`
   (to `_⊢_∼_` and `refl∼`), `CastTerms.agda`, `Conversion.agda`,
   `Reduction.agda`.  Run the examples in `Example.agda`.
3. The compiler: `Elaborate.agda`, `EagerCast.agda`.
4. The statements: `ObservationalPrecision.agda`,
   `GradualGuarantee.agda`, `Parametricity.agda`,
   `FreeTheorems.agda`, and their examples
   `GradualGuaranteeExamples.agda`, `ParametricityExamples.agda`.
5. Parametricity relation: `Resizing.agda`, `ParamWorld.agda`,
   `ParamRelation.agda`, then `proof/Param/Fundamental.agda` and the
   `Compat*` and `Cast*` files it imports.
6. DGG relation: `proof/LR/Precision.agda`, `proof/LR/Desc.agda`,
   `proof/LR/World.agda`, `proof/LR/Relation.agda`,
   `proof/LR/Semantic.agda`, `proof/LR/Fundamental.agda`,
   `proof/LR/Adequacy.agda`, `proof/LR/Guarantee.agda`; the cast
   lemma's dispatch is `proof/LR/CastInduction.agda`.
7. The two counterexamples: `notes/ParamCounterexample.agda`,
   `notes/ParamConvCounterexample.agda` (evaluation by `refl`).

`proof/DGG/` holds an earlier simulation-based attempt at the
guarantee (cast-term imprecision with world rebasing; much of
`Rationale.md` is about it); the guarantee on main is proved through
`proof/LR/`.


# 14. In progress: parametric graduality

A composition of the two results is in progress on draft PR #250 and
is **not** on main: "parametric graduality", a relation that relates
programs across precision (a more precise and a less precise program)
under arbitrary relations at the type variables, combining the two
relations above.  Nothing in this file depends on it, and none of its
files are linked here.
