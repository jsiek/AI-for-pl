# GTSFNu: an overview

GTSFNu is a gradually typed System F with c26's type-name binder.
This file describes the calculus (Sections 2 to 7) and its three
results: type safety (Section 8), the dynamic gradual guarantee
(Sections 9 and 10) and relational parametricity with its free
theorems (Sections 11 and 12).

History.  GTSFNu started (Step 0 of [plan.md](plan.md)) as a copy of
the part of `GTSFImp/` that the dynamic gradual guarantee uses, and
this file as GTSFImp's overview (`GTSFImp/notes/overview.md`) without
its parametricity sections.  Step 1a made seals coercions and Step 2
added c26's `ν` binder and instantiation at names (Sections 5, 6 and
10; the risks of Step 2 that were checked by hand are in Section 15).
Step 3 ported GTSFImp's parametricity proof, with its own logical
relation ([parametricity.md](parametricity.md)).  That relation is now
retired: the guarantee's relation gives parametricity too (Sections 11
and 12; [one-relation.md](one-relation.md)).

A map into the Agda: every link points at the line that defines the
named thing; paths are relative to `GTSFNu/notes/`.  The pointers for a
subsection are at its end or beside the definition.  A rule, constructor
or field without a pointer of its own is in the datatype or record that
the subsection links.  Design notes that were not copied are linked in
`GTSFImp/notes/`.

`make check` in `GTSFNu/` runs `agda --safe All.agda` and a scan for
postulates, holes and unsafe pragmas.  It passes: there are no
postulates and no holes (Agda 2.8.0).  The
cast lemma of the guarantee is proved for every row (`castLemma :
CastLemma`), and `fundamental`, `dgg` and `dynamic-gradual-guarantee`
take no premise.  Neither do the parametricity theorems.


# 1. Overview

GTSFNu is a gradually typed System F in which

* consistency `A ∼ B` is designed to agree with "having a common lower
  bound in imprecision", where imprecision includes the rule `∀⊑`
  that makes a universal less precise than its instance at `★`:

      ∀X. X ⇒ X  ⊑  ★ ⇒ ★

* a type application compiles to c26's binder `να:=A. L α ⟨ c ⟩`,
  which allocates a fresh type name `α := A` in a runtime type store
  once `L` is a value, and applies `L` to `α`; the polymorphic body
  sees `α` abstractly, and values crossing the boundary are sealed and
  unsealed by the coercions `α♯` / `α♭`.

A concrete program that exercises all of this (from
`genExample` [Example.agda:169](../Example.agda)):

    (να:=ℕ. ((λx. x) ⟨ νX. (X! → ？X) ⟩) α ⟨ α♯ → α♭ ⟩) · 42   —↠   42

The dynamic identity is cast to `∀X. X ⇒ X`; the type application at
`ℕ` allocates `α := ℕ`, the argument `42` is sealed at `α`, tagged with
`α`, untagged, unsealed, and returned (trace in Section 6).

**The results.**

* Type safety: `progress` and `preservation` for the cast calculus,
  and determinism (Section 8).
* The dynamic gradual guarantee:
  `dynamic-gradual-guarantee` [GradualGuarantee.agda:38](../GradualGuarantee.agda)
  (Sections 9 and 10).
  Example: `(λx:ℕ. x) 3 ⊑ (λx:★. x) 3`; the left returns `3`, so the
  right must return `3` or `3` injected into `★` (it returns
  `3 ⟨ ℕ! ⟩`).
* Relational parametricity: every compiled source program is related to
  itself by the guarantee's logical relation, in which a new type name may
  hold any relation (`parametricity` [Parametricity.agda:38](../Parametricity.agda), Section 11).
* Free theorems, read off parametricity (Section 12).  Example
  (`free-id`): if `F : ∀X. X ⇒ X` is a compiled program, then `F [A] · V`
  returns `V` itself whenever it returns a value, for every type `A` and
  value `V`.
* Contextual equivalence: programs related both ways are contextually
  equivalent (`related-≃` [Parametricity.agda:53](../Parametricity.agda), Section 11).

**What is new, in one paragraph.**  GTSFNu keeps GTSFImp's rule
`∀X. X ⇒ X ⊑ ★ ⇒ ★` and its proof of the dynamic gradual guarantee by
a step-indexed Kripke logical relation in the style of New, Jamner and
Ahmed, with two step-counting directions, and moves the cast calculus
toward c26's: seals are coercions (Step 1a), and the binder is the only
construct that allocates (Step 2).  Instantiating a value at a name,
`V α`, allocates nothing, never runs a check and never blames.  Casts
between `∀` and non-`∀` types are `inst` and `gen` evidence, embedded
as the coercions `ν̅X. c` and `νX. c`.  Because every instantiation is
at a name, the guarantee's relation has `∀` clauses that quantify over
new names instead of over codes for relations.  A new name's entry may
hold any relation, so the same relation gives parametricity
(Section 11).  The development is `--safe`.

Sources for this section: `GTSFImp/README.md`, `GTSFImp/Rationale.md`
(the design decisions),
[logrel-dgg.md](../../GTSFImp/notes/logrel-dgg.md),
[one-relation.md](one-relation.md) and
[plan.md](plan.md).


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
* `Base` [Types.agda:37](../Types.agda)
* `X occurs in A`: `_∈ᵗ_` [Types.agda:160](../Types.agda); `A not a variable`: `NonVar` [Types.agda:62](../Types.agda)
* `A[X:=B]`: `_[_]ᵗ` [Types.agda:482](../Types.agda); `N[x:=V]`: `_[_]` [CastTerms.agda:279](../CastTerms.agda);
  `c[X:=B]` is in Section 3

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

* environments `μ`: `ImpEnv` [Imprecision.agda:22](../Imprecision.agda), and their entries
  `VarImp` [Imprecision.agda:18](../Imprecision.agda)
* extending `μ`: `μ, X⊑X` is `extᵐ` [Imprecision.agda:32](../Imprecision.agda),
  `μ, X⊑★` is `instᵐ` [Imprecision.agda:35](../Imprecision.agda)
* at top level: `idᵐ` [Imprecision.agda:25](../Imprecision.agda),
  `_⊑_` [Imprecision.agda:111](../Imprecision.agda)

Properties (statements at top level, proofs in `proof/`):

    Lemma (imprecise-star).  If A is closed then A ⊑ ★.
    Lemma (⊑-unique).  Any two derivations of μ ⊢ A ⊑ B are equal.
    Lemma (⊑-trans).  If μ ⊢ A ⊑ B and μ ⊢ B ⊑ C then μ ⊢ A ⊑ C.

* `imprecise-star` [ImprecisionProperties.agda:17](../ImprecisionProperties.agda)
* `⊑-unique` [ImprecisionProperties.agda:21](../ImprecisionProperties.agda)
* `⊑-trans` [ImprecisionComposition.agda:14](../ImprecisionComposition.agda)

Uniqueness matters later: the guarantee's logical relation
(Section 10) is indexed by derivations, and e.g. `∀X. X ⇒ X ⊑ ★` has exactly one (by `∀⊑`; `∀⊑★`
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
* `Var∼` has a fifth mode, `X♯`, which only coercions use (Section 5,
  "Coercions"); no binder of evidence `μ ⊢ A ∼ B` binds at it.
* `Env∼` [Consistency.agda:89](../Consistency.agda),
  `extᵐ` [Consistency.agda:117](../Consistency.agda),
  `instᵐ` [Consistency.agda:120](../Consistency.agda),
  `genᵐ` [Consistency.agda:123](../Consistency.agda)
* `flip μ`: `flipᵐ` [Consistency.agda:126](../Consistency.agda); `μ(X)`: `_‼_` [Consistency.agda:94](../Consistency.agda)
* at top level: `idᶜ` [Consistency.agda:106](../Consistency.agda),
  `_∼_` [Consistency.agda:328](../Consistency.agda)

## Casts (μ ⊢ A ∼ B)

A derivation of `μ ⊢ A ∼ B` is a **cast**; the cast calculus applies
it to a term as `M ⟨ c ⟩`.  Variables `c`, `d` range over casts.

    Cast      c, d  ::=  id | c ↦ d | ∀ᶜX. c | c ! | ？ c | inst X. c
                       | gen X. c
                       | bot-elim | bot-intro

Rules (`_⊢_∼_` [Consistency.agda:267](../Consistency.agda)):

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
(`_⊢_∼★` [Consistency.agda:170](../Consistency.agda)). Constructor locations:
`inst` [Consistency.agda:302](../Consistency.agda),
`gen` [Consistency.agda:310](../Consistency.agda),
`∀ᶜ` [Consistency.agda:281](../Consistency.agda),
`bot-intro` [Consistency.agda:322](../Consistency.agda),
`_!` [Consistency.agda:286](../Consistency.agda),
`？_` [Consistency.agda:294](../Consistency.agda).  The mirror gate is
`_⊢★∼_` [Consistency.agda:183](../Consistency.agda).

Examples (`instId` [Example.agda:143](../Example.agda),
`genId` [Example.agda:166](../Example.agda)):

    inst X. (？X ↦ X!)  :  ∀X. X ⇒ X  ∼  ★ ⇒ ★
    gen X.  (X! ↦ ？X)  :  ★ ⇒ ★     ∼  ∀X. X ⇒ X

`inst` binds `X` in mode `X∼★`: `X` may be injected into `★` (`X!`)
in positive positions and projected (`？X`) in negative ones, where
the mode is flipped.  `gen` binds `X` in mode `★∼X`, the mirror.

Operations on casts.  Reduction uses none of them: a cast's body is
never substituted into (Section 5, "No substitution into
coercions"), and the evidence is embedded by `⌈_⌉` instead.  The
cast lemma's proofs still use them:

* `refl∼ A`: the identity cast at `A`, built from `id`, `↦`, `∀ᶜ`.
  `refl∼` [Consistency.agda:711](../Consistency.agda)
* `c[X:=C]`, for the body `c` of `∀ᶜX. c` (`X` at `X∼X`): substitute
  the type `C` for `X`; each leaf `id X` becomes `refl∼ C`.  Example:
  `(id X ↦ id X)[X:=ℕ ⇒ ℕ] = (id ℕ ↦ id ℕ) ↦ (id ℕ ↦ id ℕ)`.
  `_[_]ᶜ` [Consistency.agda:1490](../Consistency.agda)
* `c[X:=★]`, for the body `c` of `inst X. c` (`X` at `X∼★`): close
  `X` at `★`; `X!` becomes `id ★`.
  Example: `(？X ↦ X!)[X:=★] = id ★ ↦ id ★`.  In the Agda this is a
  separate operation, `c [ ★/0 ]ᶜ`
  (the general one is `subst∼` [Consistency.agda:1249](../Consistency.agda)):
  `close-instᶜ` [Consistency.agda:1388](../Consistency.agda)

## Consistency and imprecision

    Theorem (consistency-iff-common-lower).
      If c : A ∼ B is cross-free then D ⊑ A and D ⊑ B for some D;
      if D ⊑ A and D ⊑ B for some D then A ∼ B.

`consistency-iff-common-lower` [ImprecisionConsistency.agda:17](../ImprecisionConsistency.agda).
Example: `∀X. X ⇒ X ∼ ★ ⇒ ★` and the common lower bound is `∀X. X ⇒ X` itself.
Cross-free (`CrossFree` [Consistency.agda:1522](../Consistency.agda)) means no
gate uses the `★∼X∼★` mode. It is needed: with a free variable `X`, the
declarative relation derives `X ∼ ★` by `(id X) !` through the cross gate, but
`X` has no lower bound below `★` because `⊑` marks free variables `X⊑X`.

`Consistency2.agda` defines an algorithmic consistency `A ∼ᵘ B` as
"the selector `lower?` finds a common lower bound"; it is what the
type checker uses.

    Theorem (consistent-star).  If A is closed then A ∼ ★.
    Theorem (consistency↔consistency2).
      If c : A ∼ B is cross-free then A ∼ᵘ B; if A ∼ᵘ B then A ∼ B.

* `_∼ᵘ_` [Consistency2.agda:419](../Consistency2.agda)
* `lower?` [Consistency2.agda:412](../Consistency2.agda)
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
* source values: `Value` [GradualTerms.agda:70](../GradualTerms.agda); `(x : A) ∈ Γ`: `_∋_⦂_` [TermCtx.agda:18](../TermCtx.agda);
  constants and primitives: `Const` [Primitives.agda:18](../Primitives.agda), `Prim` [Primitives.agda:26](../Primitives.agda)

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
`[]⊑ᴳ` [GradualTermImprecision.agda:176](../GradualTermImprecision.agda),
`x⊑xᴳ` [GradualTermImprecision.agda:106](../GradualTermImprecision.agda),
`ƛ⊑ƛᴳ` [GradualTermImprecision.agda:111](../GradualTermImprecision.agda),
`·⊑·ᴳ` [GradualTermImprecision.agda:117](../GradualTermImprecision.agda),
`·⊑·★ᴳ` [GradualTermImprecision.agda:127](../GradualTermImprecision.agda),
`·★⊑·★ᴳ` [GradualTermImprecision.agda:136](../GradualTermImprecision.agda),
`Λ⊑Λᴳ` [GradualTermImprecision.agda:145](../GradualTermImprecision.agda),
`[]⊑[]ᴳ` [GradualTermImprecision.agda:168](../GradualTermImprecision.agda),
`κ⊑κᴳ` [GradualTermImprecision.agda:183](../GradualTermImprecision.agda),
`⊕⊑⊕ᴳ` [GradualTermImprecision.agda:188](../GradualTermImprecision.agda).
The context `γ` pairs the two sides' types of each variable:
`CtxImp` [GradualTermImprecision.agda:49](../GradualTermImprecision.agda),
`CtxImpEntry` [GradualTermImprecision.agda:40](../GradualTermImprecision.agda),
`_∋ⁱ_⦂_` [GradualTermImprecision.agda:60](../GradualTermImprecision.agda).

Examples
(`id-prec` [GradualGuaranteeExamples.agda:146](../GradualGuaranteeExamples.agda)):

    (λx:ℕ. x) 3  ⊑  (λx:★. x) 3     at ℕ ⊑ ★  (by ι⊑★)

and, using `∀⊑` on terms (rule `Λ⊑ᴳ`):

    ΛX. λx:X. x  ⊑  λx:★. x         at ∀X. X ⇒ X ⊑ ★ ⇒ ★


# 5. The cast calculus

## Syntax

    Term      L, M, N  ::=  x | λx. N | L · M | ΛX. V | να:=A. L α ⟨ c ⟩
                          | V α | $κ | M ⊕[op] N | M ⟨ c ⟩ | blame
    Coercion  c, d     ::=  id_A | c → d | ∀X. c | c ; G! | G? ; c
                          | ν̅X. c | νX. c | bot-elim | bot-intro
                          | α♯ | α♭
    Store     Σ        ::=  ∅ | Σ, X | Σ, α := A

* `λx. N` has no type annotation, and there is no type application
  term: the source's `M [A]` compiles to a binder (Section 7).
* `να:=A. L α ⟨ c ⟩` is c26's binder.  `L : ∀X.C` is a term, and
  `c : C[X:=α] ⇝ B` is a coercion in the scope extended by `α`, with
  `α` not free in `B`.  Once `L` is a value `V`, the binder allocates
  `α := A` and becomes `(V α) ⟨ c ⟩` (`ν-step`, Section 6).
* `V α` is the run-time application of a value to the newest name.
  Only `ν-step` creates it.
* `M ⟨ c ⟩` applies the coercion `c : μ ⊢ A ⇝ B` (Section 3's casts,
  embedded; see "Coercions" below).
* The seals: `α♯ : R ⇝ α` seals a value of the representation `R` at
  the name `α`, and `α♭ : α ⇝ R` unseals it (c26's notation).  A seal
  records its representation `R`; validity checks it against the
  store.  In Agda `α ♯ R` and `α ♭ R`.
* `c ; G!` and `G? ; c` are GTSFImp's fused tag and projection, written
  `c !` and `？ c` in the Agda; `νX. c` and `ν̅X. c` are c26's names for
  the embedded `gen` and `inst` (Section 3), `νᶜ_` and `ν̅ᶜ_` in the
  Agda.
* A store entry is `X` (bound by an enclosing `ΛX`, `store-lift`) or
  `α := A` (allocated at run time, `store-bind`).  Reduction never
  reads the store; only its size matters.

Example: the source type application `(ΛX. λx:X. x) [ℕ]` compiles to

    να:=ℕ. (ΛX. λx. x) α ⟨ α♯ → α♭ ⟩   :  ℕ ⇒ ℕ

with `L = ΛX. λx. x : ∀X. X ⇒ X` and the reveal
`α♯ → α♭ : α ⇒ α ⇝ ℕ ⇒ ℕ`, whose seals have representation `ℕ`.

Links: `Term` [CastTerms.agda:43](../CastTerms.agda),
`_⊢_⇝_` [Coercion.agda:56](../Coercion.agda),
`TyStore` [TyStore.agda:15](../TyStore.agda).

## The binder and `V α` in the Agda

In the Agda the binder is `ν:= A ∙ L ⟨ c ⟩ : Term Δ`, with `c` at
`suc Δ`, whose variable 0 is `α`; and `V α` is `V • : Term (suc Δ)`
for `V : Term Δ` (GTSF's notation).  `V` was formed before `α` was
allocated, and `•` applies it to variable 0, so the shift of `V` is
part of the constructor.  This is what makes instantiation substitute
nothing (see "No substitution into coercions" below).

* Renaming `V •` along an embedding that keeps the newest variable
  renames `V`.  Along one that skips it, which no run needs, the result
  is `blame`: `renameᵗᵐ (skip ρ) (V •) = blame` (defined in "Renaming
  type variables" below).  Renaming and substitution of term variables
  leave `V •` alone (`V` is closed), so the `•` cases of
  `proof/LR/CompatSubst` are `refl`.
* `:=` is accepted inside a mixfix name (Agda 2.8.0).  Every binder is
  written in parentheses, `(ν:= A ∙ L ⟨ c ⟩)`: the closed operator
  `ν:=_∙_⟨_⟩` and the postfix cast `_⟨_⟩` are otherwise ambiguous, for
  example in `(ν:= A ∙ L ⟨ c ⟩) —→ blame`.
* The coercion constructors are `νᶜ_` and `ν̅ᶜ_`, not `ν_` and `ν̅_`:
  a constructor `ν_` makes `ν` an operator token, and then a type such
  as `SealEnv μ ν` no longer parses.

* `ν:=_∙_⟨_⟩` [CastTerms.agda:49](../CastTerms.agda),
  `_•` [CastTerms.agda:52](../CastTerms.agda)

## Coercions

A coercion `μ ⊢ A ⇝ B` has the constructors of consistency evidence
`μ ⊢ A ∼ B` (Section 3), with `inst` and `gen` written `ν̅` and `ν`,
plus the seals:

    μ ‼ α ≡ X♯                      μ ‼ α ≡ X♯
    ------------------ (α♯)         ------------------ (α♭)
    μ ⊢ α ♯ R : R ⇝ α               μ ⊢ α ♭ R : α ⇝ R

    μ, X♯ ⊢ c : A ⇝ B
    ------------------------ (ν̅)   A not a variable, X occurs in A,
    μ ⊢ ν̅X. c : ∀X.A ⇝ B            X not free in B, B ≠ ★

    μ, ★∼X ⊢ c : A ⇝ B
    ------------------------ (ν)    B not a variable, X occurs in B,
    μ ⊢ νX. c : A ⇝ ∀X.B            X not free in A, A ≠ ★

`X♯` is a fifth mode, GTSF's `seal-or-id`: at a variable of mode `X♯`
the identity and the seals are allowed and tags are not; it is its
own flip.  The body of `ν̅X. c` binds `X` at `X♯` (`ν̅ᵐ μ`, GTSF's
`instᵈ`), where evidence's `inst` binds it at `X∼★`: so the body seals
at `X`, with representation `★`, as in c26
(`c[α] : B[α] =⇒_{Σ,α:=★} A`, line 2495), and has no tags at `X`.  The
body of `νX. c` keeps `★∼X` (GTSF's `genᵈ`, `tag-or-id`): it tags at
`X`.  `sealᵐ` gives every variable mode `X♯`; the generated reveals
are built at it.  Examples (the embeddings of
`instId` [Example.agda:143](../Example.agda) and
`genId` [Example.agda:166](../Example.agda)):

    ν̅X. (X♯ → X♭)    :  ∀X. X ⇒ X  ⇝  ★ ⇒ ★      (seals at ★)
    νX. (X! → ？X)   :  ★ ⇒ ★      ⇝  ∀X. X ⇒ X

* `_⊢_⇝_` [Coercion.agda:56](../Coercion.agda)
* `ν̅ᶜ_` [Coercion.agda:91](../Coercion.agda),
  `νᶜ_` [Coercion.agda:100](../Coercion.agda)
* `ν̅ᵐ` [Coercion.agda:48](../Coercion.agda)
* `_♯_` [Coercion.agda:117](../Coercion.agda),
  `_♭_` [Coercion.agda:123](../Coercion.agda),
  `sealᵐ` [Coercion.agda:252](../Coercion.agda)
* the mode: `X♯` [Consistency.agda:35](../Consistency.agda)

## The embedding of evidence (⌈_⌉)

`⌈_⌉ : μ ⊢ A ∼ B → μ ⊢ A ⇝ B` is the identity on constructors except
inside an `inst` body: there a tag at the bound variable becomes an
unseal at `★`, and a projection a seal at `★`.  It is `⌈_⌉ˢ none`,
defined over a seal environment `SealEnv μ ν` between the evidence's
modes `μ` and the coercion's modes `ν`, which says for each variable
whether it is `kept` or bound by an `inst` (`sealed⁺`, `X∼★` against
`X♯`; `sealed⁻`, the same in a flipped position, `★∼X` against `X♯`).
Under `inst` the environment grows by `sealed⁺`, under `∀ᶜ` and `gen`
by `kept`, and a function's domain flips it.  Example:

    ⌈ inst X. (？X ↦ X!) ⌉  =  ν̅X. (X♯ → X♭)

It is well defined because in evidence a tag at a variable is always
`(id X) !` and a projection `？(id X)`: evidence into a variable from a
type that is neither that variable nor `★` does not exist
(`ev-var-target`, `ev-var-source`).

*Why `none`:* `none` stands for "no variable is sealed", so outside an
`inst` the embedding is the identity by computation, and
`⌈ c ↦ d ⌉ = ⌈ c ⌉ ↦ ⌈ d ⌉` holds with no environment to unfold.
Example: `⌈ (id ℕ) ! ⌉ = (id ℕ) !`.  The decoding `⌊_⌋ = ⌊_⌋ˢ none`
(defined and used in `proof/LR/CastSubst`) goes back through the same
environment: `⌊ α ♭ ★ ⌋ˢ (sealed⁺ ∷ none) = just ((id α) !)`.

`∼` keeps its role in the source language and the compiler
(`GradualTerms`, `Elaborate`, `EagerCast`) with all its properties.
Properties of `∼` and whether they hold for `⇝`:

| property of `∼` | for `⇝` |
|---|---|
| `consistency-iff-common-lower` | fails: `α♯ : ℕ ⇝ α`, and `ℕ`, `α` have no common lower bound; holds for embedded evidence through `⌈_⌉` |
| `consistent-star` (every closed type is `∼ ★`) | inherited through `⌈_⌉` |
| the cast lemma never meets a seal | fails: seals reach it, both from the reveals and inside `ν̅` bodies; the conversion lemmas are its seal rows |

* `SealEnv` [Coercion.agda:141](../Coercion.agda)
* `⌈_⌉ˢ` [Coercion.agda:188](../Coercion.agda)
* `⌈_⌉` [Coercion.agda:244](../Coercion.agda)
* `⌊_⌋ˢ` [proof/LR/CastSubst.agda:1876](../proof/LR/CastSubst.agda)
* `⌊_⌋` [proof/LR/CastSubst.agda:1979](../proof/LR/CastSubst.agda)
* the entries of a `SealEnv`: `Sealed` [Coercion.agda:134](../Coercion.agda) (`kept`, `sealed⁺`, `sealed⁻`), and
  `none` [Coercion.agda:142](../Coercion.agda)
* `ev-var-target` [Coercion.agda:173](../Coercion.agda),
  `ev-var-source` [Coercion.agda:180](../Coercion.agda)

## No substitution into coercions

Example: `(ΛX. V) α —→ V[X:=α]` substitutes nothing in the Agda.
`Λ V : Term Δ` has the body `V : Term (suc Δ)`, whose variable 0 is
the bound `X`, and `(Λ V) • : Term (suc Δ)` reads variable 0 as the
newest name `α`.  So `V` already is `V[X:=α]`, and the rule is
`(Λ V) • —→ V`.  Likewise `(W ⟨ ∀ᶜ c ⟩) • —→ (W •) ⟨ c ⟩` and
`(W ⟨ νᶜ c ⟩) • —→ ⇑W ⟨ c ⟩`: the body `c`, at `suc Δ`, is `c[X:=α]`.

So no reduction rule substitutes a type into a coercion, and
coercions have no substitution operation, only renaming (`rename⇝`).
The proofs still substitute into evidence (`subst∼`, Section 3): the
cast lemma reads its casts through it and then embeds them
(Section 10, "The cast lemma").

* `rename⇝` [Coercion.agda:286](../Coercion.agda),
  `subst∼` [Consistency.agda:1249](../Consistency.agda)

## Generated coercions

The compiled type application wraps the body in a coercion generated
from the body's type.  Writing `B[α:=R]` for `B` with `α` replaced by
`R` (`replaceTy`), the reveal and the conceal are

    B⟪α↑R⟫  :  B ⇝ B[α:=R]          (〖 α , R ↑ B 〗 in the Agda)
    B⟪R↓α⟫  :  B[α:=R] ⇝ B          (makeConceal α R B)

defined by mutual recursion on `B`:

    α⟪α↑R⟫          =  α♭
    Y⟪α↑R⟫          =  id_Y                  if Y ≠ α
    ι⟪α↑R⟫          =  id_ι
    ★⟪α↑R⟫          =  id_★
    (A ⇒ B)⟪α↑R⟫    =  A⟪R↓α⟫ → B⟪α↑R⟫
    (∀Y. A)⟪α↑R⟫    =  ∀Y. A⟪α↑R⟫

    α⟪R↓α⟫          =  α♯
    Y⟪R↓α⟫          =  id_Y                  if Y ≠ α
    ι⟪R↓α⟫          =  id_ι
    ★⟪R↓α⟫          =  id_★
    (A ⇒ B)⟪R↓α⟫    =  A⟪α↑R⟫ → B⟪R↓α⟫
    (∀Y. A)⟪R↓α⟫    =  ∀Y. A⟪R↓α⟫

In the `∀` cases the Agda shifts `α` and `R` under the binder
(`Fin.suc α`, `⇑ᵗ R`).  The function case swaps to the other
generator on the domain, which is where the polarity flips.  The
generated coercions are built from `id`, `→`, `∀` and the seals at
`α` only, with no `;`.  The generator walks the whole type, so where
`α` does not occur it leaves proxies such as `id_ℕ → id_ℕ` rather than
one identity at `ℕ ⇒ ℕ`, which `⇝` does not have (`id` is at atoms
only).

Both are polymorphic in the mode `μ`, with an instance argument
`μ ‼ α ≡ X♯`, because the domain of `→` is checked at `flipᵐ μ`.  The
compiler builds the reveal at `sealᵐ` (`〖 α , R ↑ B 〗♯`).

Examples:

    (α ⇒ α)⟪α↑ℕ⟫  =  α♯ → α♭  :  α ⇒ α ⇝ ℕ ⇒ ℕ

    (∀Y. α ⇒ Y ⇒ α)⟪α↑ℕ⟫  =  ∀Y. (α♯ → id_Y → α♭)

* `〖_,_↑_〗` [Coercion.agda:435](../Coercion.agda)
* `makeConceal` [Coercion.agda:447](../Coercion.agda)
* `〖_,_↑_〗♯` [Coercion.agda:461](../Coercion.agda)
* `B[α:=R]`: `replaceTy` [Coercion.agda:425](../Coercion.agda)

## Values

    Value V, W  ::=  λx. N | ΛX. V | $κ | V ⟨ c ⟩   if c is inert
    Inert c     ::=  id_G ; G! | c → d | ∀X. c | νX. c   (c GenSafe)
                   | α♯

A sealed value `V ⟨ α♯ ⟩` is a value (c26's canonical form at a name);
`V ⟨ α♭ ⟩` is not, and neither is `V ⟨ ν̅X. c ⟩`, which steps to a
binder (`β-ν̅`).  `να:=A. L α ⟨ c ⟩` and `V α` are never values.

* `Value` [CastTerms.agda:95](../CastTerms.agda)
* `Inert` [CastTerms.agda:67](../CastTerms.agda)

## GenSafe

    GenSafe c   ::=  c → d | ∀X. c | νX. c (c GenSafe)

`GenSafe` is the body of a suspended `νX`: it keeps a check that could
fail (a projection) and an allocation (a `ν̅`) out from under it, so
that the instantiation `(V ⟨ νX. c ⟩) α —→ V ⟨ c[X:=α] ⟩` neither
fails nor allocates, and its result is a value.  Example of what it
excludes: with a body `ν̅γ. d`,

    (V ⟨ νX. ν̅γ. d ⟩) α  —→  V ⟨ ν̅γ. d[X:=α] ⟩  —→  να′:=★. …

would allocate inside an instantiation
([step2-paper-check.md](step2-paper-check.md), Section 6, attempt 2).
`GenSafe` excludes it (the plan's "Departures"; c26's narrowing
grammar `i ::= g | να.i`, line 3195, excludes it too).

The compiler never produces such a body: its casts are in GTSFImp's
eager normal form (Section 7), in which a `gen` body is `c ↦ d`,
`∀ᶜ c` or `gen g`; `eager` swaps `gen (inst d)` to `inst (gen d̃)`.
Example: the evidence `gen X. inst Y. (？Y ↦ ？X)`, of type
`∀Y. Y ⇒ ★ ∼ ∀X. ★ ⇒ X`, becomes `inst Y. gen X. (…)`, whose embedding
`ν̅Y. νX. (…)` allocates at the cast, as c26's narrowing normal form
`ν̅β.…;να.…` does.

* `GenSafe` [Coercion.agda:343](../Coercion.agda)

## Validity (Σ ⊢♯ c)

`Σ ⊢♯ c` is structural, as c26's `Σ ⊆ Γ`:

* every seal agrees with the store: `Σ ∋ α ⦂ R` for `α ♯ R` and
  `α ♭ R`;
* under `∀X` and `νX` the store is lifted (`X` has no entry); under
  `ν̅X` it binds `X := ★`;
* the body of every `νX. c` is `GenSafe`.

Example: `Σ ⊢♯ ν̅X. (X♯ → X♭)` holds for every store `Σ`, since the
body's store `Σ, X := ★` agrees with the seals `X ♯ ★` and `X ♭ ★`;
`νX. ν̅Y. d` is valid in no store, since its `ν` body is not
`GenSafe`.

Since `GenSafe` is part of validity, the
risk "is `GenSafe` preserved by `(V ⟨ νX. c ⟩) α —→ V ⟨ c[X:=α] ⟩`"
reduces to carrying the body's validity along (Section 15, R1).

The compiler's coercions are valid in every store
(`⌈⌉-valid` [proof/Coercion.agda:226](../proof/Coercion.agda)): the
seals that `⌈ eager e ⌉` introduces are at `ν̅`-bound variables, which
the body's store binds to `★`
(`SealOK` [proof/Coercion.agda:66](../proof/Coercion.agda)).  An
inserted cast must be eager to be valid: the non-eager
`gen X. inst Y. (？Y ↦ ？X)` embeds to `νX. ν̅Y. …`, whose `ν` body is not
`GenSafe`.

* `_⊢♯_` [Coercion.agda:365](../Coercion.agda)
* `Σ ∋ α ⦂ R`: `_∋_⦂_` [TyStore.agda:32](../TyStore.agda)

## Typing (⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A)

A cast-calculus context `⟨ Δ , Σ , Γ ⟩` has three parts: the type
context `Δ`; a store `Σ` with one entry per type variable of `Δ`
(`TyStore Δ`); and a term context `Γ` over `Δ`, as in the source.
Going under `ΛX` adds `X` to `Δ` and a lifted entry `X` to `Σ`
(`⇑ᵉᵗ`), while an allocation adds `α` to `Δ` and `α := A` to `Σ`
(`_,ˢ_`); in the Agda both also shift `Γ`.  In the rules below
`Γ ⊢ M ⦂ A` abbreviates `⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A`.

* `Ctx` [CastTerms.agda:107](../CastTerms.agda),
  `⇑ᵉᵗ` [CastTerms.agda:128](../CastTerms.agda),
  `_,ˢ_` [CastTerms.agda:124](../CastTerms.agda)
* store entries: `store-lift` [TyStore.agda:19](../TyStore.agda),
  `store-bind` [TyStore.agda:24](../TyStore.agda)

The rules that differ from System F
(`_⊢_⦂_` [CastTerms.agda:139](../CastTerms.agda)):

    Γ ⊢ M ⦂ A    c : μ ⊢ A ⇝ B    Σ ⊢♯ c
    ------------------------------------ (⊢⟨⟩)
    Γ ⊢ M ⟨ c ⟩ ⦂ B

    Value V    ⟨ Δ, X , Σ, X , Γ ⟩ ⊢ V ⦂ A
    ------------------------------------- (⊢Λ)
    Γ ⊢ ΛX. V ⦂ ∀X. A

    Γ ⊢ L ⦂ ∀X.C    c : μ ⊢ C[X:=α] ⇝ B    (Σ, α := A) ⊢♯ c
    ------------------------------------------------------- (⊢ν)
    Γ ⊢ να:=A. L α ⟨ c ⟩ ⦂ B                   α not free in B

    ⟨ Δ , Σ , ∅ ⟩ ⊢ V ⦂ ∀X.C    Value V
    ---------------------------------------- (⊢•)
    ⟨ Δ, α , Σ, α := A , Γ ⟩ ⊢ V α ⦂ C[X:=α]

    ------------------- (⊢blame)
    Γ ⊢ blame ⦂ A

A cast carries its own mode environment `μ`, which the rule does not
check against anything.  Example: the binder of Section 5's "Syntax"
is typed by `⊢ν` with `C = X ⇒ X`, `B = ℕ ⇒ ℕ`, and
`(Σ, α := ℕ) ⊢♯ α♯ → α♭`, whose seals have representation `ℕ`.

* `⊢ν` [CastTerms.agda:164](../CastTerms.agda)
* `⊢•` [CastTerms.agda:173](../CastTerms.agda)

Notes on the rules:

* `⊢•` types `V α` only in a store whose newest entry is `α`, and only
  for a closed `V`.  Its conclusion's context is not a variable, so the
  typing judgment's context is an index rather than a parameter.
* `Λ`-bound variables have no store entry (`store-lift`), as before.
* `⊢ν` takes "α not free in `B`" as an equation premise `D ≡ ⇑ᵗ B`
  (for `c : μ ⊢ C ⇝ D`) rather than the index `⇑ᵗ B`, so that renaming
  and the `ξ-ν` case of preservation can supply the equation
  (`renameᵗ-shift`) instead of matching on a shifted type.  Example: in
  the binder above `D = ℕ ⇒ ℕ` at `suc Δ`, which is `⇑ᵗ (ℕ ⇒ ℕ)`.

## Renaming type variables

An allocation makes every existing term a term over a longer type
context.  In the Agda that changes de Bruijn indices, so the term is
renamed.  A term is renamed only along an *order-preserving embedding*
`ρ : Δ ↪ᵗ Δ′`, built from the newest variable down:

    empty   : 0 ↪ᵗ 0
    keep ρ  : suc Δ ↪ᵗ suc Δ′    if ρ : Δ ↪ᵗ Δ′
    skip ρ  : Δ ↪ᵗ suc Δ′        if ρ : Δ ↪ᵗ Δ′

`keep ρ` sends the newest variable to the newest one, and `skip ρ` sends
no variable to the newest one.  As a function on variables
(`toRenameᵗ`):

    (keep ρ) 0        =  0
    (keep ρ) (suc X)  =  suc (ρ X)
    (skip ρ) X        =  suc (ρ X)

The identity `id↪ᵗ` keeps every variable, and the *shift*
`wk↪ᵗ = skip id↪ᵗ : Δ ↪ᵗ suc Δ` makes room for one new variable.

`renameᵗᵐ ρ : Term Δ → Term Δ′` applies `ρ` to every type variable of a
term.  Written `ρ M` here, with `ρ A` and `ρ c` for the renaming of
types (`renameᵗ`) and coercions (`renameᵐ⇝`), it is

    ρ x                         =  x
    ρ (ƛ N)                     =  ƛ (ρ N)
    ρ (L · M)                   =  (ρ L) · (ρ M)
    ρ (Λ V)                     =  Λ ((keep ρ) V)
    ρ (ν:= A ∙ L ⟨ c ⟩)         =  ν:= (ρ A) ∙ (ρ L) ⟨ (keep ρ) c ⟩
    (keep ρ) (V •)              =  (ρ V) •
    (skip ρ) (V •)              =  blame
    ρ ($ κ)                     =  $ κ
    ρ (L ⊕[ op ] M)             =  (ρ L) ⊕[ op ] (ρ M)
    ρ (M ⟨ c ⟩)                 =  (ρ M) ⟨ ρ c ⟩
    ρ blame                     =  blame

Types and coercions are renamed the same way, with `keep ρ` under each
binder (`∀X`, and `∀X. c`, `νX. c`, `ν̅X. c`); a seal `α ♯ R` becomes
`(ρ α) ♯ (ρ R)`.  The shift of a term is `⇑ᵗᵐ M = renameᵗᵐ wk↪ᵗ M`, and
of a type `⇑ᵗ A`.

The two clauses for `V •` differ because `V •` can only mean "`V` at the
newest variable".  `keep ρ` leaves the newest variable newest, so the
result is again of that form.  After `skip ρ` the variable that `V` is
applied to is no longer the newest, and no term says that; the clause
returns `blame` only to make renaming total.

Example: let `V : Term 1`, so that `V • : Term 2` applies `V` to
variable 0.  Both embeddings below go from 2 variables to 3:

    renameᵗᵐ (keep wk↪ᵗ) ((V •) ⟨ id_0 ⟩)  =  ((⇑ᵗᵐ V) •) ⟨ id_0 ⟩
    renameᵗᵐ wk↪ᵗ        ((V •) ⟨ id_0 ⟩)  =  blame ⟨ id_1 ⟩

The first puts the new variable below the newest one; the second, the
shift, puts it on top.

Reduction renames terms in three places (Section 6), each time by the
shift: when one part of a term allocates, the congruence rules shift the
parts that did not step; `β-ν•` shifts `W`; and `β` shifts the argument
when it substitutes under a `Λ`.  With names, as in most of this file,
all three are invisible: the old names stay as they are, and the new one
is fresh.

* `_↪ᵗ_` [Consistency.agda:634](../Consistency.agda),
  `toRenameᵗ` [Consistency.agda:639](../Consistency.agda),
  `wk↪ᵗ` [Consistency.agda:649](../Consistency.agda)
* `renameᵗ` [Types.agda:315](../Types.agda)
* `rename⇝` [Coercion.agda:286](../Coercion.agda),
  `renameᵐ⇝` [Coercion.agda:322](../Coercion.agda)
* `renameᵗᵐ` [CastTerms.agda:205](../CastTerms.agda),
  `⇑ᵗᵐ` [CastTerms.agda:222](../CastTerms.agda)

## No RuntimeOK

GTSF's preservation needs an invariant `RuntimeOK` that excludes terms
in which a `V α` is not at the newest name.  GTSFNu does without it.
Example: typing alone does not exclude

    (να′:=B. L α′ ⟨ e ⟩) · (V α)

which is typed (both parts under the store whose newest name is `α`),
but whose left allocation shifts the right `V α` off the newest name.
The shift is `skip id↪ᵗ`, and `renameᵗᵐ (skip ρ) (V •) = blame`
("Renaming type variables" above), so that step is

    … · (V α)  —→[α′:=B]  … · blame

which is typed, and preservation holds without `RuntimeOK`.  Compiled
terms contain no `•`, and their runs never form such a term (a `•` is
created only at the redex of `ν-step`), so this `blame` is never
reached.


# 6. Reduction

## Pure reduction (M —→ N)

`_—→_` [Reduction.agda:181](../Reduction.agda):

    $κ ⊕[op] $κ′              —→  $κ″                           (δ-⊕)
    (λx. N) · V               —→  N[x:=V]                       (β)
    V ⟨ id A ⟩                —→  V                             (β-id)
    (V ⟨ c → d ⟩) · W         —→  (V · (W ⟨ c ⟩)) ⟨ d ⟩         (β-⇒)
    V ⟨ c ; G! ⟩              —→  V ⟨ c ⟩ ⟨ (id G) ; G! ⟩       (ground)
                                    if c : A ⇝ G and A ≠ G
    V ⟨ G? ; c ⟩              —→  V ⟨ G? ; (id G) ⟩ ⟨ c ⟩       (expand)
                                    if c : G ⇝ B and G ≠ B
    V ⟨ G! ⟩ ⟨ G? ⟩           —→  V                             (tag-untag)
    V ⟨ G! ⟩ ⟨ H? ⟩           —→  blame         if G ≠ H        (tag-untag-bad)
    V ⟨ bot-intro ⟩           —→  blame                         (blame-bot-intro)
    V ⟨ α♯ ⟩ ⟨ α♭ ⟩           —→  V                             (seal-unseal)
    (ΛX. V) α                 —→  V[X:=α]                       (β-Λ•)
    (W ⟨ ∀X. c ⟩) α           —→  (W α) ⟨ c[X:=α] ⟩             (β-∀•)
    (W ⟨ νX. c ⟩) α           —→  W ⟨ c[X:=α] ⟩                 (β-ν•)
    W ⟨ ν̅X. c ⟩               —→  να:=★. W α ⟨ c[X:=α] ⟩        (β-ν̅)

plus blame propagation: `blame-·₁`, `blame-·₂`, `blame-⟨⟩`,
`blame-⊕₁`, `blame-⊕₂`, and

    να:=A. blame α ⟨ c ⟩      —→  blame                         (blame-ν)

`β-⇒` and `β-id` also run the generated coercions, whose `→` and `id`
are those of every coercion.  None of the instantiation rules
(`β-Λ•`, `β-∀•`, `β-ν•`) substitutes: `c[X:=α]` is the body itself
(Section 5, "No substitution into coercions").  There is no rule for
`blame α`: `V α` always applies a value.

Tags at variables are compared by name: `tag-untag-bad` covers
`V ⟨ α! ⟩ ⟨ β? ⟩` with `α ≠ β`.

* `β-Λ•` [Reduction.agda:292](../Reduction.agda)
* `β-∀•` [Reduction.agda:297](../Reduction.agda)
* `β-ν•` [Reduction.agda:304](../Reduction.agda)
* `β-ν̅` [Reduction.agda:277](../Reduction.agda)
* `blame-ν` [Reduction.agda:286](../Reduction.agda)
* `seal-unseal` [Reduction.agda:248](../Reduction.agda)
* the other rules: `δ-⊕` [Reduction.agda:183](../Reduction.agda),
  `β` [Reduction.agda:188](../Reduction.agda),
  `β-id` [Reduction.agda:193](../Reduction.agda),
  `β-⇒` [Reduction.agda:198](../Reduction.agda),
  `ground` [Reduction.agda:206](../Reduction.agda),
  `expand` [Reduction.agda:215](../Reduction.agda),
  `tag-untag` [Reduction.agda:224](../Reduction.agda),
  `tag-untag-bad` [Reduction.agda:233](../Reduction.agda),
  `blame-bot-intro` [Reduction.agda:242](../Reduction.agda)

## Store-changing reduction (M —→[ χ ] N)

A step carries a store change

    χ  ::=  keep | α := A

where `α := A` allocates the type variable `α`, which must be fresh
(not in `Δ`), and binds it to `A` in the store.  The change names the
variable, and the result of the step refers to it.  In the Agda the
change is `bind A`, with no name: the new variable is always de Bruijn
index 0 and the old parts are shifted.
`_—→[_]_` [Reduction.agda:334](../Reduction.agda):

    M —→ N
    -------------- (pure-step)
    M —→[keep] N

    να:=A. V α ⟨ c ⟩  —→[α:=A]  (V α) ⟨ c ⟩                  (ν-step)

    L —→[χ] L′
    ------------------------------------------- (ξ-ν)
    να:=A. L α ⟨ c ⟩  —→[χ]  να:=A. L′ α ⟨ c ⟩

and the congruence rules `ξ-·₁`, `ξ-·₂`, `ξ-⟨⟩`, `ξ-⊕₁`, `ξ-⊕₂`,
which carry `χ` (in the Agda they, and `ξ-ν`, also shift the parts
that did not step).  There is no congruence for `V α`.

`ν-step` is the only rule that allocates.

* `ν-step` [Reduction.agda:382](../Reduction.agda)
* `ξ-ν` [Reduction.agda:388](../Reduction.agda)
* store changes `χ`: `StoreChange` [Reduction.agda:38](../Reduction.agda)
* the shifts by `χ`: `χ ▷ˢ Σ` is `applyStore` [Reduction.agda:42](../Reduction.agda),
  `χ ▷ᵗ A` is `applyTy` [Reduction.agda:53](../Reduction.agda),
  `χ ▷ᵀ M` is `applyTerm` [Reduction.agda:68](../Reduction.agda),
  `χ ▷ᶜ c` is `applyCoercion` [Reduction.agda:83](../Reduction.agda)

Design point: instantiation (`β-Λ•`, `β-∀•`, `β-ν•`) allocates
nothing, never blames and never runs a check; every check sits outside
a suspended `νX` (`GenSafe`), and so does every `ν̅`.  The binder
allocates, once per type application of the source; a `ν̅` cast
becomes a binder (`β-ν̅`) and allocates once per cast.

## Allocation at the binder only

Example (the less precise program of the plan's example, O1): `G`
computes to `V = (λy. y) ⟨ να. α! → α? ⟩`, which is then cast to
`★ → ★` by `ν̅α. α♯ → α♭`:

    V ⟨ ν̅α. α♯ → α♭ ⟩
    —→          να:=★. V α ⟨ α♯ → α♭ ⟩                            β-ν̅
    —→[β₁:=★]   (V β₁) ⟨ β₁♯ → β₁♭ ⟩                              ν-step
    —→          (λy. y) ⟨ β₁! → β₁? ⟩ ⟨ β₁♯ → β₁♭ ⟩                β-ν•

One allocation, made by the binder.  The instantiation
`(V ⟨ να. c ⟩) β₁ —→ V ⟨ c[α:=β₁] ⟩` allocates nothing, so a re-run of
it from any world arrives at the program's own value (Section 10,
"Replay: the right may allocate first").

A type application in the more precise program:

    (να:=ℕ. (ΛX. λx. x) α ⟨ α♯ → α♭ ⟩) · 3
    —→[α:=ℕ]  ((ΛX. λx. x) α) ⟨ α♯ → α♭ ⟩ · 3             ν-step
    —→  (λx. x) ⟨ α♯ → α♭ ⟩ · 3                           β-Λ•
    —→  ((λx. x) · 3 ⟨ α♯ ⟩) ⟨ α♭ ⟩                       β-⇒
    —→  3 ⟨ α♯ ⟩ ⟨ α♭ ⟩                                   β
    —→  3                                                 seal-unseal

With two type applications, `(ΛX. ΛY. λx:X. x) [ℕ] [𝔹] 3`, the run
allocates twice, once per binder, and the generated `∀Y. (α♯ → α♭)` is
instantiated by `β-∀•`, which allocates nothing.

*History.*  Step 1a ran GTSFImp's rules, in which instantiation
allocated: O1's cast allocated twice (`β₁ := ★` by `β-inst`, then
`β₂ := β₁` by `β-gen` inside the instantiation), and the two type
applications above three times.  A `∀` clause that re-ran such an
instantiation allocated in a world it did not choose, which is why
GTSFImp needs replay for O1.  The runs of `genExample`, `instExample`
and `blameExample` (below) took 6, 11 and 20 steps in Step 1a; they
take 7, 7 and 18 now.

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
changes: inside `ΛX`, a type application at `X` compiles to a binder
`νβ:=X. …`, and if `X` is instantiated at `α` the binder allocates
`β := α` (c26's Example 19).  `M —↠ N` means `M —↠[ χs ] N` for some
`χs`; the Agda writes that existential out, and its own
`_—↠_` [Reduction.agda:321](../Reduction.agda) is for pure steps only.

* `_—↠[_]_` [Reduction.agda:405](../Reduction.agda)
* store changes `χs`: `StoreChanges` [Reduction.agda:123](../Reduction.agda);
  the shifts by `χs`: `χs ▶ˢ Σ` is `applyStores` [Reduction.agda:132](../Reduction.agda),
  `χs ▶ᵗ A` is `applyTys` [Reduction.agda:141](../Reduction.agda),
  `χs ▶ᵀ M` is `applyTerms` [Reduction.agda:147](../Reduction.agda)

## A worked trace: sealing and unsealing through `νX`

The program from Section 1 (`genExample` [Example.agda:169](../Example.agda)),
with `c = α! → ？α` after the instantiation:

       (να:=ℕ. ((λx. x) ⟨ νX. (X! → ？X) ⟩) α ⟨ α♯ → α♭ ⟩) · 42
    —→[α:=ℕ]  (((λx. x) ⟨ νX. … ⟩) α ⟨ α♯ → α♭ ⟩) · 42          ν-step
    —→  ((λx. x) ⟨ c ⟩ ⟨ α♯ → α♭ ⟩) · 42                       β-ν•
    —→  (((λx. x) ⟨ c ⟩) · 42 ⟨ α♯ ⟩) ⟨ α♭ ⟩                    β-⇒
    —→  (((λx. x) · 42 ⟨ α♯ ⟩ ⟨ α! ⟩) ⟨ ？α ⟩) ⟨ α♭ ⟩            β-⇒
    —→  42 ⟨ α♯ ⟩ ⟨ α! ⟩ ⟨ ？α ⟩ ⟨ α♭ ⟩                         β
    —→  42 ⟨ α♯ ⟩ ⟨ α♭ ⟩                                       tag-untag
    —→  42                                                     seal-unseal

The `νX` variable stays in the cast as a runtime tag `α`; the
binder's reveal seals the argument at `α` (negative position) and
unseals the result (positive position).  Agda checks the rule at every
step (`genExample-rules` [Example.agda:287](../Example.agda), using
`evalRules` in [Eval.agda](../Eval.agda)).

## A worked trace: `ν̅X` seals at `★`

From `instExample` [Example.agda:146](../Example.agda), with
`f = ΛX. λx. x`, `v = 42 ⟨ ℕ! ⟩` and the seals `α ♯ ★`, `α ♭ ★`:

       ((f ⟨ ν̅X. (X♯ → X♭) ⟩) · v) ⟨ ？ℕ ⟩
    —→  ((να:=★. f α ⟨ α♯ → α♭ ⟩) · v) ⟨ ？ℕ ⟩                  β-ν̅
    —→[α:=★]  (((f α) ⟨ α♯ → α♭ ⟩) · v) ⟨ ？ℕ ⟩                 ν-step
    —→  (((λx. x) ⟨ α♯ → α♭ ⟩) · v) ⟨ ？ℕ ⟩                     β-Λ•
    —→  (((λx. x) · v ⟨ α♯ ⟩) ⟨ α♭ ⟩) ⟨ ？ℕ ⟩                     β-⇒
    —→  v ⟨ α♯ ⟩ ⟨ α♭ ⟩ ⟨ ？ℕ ⟩                                  β
    —→  v ⟨ ？ℕ ⟩                                                seal-unseal
    —→  42                                                      tag-untag

The `ν̅X` variable is represented only by seals at `★`: the `ℕ` tag
passes through the abstract boundary, and the final projection
succeeds (`GTSFImp/Rationale.md`, "Instantiation closes consistency at
star").  Agda checks the rule at every step
(`instExample-rules` [Example.agda:291](../Example.agda)).

## A worked trace: a non-parametric function blames

From `blameExample` [Example.agda:221](../Example.agda): the
non-parametric `λx. λy. y : ★ ⇒ ★ ⇒ ★`, cast to `∀X.∀Y. X ⇒ Y ⇒ X` and
run at `[ℕ] [𝔹] 42 true`, returns its second argument, which carries
`Y`'s tag; the result projection checks `X`'s tag, and `tag-untag-bad`
blames.  With `F = (λx. λy. y) ⟨ νX. νY. (X! → Y! → ？X) ⟩`,
`r₁ = ∀Y. (α♯ → id_Y → α♭)` and `r₂ = id_ℕ → β♯ → id_ℕ` (the two
binders' reveals):

       ((νβ:=𝔹. (να:=ℕ. F α ⟨ r₁ ⟩) β ⟨ r₂ ⟩) · 42) · true
    —→[α:=ℕ]  ((νβ:=𝔹. ((F α) ⟨ r₁ ⟩) β ⟨ r₂ ⟩) · 42) · true    ν-step
    —→  ((νβ:=𝔹. (F₁ ⟨ r₁ ⟩) β ⟨ r₂ ⟩) · 42) · true             β-ν•
          where F₁ = (λx. λy. y) ⟨ νY. (α! → Y! → ？α) ⟩
    —→[β:=𝔹]  (((F₁ ⟨ r₁ ⟩) β) ⟨ r₂ ⟩ · 42) · true              ν-step
    —→  (((F₁ β) ⟨ α♯ → id_β → α♭ ⟩) ⟨ r₂ ⟩ · 42) · true        β-∀•
    —→  ((λx. λy. y) ⟨ α! → β! → ？α ⟩ ⟨ α♯ → id_β → α♭ ⟩
          ⟨ r₂ ⟩ · 42) · true                                  β-ν•
    —↠  ((λy. y) ⟨ β! → ？α ⟩ ⟨ id_β → α♭ ⟩ ⟨ β♯ → id_ℕ ⟩)
          · true                                    β-⇒ β-id β-⇒ β-⇒ β
    —↠  true ⟨ β♯ ⟩ ⟨ β! ⟩ ⟨ ？α ⟩ ⟨ α♭ ⟩ ⟨ id_ℕ ⟩     β-⇒ β-⇒ β-id β-⇒ β
    —→  blame ⟨ α♭ ⟩ ⟨ id_ℕ ⟩                                  tag-untag-bad
    —↠  blame                                         blame-⟨⟩ blame-⟨⟩

The two binders allocate `α` and `β`, one each; the instantiations
`β-ν•`, `β-∀•`, `β-ν•` allocate nothing.  The seals and tags pass `42`
and `true` in, and `tag-untag-bad` fires on `true`'s `β` tag against
`？α`.  Agda checks the rule at every step
(`blameExample-rules` [Example.agda:295](../Example.agda)).

## Observations of a run

    Convergesᶜ M      =  M —↠ N for some N that is a value or blame
    Divergesᶜ M       =  not (Convergesᶜ M)
    DivergeOrBlameᶜ M =  every N with M —↠ N is blame or steps
    ConstOrInj ι κ V  =  V is $κ, or V is $κ ⟨ c ! ⟩ injected at ι

* `Convergesᶜ` [Reduction.agda:440](../Reduction.agda)
* `Divergesᶜ` [Reduction.agda:445](../Reduction.agda)
* `DivergeOrBlameᶜ` [Reduction.agda:449](../Reduction.agda)
* `ConstOrInj` [Reduction.agda:458](../Reduction.agda)


# 7. Compilation

`compileᴱ` (`compileᴱ` [Elaborate.agda:44](../Elaborate.agda)) translates a
typing derivation; a cast goes wherever the typing used consistency:

    ⟦ x ⟧                =  x
    ⟦ λx:A. M ⟧          =  λx. ⟦ M ⟧
    ⟦ L ·[ℓ] M ⟧         =  ⟦ L ⟧ · (⟦ M ⟧ ⟨ ⌈ eager (symᶜ e) ⌉ ⟩)
                              (⊢·, e : A ∼ A′)
    ⟦ L ·[ℓ] M ⟧         =  (⟦ L ⟧ ⟨ ⌈ ？(id ★ ↦ id ★) ⌉ ⟩)
                              · (⟦ M ⟧ ⟨ ⌈ eager e ⌉ ⟩)
                              (⊢·★, e : A′ ∼ ★)
    ⟦ ΛX. V ⟧            =  ΛX. ⟦ V ⟧
    ⟦ M [A] ⟧            =  να:=A. ⟦ M ⟧ α ⟨ B⟪α↑A⟫ ⟩      (M : ∀X. B)
    ⟦ κ ⟧                =  $κ
    ⟦ L ⊕[op at ℓ] M ⟧   =  (⟦ L ⟧ ⟨ ⌈ eager e₁ ⌉ ⟩) ⊕[op] (⟦ M ⟧ ⟨ ⌈ eager e₂ ⌉ ⟩)

A type application compiles to c26's binder (`tyApp`
[Elaborate.agda:41](../Elaborate.agda)), whose coercion
`B⟪α↑A⟫ : B[X:=α] ⇝ B[X:=A]` is the generated reveal of Section 5
(c26's `B[α♯]`, lines 2466-2471).  Its seals at `α` have
representation `A`, which the binder's store entry `α := A` validates.
Example: `(ΛX. λx:X. x) [ℕ]` compiles to
`να:=ℕ. (ΛX. λx. x) α ⟨ α♯ → α♭ ⟩`.

Casts are inserted even when trivial (`3 ⟨ id ℕ ⟩`, removed by `β-id`). The cast
on a dynamic operator is always
`dynamic-function-cast` [Elaborate.agda:37](../Elaborate.agda).
Every inserted cast but that one goes through `eager`: an inserted
cast must be eager to be valid (Section 5, "Validity").  Its typing
lemmas, `⊢cast`, `⊢tyApp` and `compileᴱ-value`, are in
`proof/CompileTyping.agda` (`⊢tyApp`
[proof/CompileTyping.agda:40](../proof/CompileTyping.agda)).

Example (as in GTSFImp, `GTSFImp/notes/ParamCounterexample.agda`):

    (λh:∀X. X ⇒ X. h) (ΛX. λx:X. x)
      ~>  (λh. h) · ((ΛX. λx. x) ⟨ ∀X. (id_X → id_X) ⟩)
      —↠  (ΛX. λx. x) ⟨ ∀X. (id_X → id_X) ⟩

The application inserts the reflexive cast at `∀X. X ⇒ X`; the run returns it as
a value
(`pass-result` [GTSFImp/notes/ParamCounterexample.agda:101](../../GTSFImp/notes/ParamCounterexample.agda)).

**Eager normal form.** `eager` (`eager` [EagerCast.agda:117](../EagerCast.agda))
rewrites every `gen Y. inst X. d` to `inst X. gen Y. d`, and the new
cast has the type of the old one (in the Agda, `d` is renamed to
exchange the two de Bruijn variables). Example: the compiled cast
`inst Y. gen Z. ((Z!) ↦ (？Y ↦ Y!)) : ∀Y. ★ ⇒ Y ⇒ Y ∼ ∀Z. Z ⇒ ★ ⇒ ★`
([cast-reachability.md](../../GTSFImp/notes/cast-reachability.md),
row 1). Without it the more precise program could
instantiate a paired variable before the less precise one does
([logrel-dgg.md](../../GTSFImp/notes/logrel-dgg.md), Section 2), and
the embedding of a non-eager cast is not valid (`νX. ν̅Y. …`, Section
5, "GenSafe"). `proof/LR/EagerCast.agda` defines
the predicate `Eager` [proof/LR/EagerCast.agda:45](../proof/LR/EagerCast.agda).

    Theorem (compileᴱ-⊢).  If Δ ∣ Γ ⊢ M ⦂ A then
      ⟨ Δ , Σ , Γ ⟩ ⊢ compileᴱ M⊢ ⦂ A, for every store Σ.

* `compileᴱ-⊢` [CompileTyping.agda:24](../CompileTyping.agda)
* `compileᴱ-⊢-closed` [CompileTyping.agda:30](../CompileTyping.agda)
* `⊢cast` [proof/CompileTyping.agda:31](../proof/CompileTyping.agda),
  `compileᴱ-value` [proof/CompileTyping.agda:46](../proof/CompileTyping.agda),
  `symᶜ` [Consistency.agda:466](../Consistency.agda)


# 8. Type safety and determinism

    Theorem (progress).  If ⟨ Δ , Σ , ∅ ⟩ ⊢ M ⦂ A then M is a value,
      or M —→[ χ ] N for some χ and N, or M = blame.

    Theorem (preservation).  If ⟨ Δ , Σ , ∅ ⟩ ⊢ M ⦂ A and M —→[ χ ] N
      then ⟨ χ ▷ (Δ , Σ) , ∅ ⟩ ⊢ N ⦂ A, where
        keep ▷ (Δ , Σ)    =  (Δ , Σ)
        α:=B ▷ (Δ , Σ)    =  (Δ, α , Σ, α := B).
      (multi-preservation: preservation with —↠[ χs ] for —→[ χ ].)

In the Agda the type is shifted too (`χ ▷ᵗ A`, `χs ▶ᵗ A`); with named
variables it is unchanged, since `α` is fresh.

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
* `χ ▷ (Δ , Σ)`: `applyStore` [Reduction.agda:42](../Reduction.agda); `χs ▶ᵗ A`: `applyTys` [Reduction.agda:141](../Reduction.agda)

Results over different store sizes are compared as dependent pairs, so
no heterogeneous equality is needed.  The imprecision and consistency
properties are in Sections 2 and 3.


# 9. The dynamic gradual guarantee

## Statement

`dynamic-gradual-guarantee` [GradualGuarantee.agda:38](../GradualGuarantee.agda).
Let `μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p` be closed, and `M⊢`, `M′⊢` any typing
derivations. Write `N = compileᴱ M⊢` and `N′ = compileᴱ M′⊢` (the
prime marks the less precise side).

    1. If N —↠ V and V is a value, then N′ —↠ V′ for some value V′,
       and if A = ι then V = $κ and ConstOrInj ι κ V′.
    2. If Divergesᶜ N then Divergesᶜ N′.
    3. If N′ —↠ V′ and V′ is a value, then either N —↠ V for some
       value V (and if B = ι then V = V′ = $κ for some κ), or
       N —↠ blame.
    4. If Divergesᶜ N′ then DivergeOrBlameᶜ N.

The statement observes constants only, not the logical relation, so
the relation stays out of the audit surface.  The relation itself
relates final values at every type
(`RelAt` [proof/LR/Guarantee.agda:250](../proof/LR/Guarantee.agda)).  The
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

Design note: [logrel-dgg.md](../../GTSFImp/notes/logrel-dgg.md).  Its Sections 6.1 to 6.10
are the first paper design; Section 6.11 replaces semantic relations
by descriptors, and GTSFImp's Agda defines that.  GTSFNu's relation is
GTSFImp's with the `∀` clauses changed to quantify over new names
(Step 2 of [plan.md](plan.md)).  Below is what the Agda defines.

## Route

    source precision  --(elaboration-preserves-precision)-->
    cast-calculus precision  --(fundamental)-->
    semantic judgment  --(closedℰ, adequacy)-->  dgg

* `elaboration-preserves-precision` [proof/LR/Meta.agda:57](../proof/LR/Meta.agda)
* `fundamental` [proof/LR/Fundamental.agda:24](../proof/LR/Fundamental.agda)
* `dgg` [proof/LR/Guarantee.agda:438](../proof/LR/Guarantee.agda)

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
`X` beside a right `Y` that nothing pairs, and `rvar` and `link`, a
right variable bound to an existing right name and a left variable
linked to it; they are used only inside the cast lemma.  See "Linked
variables" and "Why `gonly` is kept" below.)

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
(`GTSFImp/notes/denotational-dgg.md`, Section 8, risk 4).

* `Corr` [proof/LR/Precision.agda:43](../proof/LR/Precision.agda)
* `forget` [proof/LR/PrecisionImp.agda:146](../proof/LR/PrecisionImp.agda)
* `back` [proof/LR/PrecisionImp.agda:278](../proof/LR/PrecisionImp.agda)
* `_⊢_⊑_` [proof/LR/Precision.agda:154](../proof/LR/Precision.agda)
* the entries of `Φ`: `X⊑Y` is `pair` [proof/LR/Precision.agda:45](../proof/LR/Precision.agda),
  `X⊑★` is `only` [proof/LR/Precision.agda:46](../proof/LR/Precision.agda),
  `X dead` [proof/LR/Precision.agda:47](../proof/LR/Precision.agda),
  `gonly` [proof/LR/Precision.agda:52](../proof/LR/Precision.agda)
* membership: `(X⊑Y) ∈ Φ` is `_∋_↔_` [proof/LR/Precision.agda:61](../proof/LR/Precision.agda),
  `(X⊑★) ∈ Φ` is `_∋_only` [proof/LR/Precision.agda:78](../proof/LR/Precision.agda),
  `_∋_orphan` [proof/LR/Precision.agda:97](../proof/LR/Precision.agda)
* the rules that bind a variable: `∀⊑∀` [proof/LR/Precision.agda:175](../proof/LR/Precision.agda),
  `∀⊑` [proof/LR/Precision.agda:195](../proof/LR/Precision.agda),
  `∀⊑★` [proof/LR/Precision.agda:211](../proof/LR/Precision.agda)

## Linked variables (`rvar`, `link`, `∀⊑ᴸ`)

Inside the cast lemma a correspondence may also contain a right
variable `Y` bound to a right name that already exists, and left
variables linked to it:

    Φ  ::=  … | Φ, Y rv | Φ, X link Y

* `Y rv` (`rvar Φ` in the Agda): a right variable that no right `∀`
  binds.  The interpretation reads it as a store name that a right
  `ν̅` allocated, at `★`.
* `X link Y` (`link Y Φ`): the left `X` is linked to the `rvar` `Y`, and
  is read as paired with it, so `X ⊑ Y` holds by the rule `X⊑Y`.  It is
  bound by the rule `∀⊑ᴸ`, which is `∀⊑` with the bound variable linked
  to `Y` instead of compared with `★`:

      Φ ∋ Y rv    Φ, X link Y ⊢ A ⊑ B
      ----------------------------- (∀⊑ᴸ)   A not a variable,
      Φ ⊢ ∀X.A ⊑ B                          X occurs in A

Since `X` occurs in `A` and a linked variable is only ever compared
with `Y`, `Y` occurs in `B`, so `B` is neither `★` nor a variable: a
linked `∀` is never below `★` (`∀⊑ᴸ★⊥`), and `∀⊑ᴸ` never meets the
guard `G`.  Links need not be unique (two left binders may be linked
to one `Y`); every link the proof creates comes from one `∀⊑∀`.

Example.  The right program casts
`K′ = ΛY. λx:★. λy:Y. x : ∀Y. ★→Y→★` by `ν̅Y. νY′. (Y′! → Y♯ → ？Y′)`,
which runs at once, allocating `β₁ := ★`, to
`U = P ⟨ νY′. (Y′! → β₁♯ → ？Y′) ⟩` with `P = λx. λy. x : ★ → β₁ → ★`.
The left value is `K = ΛX. ΛZ. λx:X. λz:Z. x : ∀X.∀Z. X→Z→X`.  Before
the cast the two are related at

    ∀⊑ (∀⊑∀ (X⊑★ ⇒ (Z⊑Y ⇒ X⊑★)))     ∀X.∀Z. X→Z→X  ⊑  ∀Y. ★→Y→★

After the right's run, `K` and `P` are related at

    ∀⊑ (∀⊑ᴸ (X⊑★ ⇒ (Z⊑Y ⇒ X⊑★)))     ∀X.∀Z. X→Z→X  ⊑  ★→Y→★

under `Y rv` with `Y` read as `β₁`: `X` is left-only, and every left
instantiation of `Z` is against right values sealed by `β₁`.  Without
`rvar` no correspondence has a right variable that no right `∀`
binds, so this fact cannot be stated (Finding F3 below).  The body of
`∀⊑∀` under `Φ, Z⊑Y` and the body of `∀⊑ᴸ` under `Φ, Y rv, Z link Y`
are the same derivation up to an identity renaming (`pair≅link`).

* `rvar` [proof/LR/Precision.agda:54](../proof/LR/Precision.agda),
  `link` [proof/LR/Precision.agda:56](../proof/LR/Precision.agda)
* `_∋_rv` [proof/LR/Precision.agda:113](../proof/LR/Precision.agda)
* `∀⊑ᴸ` [proof/LR/Precision.agda:203](../proof/LR/Precision.agda)
* `∀⊑ᴸ★⊥` [proof/LR/PrecisionSubst.agda:267](../proof/LR/PrecisionSubst.agda)
* `pair≅link` [proof/LR/LemmaL.agda:168](../proof/LR/LemmaL.agda)

## Where no link occurs (`NoRv`)

No term precision rule creates an `rvar`: links arise only inside the
cast lemma, after a right `ν̅` has run.  `NoRv Φ` says that `Φ` has no
`rvar` and no `link`; it computes (`NoRv (pair Φ) = NoRv Φ`,
`NoRv (rvar Φ) = ⊥`), so at a concrete correspondence it is `⊤` and
is filled in as an instance argument.  The parts that work only
without links take it as a premise: the embedding of two-context
precision into single-context imprecision (`PrecisionImp`'s `embed`,
since an `rvar` has no left variable to embed to), elaboration, the
type application's reveal (`RevealSubst`, `TyAppReveal`,
`CompatTyApp`), `CompatCast` and `fundamental`.  Example: the
guarantee calls `fundamental` at `Φ = []`, where `NoRv [] = ⊤`;
`embed (rvar [])` does not type-check.

* `NoRv` [proof/LR/Precision.agda:130](../proof/LR/Precision.agda)
* `embed` [proof/LR/PrecisionImp.agda:94](../proof/LR/PrecisionImp.agda)

## Uniqueness of two-context derivations

Two-context derivations are unique (`PrecisionUnique.⊑-unique`); the
rules `•⊑•` and `•⊑` need it.  The four `∀` rules `∀⊑∀`, `∀⊑`, `∀⊑ᴸ`
and `∀⊑★` can derive the same types, and each overlap is refuted by
the position of the binder, which occurs in the left body.  Example:
`∀X.X→X ⊑ ∀Y.Y→Y` by `∀⊑∀` puts `Y` at the domain; by `∀⊑` the domain
would hold `★` (`only⊑`), and by `∀⊑ᴸ` a free `Y′` (`at-unique`: 0 is
not `suc Y′`).

With links, a right variable may have several partners, so reading a
left variable off a right occurrence (`pair←`, in `Positions` and
`GroundAgree`) takes `Sole Φ X Y`: `X` is `Y`'s only partner and `Y`
is not an `rvar`.  Example: under `link Y (link Y Φ)` both 0 and 1 are
partners of `Y`.  Every caller passes `sole-here` at `pair Φ`.

* `Sole` [proof/LR/GroundAgree.agda:292](../proof/LR/GroundAgree.agda)
* `⊑-unique` [proof/LR/PrecisionUnique.agda:94](../proof/LR/PrecisionUnique.agda),
  `sole-here` [proof/LR/GroundAgree.agda:295](../proof/LR/GroundAgree.agda),
  `pair←` [proof/LR/GroundAgree.agda:333](../proof/LR/GroundAgree.agda),
  `only⊑` [proof/LR/Positions.agda:265](../proof/LR/Positions.agda),
  `at-unique` [proof/LR/Positions.agda:89](../proof/LR/Positions.agda)

## Why `gonly` is kept

`gonly` (a left-only `X` beside a right `Y` that nothing pairs) and
`rvar` both add a right variable that no `∀⊑∀` pairs, but they read it
differently: `gonly`'s right variable reads as `★` (`Desc`'s orphan
condition, `lookup envR Y ≡ ★`), an `rvar` as a sealed store name of
mode `X♯` (`CastHyp`'s `rvN`).  Example: in case 7 (left `∀ᶜ`, right
`gen`) the right body's variable is bound by the right's `gen` at
mode `★∼X`, for which `rvN`'s `X♯` does not hold.  Merging `gonly`
into `only (rvar Φ)` would save 26 of the relation's 615 code lines
(`gonly`, `↔-gonly`, `only-gonly-here`, `only-gonly`, `rv-gonly`, the
`orphan` membership, two `NoRv` clauses, `Desc`'s orphan condition),
but it is not a renaming: `Case7Gen`'s variable rows would have to be
re-proved against a different invariant.

## Cast-calculus term precision

The judgment is `Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p`: under the
correspondence `Φ` and a context `γ` of entries `x : A ⊑ A′`, `M`
is at least as precise as `M′`, at the types `A ⊑ B` with derivation
`p : Φ ⊢ A ⊑ B`.  The rules `x⊑x`, `ƛ⊑ƛ`, `·⊑·`, `Λ⊑Λ`, `•⊑•`, `κ⊑κ`
and `⊕⊑⊕` are congruences: the left and right terms have the same
form, and the
types are related by the matching precision rule (`Λ⊑Λ` extends `Φ`
with `X⊑Y`).  `•⊑•` relates two type applications, each the binder
that compiles it (`tyApp`, Section 7):

    Φ ∣ γ ⊢ M ⊑ M′ ⦂ ∀X.A ⊑ ∀Y.B ∶ ∀⊑∀ p
    Φ ⊢ T ⊑ T′    r : Φ ⊢ A[X:=T] ⊑ B[Y:=T′]
    ------------------------------------------------------ (•⊑•)
    Φ ∣ γ ⊢ tyApp M A T ⊑ tyApp M′ B T′ ⦂ A[X:=T] ⊑ B[Y:=T′] ∶ r

The premise `r` is a derivation of the substituted types.  Any one
will do: two-context derivations are unique ("Uniqueness of
two-context derivations" below), so `r` is the derivation that the
substitution lemma builds from `p` and `T ⊑ T′`.  Example: at
`T = T′ = ℕ` both sides are `να:=ℕ. M α ⟨ A⟪α↑ℕ⟫ ⟩`.  The other four
rules are not congruences.

A `Λ` on the left alone, at `∀⊑` (the term-level counterpart of the
type rule `∀⊑`):

    Φ, X⊑★ ∣ γ ⊢ V ⊑ N′ ⦂ A ⊑ B ∶ p
    ------------------------------------- (Λ⊑)   V a value,
    Φ ∣ γ ⊢ ΛX. V ⊑ N′ ⦂ ∀X.A ⊑ B ∶ ∀⊑ p          A not a variable,
                                                  X occurs in A

A type application on the left alone, at a type `T ⊑ ★`:

    Φ ∣ γ ⊢ M ⊑ M′ ⦂ ∀X.A ⊑ B ∶ ∀⊑ p
    Φ ⊢ T ⊑ ★    r : Φ ⊢ A[X:=T] ⊑ B
    ---------------------------------------------- (•⊑)
    Φ ∣ γ ⊢ tyApp M A T ⊑ M′ ⦂ A[X:=T] ⊑ B ∶ r

As in `•⊑•`, the premise `r` is the one derivation of its types.
Casts on both sides, at any eager casts whose types are related; the
conclusion's derivation is the premise `r`, and `p` does not appear in
it:

    Φ ∣ γ ⊢ M ⊑ M′ ⦂ C ⊑ C′ ∶ p    r : Φ ⊢ A ⊑ A′
    ------------------------------------------------ (⟨⟩⊑⟨⟩)  c : C ∼ A,
    Φ ∣ γ ⊢ M ⟨ ⌈ c ⌉ ⟩ ⊑ M′ ⟨ ⌈ c′ ⌉ ⟩ ⦂ A ⊑ A′ ∶ r     c′ : C′ ∼ A′,
                                                       both eager

A cast on the right alone, only the one that elaboration inserts on an
operator of type `★`:

    Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ ★ ∶ p    r : Φ ⊢ A ⊑ ★ ⇒ ★
    ----------------------------------------------------- (⊑⟨⟩)
    Φ ∣ γ ⊢ M ⊑ M′ ⟨ ⌈ ？(id ★ ↦ id ★) ⌉ ⟩ ⦂ A ⊑ ★ ⇒ ★ ∶ r

The two-sided rule does not relate the casts to each other, only
their types; the cast lemma has to cover every pair of eager casts at
related types.  The casts are evidence `c : C ∼ A` embedded by `⌈_⌉`
(Section 5), so the cast lemma can work by induction on the evidence.

* `_∣_⊢_⊑_⦂_⊑_∶_` [proof/LR/CastPrecision.agda:105](../proof/LR/CastPrecision.agda)
* `Λ⊑` [proof/LR/CastPrecision.agda:132](../proof/LR/CastPrecision.agda)
* `•⊑•` [proof/LR/CastPrecision.agda:141](../proof/LR/CastPrecision.agda)
* `•⊑` [proof/LR/CastPrecision.agda:148](../proof/LR/CastPrecision.agda)
* `⟨⟩⊑⟨⟩` [proof/LR/CastPrecision.agda:168](../proof/LR/CastPrecision.agda)
* `⊑⟨⟩` [proof/LR/CastPrecision.agda:180](../proof/LR/CastPrecision.agda)
* the congruences: `x⊑x` [proof/LR/CastPrecision.agda:108](../proof/LR/CastPrecision.agda),
  `ƛ⊑ƛ` [proof/LR/CastPrecision.agda:113](../proof/LR/CastPrecision.agda),
  `·⊑·` [proof/LR/CastPrecision.agda:118](../proof/LR/CastPrecision.agda),
  `Λ⊑Λ` [proof/LR/CastPrecision.agda:124](../proof/LR/CastPrecision.agda),
  `κ⊑κ` [proof/LR/CastPrecision.agda:155](../proof/LR/CastPrecision.agda),
  `⊕⊑⊕` [proof/LR/CastPrecision.agda:159](../proof/LR/CastPrecision.agda)
* the context `γ`: `PrecCtx` [proof/LR/CastPrecision.agda:54](../proof/LR/CastPrecision.agda),
  `_∋ᵖ_⦂_` [proof/LR/CastPrecision.agda:59](../proof/LR/CastPrecision.agda)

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
  (`ν-step`), at different times and in different numbers.  A world
  records the names each side has allocated, and what a left value
  injected at a name, `W ⟨ α! ⟩`, is related to.  Related values must
  stay related as the programs run on, so the function and `∀` clauses
  quantify over future worlds.
* **New names.**  A `∀` value is related if its instantiations are
  related, as in parametricity.  In GTSFImp (and Step 1a) an
  instantiation could be at any type `T`, so a `∀` clause quantified
  over the relations the bound variable might stand for; with `--safe`
  and no impredicative universe it quantified over codes, syntax that
  names a relation, read below the clause's stage.  In GTSFNu every
  instantiation is at a name, `V α`, and the only values of type `α`
  are sealed, `W ⟨ α♯ ⟩` (c26's canonical forms, line 2690).  So a `∀`
  clause quantifies over new names, and the bound variable's values are
  described by the new left name's entry, syntax read as a store
  name's entry is.
* **Interpretations `δ`.**  `p` has free type variables; `δ` says
  what each one is on each side and which entry describes its values.
* **The guard `G`.**  In `≻` the left's steps are not counted, so a
  left-only step (a projection `？α`, a reveal, an instantiation) must
  take values related at stage `n` to values related at stage `n`.
  Such steps happen at precisions into `★`, and `G` makes the relation
  there read a lower stage, or stage `n` itself on a smaller left term,
  so that the definition stays well founded.

## Replay: the right may allocate first

Replay fixes a problem with an earlier design of worlds, which the
Agda used before replay (`GTSFImp/notes/logrel-dgg.md`, Section 7,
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

* `∀⊑∀`, at `∀X.A ⊑ ∀X.B`: for every future `w′` of `w` and every
  new pair of names, `α` on the left and `β` on the right, added to
  `w′`, the two instantiations at the new names are related terms:

      Vl α             Vr β                   w′ with α, β
       |                |
       | ↠              | ↠
       v                v
      Ul        ⊑      Ur                     a future of it
                (at A ⊑ B, X read by α's entry)

* `∀⊑`, at `∀X.A ⊑ B` with `X` compared with `★` (for example
  `∀X. X⇒X ⊑ ★⇒★`): the right does not instantiate, and each left
  instantiation is related to `Vr` itself:

      Vl α             Vr                     w′ with α
       |                |
       | ↠              | 0
       v                v
      Ul        ⊑      Vr                     a future of it
                (at A ⊑ B, with X ⊑ ★)

In the `∀⊑∀` clause the left and the right instantiate at the same
time, both from `w′`.  The programs need not do that.  A right cast
`ν̅X. c` allocates when the cast runs (`β-ν̅`, `ν-step`), while the
left's matching cast `∀X. c′` is a value and allocates nothing; the
left allocates only at each later type application.  So the right can
allocate a name long before the left allocates its partner.  That
alone needs no replay: a re-run of the right's instantiation that
allocates nothing arrives at the program's own value from any world
(Section 6, "Allocation at the binder only").  Replay is needed when
the re-run allocates, which happens when the instantiation reaches a
`ν̅` under a `∀X` cross.  Example
(`notes/step2-paper-check.md`, "The counterexample"), with
`left ⊑ right`:

    U      =  ΛX. ΛY. λx. λy. x               : ∀X.∀Y. X→Y→X
    left   =  (λf:∀X.∀Y.X→Y→X. (λn:ℕ. f[𝔹][ℕ] true 4) (f[ℕ][𝔹] 3 false))
                ((λg:∀X.∀Y.X→Y→X. g) U)
    right  =  (λf:★→★→★. (λn:★. f true 4) (f 3 false))
                ((λg:∀X.X→★→X. g) U)

The two differ only in types: `∀X.∀Y.X→Y→X ⊑ ∀X.X→★→X` by `∀⊑∀` over
`∀⊑`, and `∀X.∀Y.X→Y→X ⊑ ★→★→★` by `∀⊑` twice.

* Right: passing `U` to `g` casts it by the value cast
  `d = ∀X. ν̅γ. (id_X → γ♯ → id_X)`, giving `W = U ⟨ d ⟩`.  Passing
  `W` to `f` casts it by `ν̅β. (β♯ → id_★ → β♭)`, which runs at once:

      W ⟨ ν̅β. … ⟩
      —→          νβ:=★. W β ⟨ … ⟩                           β-ν̅
      —→[β₁:=★]   (W β₁) ⟨ β₁♯ → id_★ → β₁♭ ⟩                ν-step
      —→          (U β₁) ⟨ ν̅γ. … ⟩ ⟨ … ⟩                      β-∀•
      —→          (ΛY. λx.λy.x) ⟨ ν̅γ. … ⟩ ⟨ … ⟩               β-Λ•
      —→          (νγ:=★. (ΛY. λx.λy.x) γ ⟨ … ⟩) ⟨ … ⟩        β-ν̅
      —→[β₂:=★]   ((ΛY. λx.λy.x) β₂) ⟨ … ⟩ ⟨ … ⟩              ν-step
      —→          W′ = (λx.λy.x) ⟨ id → β₂♯ → id ⟩ ⟨ … ⟩      β-Λ•

  Two names, `β₁` and `β₂`, both allocated before `f` is called; both
  calls of `f` use the one value `W′`.
* Left: `f[ℕ][𝔹]` allocates `α₁ := ℕ` and `α₁′ := 𝔹`; `f[𝔹][ℕ]`
  allocates `α₂ := 𝔹` and `α₂′ := ℕ`.

Inside `λx. λy. x`, the first call has `y = false ⟨ α₁′♯ ⟩` against
the right's `false ⟨ 𝔹! ⟩ ⟨ β₂♯ ⟩`, and the second call has
`y = 4 ⟨ α₂′♯ ⟩` against `4 ⟨ ℕ! ⟩ ⟨ β₂♯ ⟩`.  So the world must give
both `α₁′` and `α₂′` the partner `β₂` (and `α₁`, `α₂` the partner
`β₁`).

**An attempted proof, with the earlier design of worlds.**  The right's
cast `ν̅β. …` against the left's value is a case of the cast lemma (see
"The cast lemma" below).  Its hypothesis, from the fundamental lemma,
is that `U` and `W` are related at `∀X.∀Y.X→Y→X ⊑ ∀X.X→★→X`, a `∀⊑∀`
clause.  Its goal is that `U` and `W′` are related at
`∀X.∀Y.X→Y→X ⊑ ★→★→★`, a `∀⊑` clause: for each left instantiation it
must relate the left's result to `W′`.  To do so the proof uses the
hypothesis at the left's new name and the right's `β₁`, the name `W′`
was built with.  The clause then speaks about the run of `W β₁`
**started from a world the proof picks**.  That is a second run of the
right instantiation: the program never performs it; the clause
quantifies over it.  It reproduces the program's run, and arrives at
`W′`, only if it allocates the name that the program's run allocated,
`β₂`; which name it allocates depends on the world.

The run of `W β₁` has appeared in three worlds:

| run of `W β₁` | right store | allocates | result | `α′`'s partner |
|---|---|---|---|---|
| the program's, at the cast | `[β₁]` | `β₂` | `W′` | (none yet) |
| for `f[ℕ][𝔹]`, from `[α₁] / [β₁]` | `[β₁]` | `β₂` | `W′` | `β₂` |
| for `f[𝔹][ℕ]`, from `[α₁, α₁′] / [β₁, β₂]` | `[β₁, β₂]` | `β₃`, new | `W₃` | `β₃` |

For the first call the proof can pick the world just after the cast's
first allocation, and the re-run is the program's run.  For the second
call the world must contain `β₂`, the partner of `α₁′`, so the re-run
takes the next name `β₃` and relates the left's result to
`W₃ = (λx.λy.x) ⟨ id → β₃♯ → id ⟩ ⟨ … ⟩`, while the program holds
`W′`, which seals at `β₂`.  Renaming `β₃` to `β₂` does not help: `β₂`
is already in the store, so the renaming would merge two names.  In
the earlier design of worlds no world makes the re-run arrive at `W′`.

**The fix: replay.**  The world gets a fourth part: the right
**reservations**, a list of right names that come after the names of
the right store.  A **reserved** name is one that partners may name
but that the right program has not yet allocated.  At an allocation
the right takes the oldest reserved name, and a new name only if none
is reserved.

For the second call the proof now picks a *replay world* `wᵣ`: the
left store and partners of the second call's world, but the right
store as it was when the cast ran, `[β₁]`, with the names the right
allocated since, here `β₂`, reserved.  The table gets a fourth row:

| run of `W β₁` | right store | allocates | result | `α′`'s partner |
|---|---|---|---|---|
| replay, for `f[𝔹][ℕ]`, from `wᵣ` | `[β₁]`, `β₂` reserved | `β₂`, reserved | `W′` | `β₂` |

The replay and the program's run start from the same term, `W β₁`,
and the same right store, `[β₁]`, and both allocate `β₂`.  By
determinism of reduction the replay is then the program's run step for
step, so it arrives at the program's own `W′`, and `α₂′`'s partner is
`β₂`, as the program needs.  Finally, moving the reserved names into
the store gives back a future of the second call's world, and the
transfer lemmas (`ℰ-replay≻ᵛ`, `ℰ-replay≺ᵛ`
[proof/LR/Replay.agda:374](../proof/LR/Replay.agda)) carry the result
there.  The new left name's tag is copied from the hypothesis (Finding
F2 below), so the transfer keeps it.

For this to work, the right names of a world, its store followed by
its reservations, may grow only at their end, so that the oldest
reserved name is the one the original run allocated.

*History.*  In Step 1a replay was needed for more programs, such as
the plan's O1, whose right instantiation allocated (Section 6,
"Allocation at the binder only").  The plan kept replay for the
remaining case (option B of [plan.md](plan.md), Decisions); making a
`ν̅` under a `∀X` cross allocate once, when its cast meets a value,
would remove it, at the price of a departure from c26 (plan, "Later").

* a replay world: `replayW` [proof/LR/Replay.agda:160](../proof/LR/Replay.agda);
  the replayed run: `replaySteps` [proof/LR/Replay.agda:131](../proof/LR/Replay.agda),
  `replay-arrive` [proof/LR/Replay.agda:145](../proof/LR/Replay.agda)

## Worlds

In this section `α` ranges over left store names and `β` over right
names.  A world (`World` [proof/LR/World.agda:124](../proof/LR/World.agda))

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
  *Why:* see Replay above (`GTSFImp/notes/logrel-dgg.md`, Section 7,
  Design (W)).  The Agda keeps instead one list of all the right
  names, `ΔR, ΘR` here (the field `ΔR`, the "scope"), with the right
  store (`storeR`) a prefix of it
  (`Prefix` [proof/LR/World.agda:60](../proof/LR/World.agda)).
* `ΣR`, the right store's contents: a store over `ΔR` (Section 5), in
  which right terms are typed.  *Why:* the cast lemma needs right
  values to be typed.  An ill-typed right value such as `$0` passes
  the `∀⊑∀` clause at low stages, but a right `ν̅` cast on it gets
  stuck.  Typing needs the contents: `V ⟨ β ♭ R ⟩` is typed only
  where the store binds `β := R`.
* `partner` (the field `tag` in the Agda), which gives every
  `α ∈ ΔL` a partner `partner(α)`: how a left value injected at the
  ground `α` relates to a right value of type `★`.
  *Why:* the `★⊑★` clause meets left values `W ⟨ α! ⟩`.  What `W` must
  be related to depends on the instantiation that allocated `α`, not
  on any type in `p`, so the world records it.

A partner is

    Partner  π  ::=  (β, e) | (none, e)

where `e` is an entry that describes the values of `α` (see "Entries
and descriptors", below).

* `(β, e)` is for a name allocated on both sides: the right value is
  injected at the ground `β` too, and the two payloads are related by
  `e`.
* `(none, e)` is for a left-only name: the right value itself is
  related to the left payload by `e`.

The entry also describes the left values sealed by `α`: in the
fundamental lemma a type variable closed by the store name `α` reads
its values by that entry (`FundI`).  "Examples: partners", in the
value relation, works two partners through.

* `Tag` [proof/LR/Desc.agda:114](../proof/LR/Desc.agda)
  (`Partner` here)
* the parts of a world: `ΔL` [proof/LR/World.agda:127](../proof/LR/World.agda),
  `ΔR` is `storeR` [proof/LR/World.agda:130](../proof/LR/World.agda),
  `ΔR, ΘR` is `ΔR` [proof/LR/World.agda:128](../proof/LR/World.agda),
  `pre` [proof/LR/World.agda:131](../proof/LR/World.agda),
  `ΣR` [proof/LR/World.agda:132](../proof/LR/World.agda),
  `partner` is `tag` [proof/LR/World.agda:129](../proof/LR/World.agda)
* an ordinary world: `world` [proof/LR/World.agda:137](../proof/LR/World.agda)

Left terms are over `ΔL` and right terms over `ΔR`; partners, entries
and interpretations may name any right name, of `ΔR, ΘR`.

An **extension** `e : w′ ⊒ w`
(`_⊒_` [proof/LR/World.agda:146](../proof/LR/World.agda)), where
`w′ = ⟨ ΔL′ , ΔR′ , ΘR′ , ΣR′ , partner′ ⟩`, is an injective,
order-preserving renaming `ρL : ΔL → ΔL′` such that

1. `ΔR` is a prefix of `ΔR′`, and `ΔR, ΘR` is a prefix of
   `ΔR′, ΘR′`;
2. `partner′(ρL(α)) = ρL(partner(α))` for every `α ∈ ΔL`;
3. every entry of `ΣR` is an entry of `ΣR′`.

`ρL(−)` renames the left names in a term, type, partner or entry and
leaves the right names alone: the left store may be renamed, while the
right store and the list of all right names only grow at their new
ends.  (The Agda, being de Bruijn, also has renamings `ρR` of all the
right names and `ρS` of the right store;
`Grows` and `Coh` force both to be the inclusions, which are the
identity on names.)  In the Agda condition 1 is `coh` and `grows`, 2 is
`tags≡` and 3 is `ΣR⊒`:
`ρL` [proof/LR/World.agda:149](../proof/LR/World.agda),
`Coh` [proof/LR/World.agda:96](../proof/LR/World.agda),
`Grows` [proof/LR/World.agda:107](../proof/LR/World.agda),
`StoreRen` [proof/LR/World.agda:115](../proof/LR/World.agda).
`ρL` of an entry and of a partner is
`renameEntry` [proof/LR/Desc.agda:172](../proof/LR/Desc.agda),
`renameTag` [proof/LR/Desc.agda:178](../proof/LR/Desc.agda).

*Why each condition.*  Extensions are the futures in which related
values must stay related, so the relation is closed under them.
Condition 2 keeps what old left names relate to, and 3 keeps right
terms typed.  The right grows only at its new end because a replay
allocates the oldest reserved name: if an extension could insert a name
among older ones, the replayed run would allocate a different name than
the one the related value mentions (`GTSFImp/notes/logrel-dgg.md`, Gap G1).

## New names

A `∀` clause adds new names at the newest end of a world `w`: a left
name `α`, variable 0 of the left store, and, when the right
instantiates too, a right name `β`.  The right name is allocated as a
right step allocates (`Step1`
[proof/LR/World.agda:77](../proof/LR/World.agda)): it is the oldest
reserved name (`take`), or a fresh one if none is reserved (`fresh`).
The new names come as records:

* `NewPair w` ([proof/LR/World.agda:182](../proof/LR/World.agda)):
  the right name's binding `Ar`, a type over the right store; the right
  step `stepᴺ : Step1 (pre w) (bind Ar) preᴺ ρᴺ` (not `step`, which
  is `ConvBase`'s constructor); the left name's
  entry `entryᴺ`; and `entry-ok : PairEntry β Ar entryᴺ` (Desc.agda),
  which says that the entry is sealed outermost by `α` on the left and
  by `β` on the right, that the type under `β`'s seal is `β`'s binding,
  and that the entry's core is well formed.
* `NewOnly w` ([proof/LR/World.agda:209](../proof/LR/World.agda)):
  the left name's entry `entryᴼ`, and `only-ok : OnlyEntry entryᴼ`,
  which says that the entry is sealed outermost by `α` and that its
  right values have type `★` (its outermost right wrapper is a tag, or
  it has none and its core relates into `★`).
* `NewLink w T` ([proof/LR/World.agda:230](../proof/LR/World.agda)),
  for the clause of `∀⊑ᴸ` (see "Linked variables"): a left name linked
  to the existing right name `βᴸ` that the linked variable's right type
  `T` names (`isName : T ≡ βᴸ`); the left name's entry `entryᴸ`; and
  `link-ok : PairEntry βᴸ ★ entryᴸ`, an entry sealed outermost by
  `βᴸ` on the right with representation `★`, since an `rvar` stands
  for a name that a `ν̅` allocated.  It asks nothing of the store.

The worlds with the new names are `pairW w np t`
([proof/LR/World.agda:202](../proof/LR/World.agda)), which adds `α`,
tagged `t`, on the left and `β := Ar` on the right, and `leftW w t`
([proof/LR/World.agda:218](../proof/LR/World.agda)), which adds `α`,
tagged `t`, on the left only.  `onlyW w no t` is `leftW w t`: the
left-only clause's world does not read its `NewOnly`, so `allOnly` and
`allLink` extend `w` by the same left name, and only the entry
differs.  The tag `t` is chosen by the producer
of the clause (Finding F2 below).  Their extensions of `w` are
`pairW⊒ w np t` and `onlyW⊒ w no t`
([proof/LR/WorldProps.agda:486](../proof/LR/WorldProps.agda)).

Example: in `(ΛX. λx:X. x) [ℕ]` against itself (both sides
instantiate, `•⊑•`), the binders allocate `α := ℕ` and `β := ℕ`, and
the consumer of the `∀⊑∀` clause gives `np` with `Ar = ℕ` and
`entryᴺ = seals α [] [rseal β] (desc ι⊑ι [] [])`; the producer
(`Λ⊑Λ`) chooses the tag `(just β, entryᴺ)`.

*Why the left name's representation is not recorded:* worlds track no
left store contents, so `PairEntry` constrains only the right
representation.  In the example the entry says nothing about the left
binding `α := ℕ`; the left reveal's unseal `α ♭ ℕ` meets the entry's
left representation `ℕ` because the consumer chose the entry to match.

* `Step1` [proof/LR/World.agda:77](../proof/LR/World.agda),
  `β` is `βᴺ` [proof/LR/World.agda:197](../proof/LR/World.agda),
  `onlyW` [proof/LR/World.agda:223](../proof/LR/World.agda),
  `newTags` [proof/LR/World.agda:174](../proof/LR/World.agda),
  `pairW⊒` [proof/LR/WorldProps.agda:473](../proof/LR/WorldProps.agda),
  `onlyW⊒` [proof/LR/WorldProps.agda:486](../proof/LR/WorldProps.agda)

## Entries and descriptors

An **entry** is syntax that names a relation between left values and
right values: the values of one store name.  The world's partners hold
entries, the interpretations' leaves are entries, and a `∀` clause's
new left name has one.  The **decoding relation** `Vl ⊑ᴾ⟦ e ⟧ Vr`
says which values the entry `e` relates.  It takes a relation `P` for
the entry's core; the value relation (below) says which `P` an entry
uses.  In the Agda the decoding relation is the function `entry` with
its helpers; the table under "In the Agda", at the end of this
subsection, gives the counterpart of each rule.

Entries are over a left store `ΔL` and right names `ΔR, ΘR`, with
`α ∈ ΔL` and `β ∈ ΔR, ΘR`:

    Entry    e  ::=  lseal α S                    an entry
    S            ::=  lseal α S | K                left layers
    RCode    K  ::=  rseal β K | rtag β K | D     right layers
    Desc     D  ::=  desc(p, env, envR)           the core
                  |  atom(A, A′, R)

In the core `desc(p, env, envR)`, `p : Φ ⊢ A ⊑ A′` is a two-context
precision derivation over contexts `Δ` and `Δ′` of its own; `env`
gives each `X ∈ Δ` an entry, and `envR` gives each `Y ∈ Δ′` a type
over `ΔR, ΘR`.

The core `atom(A, A′, R)` holds any `Set`-valued relation `R` between
left values of type `A` and right values of type `A′` that does not read
the world: `atom(ℕ, 𝔹, {(3, true)})` relates `3` to `true`, which no
precision derivation does.  At stage 0 it relates everything, and at
stage `k + 1` it is `R` at stage `k`.  The guarantee's proof never
supplies an `atom`; it makes the relation give parametricity too
(`one-relation.md`).  The rest of this section is about `desc` cores.

The left layers come first.  The two sides are checked independently,
so the order between a left layer and a right layer carries no
meaning; it matches the Agda, which keeps the two kinds of layer in
two lists.

**Types.**  An entry describes left values of type `leftTy(S)` and
right values of type `rightTy(S)`:

    leftTy(lseal α S)  =  α              rightTy(lseal α S)  =  rightTy(S)
    leftTy(rseal β K)  =  leftTy(K)      rightTy(rseal β K)  =  β
    leftTy(rtag β K)   =  leftTy(K)      rightTy(rtag β K)   =  ★
    leftTy(desc(p, env, envR))   =  A[X := leftTy(env(X))]   (X ∈ Δ)
    rightTy(desc(p, env, envR))  =  A′[Y := envR(Y)]         (Y ∈ Δ′)

**Decoding.**  There is one rule per form, named after it:

      Vl ⊑ᴾ⟦ S ⟧ Vr
    ───────────────────────────────────────────── (lseal α)
      Vl ⟨ α ♯ leftTy(S) ⟩  ⊑ᴾ⟦ lseal α S ⟧  Vr

      Vl ⊑ᴾ⟦ K ⟧ Vr
    ───────────────────────────────────────────── (rseal β)
      Vl  ⊑ᴾ⟦ rseal β K ⟧  Vr ⟨ β ♯ rightTy(K) ⟩

      Vl ⊑ᴾ⟦ K ⟧ Vr    c : C ⇝ β
    ───────────────────────────────────────────── (rtag β)
      Vl  ⊑ᴾ⟦ rtag β K ⟧  Vr ⟨ c ! ⟩

      P(D) Vl Vr
    ───────────────────────────────────────────── (core)
      Vl  ⊑ᴾ⟦ D ⟧  Vr

So a proof that an entry relates two values has the shape of the
entry: one rule per layer, and then `P` at the core.

The representation in each seal is the type of the layers under it:
the seal of `lseal α S` hides a value of type `leftTy(S)`, which is
the next left seal's name or the core's left type.  *Why:* a seal
records its representation (`α ♯ R`), and `seal-unseal` fires on
`V ⟨ α ♯ R ⟩ ⟨ α ♭ R′ ⟩` only if `R = R′`, so the rules check
representations: related sealed values then unseal together.

*Why each form.*

* An entry may have several left layers because instantiating at a
  name can seal twice.  Inside `ΛX`, a type application at `X`
  compiles to a binder `νβ:=X. …`; if `X` is instantiated at `α`, the
  binder allocates `β := α`, and an argument of type `α`, already
  `W ⟨ α ♯ R ⟩`, is sealed again at `β`: `(W ⟨ α ♯ R ⟩) ⟨ β ♯ α ⟩`,
  described by `lseal β (lseal α K)`.
* Every entry has at least one left layer, so reading an entry always
  removes a seal from the left value; this keeps the relation well
  founded (see "Well-foundedness").  It can: every instantiation is
  at a name, so every value a `∀` clause's bound variable stands for is
  sealed.
* Right layers include injections (`rtag`) because a left-only
  variable bound by a right `ν` reaches the right as
  `(Wr ⟨ β ♯ R′ ⟩) ⟨ β! ⟩` while the left value is only sealed
  (`GTSFImp/notes/logrel-dgg.md`, Gap D2).

**Well-formedness.**  `WF(D)`, for `D = desc(p, env, envR)` and
`p : Φ ⊢ A ⊑ A′`, holds if

* for every `X⊑Y` in `Φ`, the first right layer of `env(X)` is
  `rseal β` with `envR(Y) = β`: a paired variable is sealed on the
  right too, by the name its right type names;
* for every right variable `Y` of `Φ` that nothing pairs (`gonly`),
  `envR(Y) = ★`.

*Why:* the two conditions make every right type of the core a name or
`★` (a paired variable's right type is the name that seals it), so a
conversion at a fresh name passes over the entry's right values
unchanged; the conversion lemmas need this.  A new pair's entry
(`PairEntry`) and a new left name's entry (`OnlyEntry`, right values
of type `★`, `GTSFImp/notes/logrel-dgg.md`, Gaps D1 and D2) are well formed
(see "New names").

**Examples.**  The shapes of entry, with `D` a core:

    shared name            lseal α (rseal β D)
    left-only name         lseal α D
    after a right ν̅        lseal α (rseal β₁ D)    (core into ★)
    after a right ν        lseal α (rtag β (rseal β D))

Below, each is decoded on the values that the programs of Section 6
produce.  An entry's `P` reads the core by the value relation one
stage down (see "Entries" in the value relation), written `𝒱` here;
`⊑` is `⊑ᴾ` with that `P`.

*1. A shared name.*  Both programs are

    (να:=ℕ. (ΛX. λx. x) α ⟨ α♯ → α♭ ⟩) · 42

The left's binder allocates `α := ℕ`, the right's allocates `β := ℕ`,
and `β-⇒` seals each argument, so inside `λx. x` the left has
`42 ⟨ α ♯ ℕ ⟩` and the right has `42 ⟨ β ♯ ℕ ⟩`.  With
`D = desc(ι⊑ι, ∅, ∅)`:

      𝒱⟦ ι⊑ι ⟧ 42 42
    ──────────────────────────────────────────────────── (core)
      42  ⊑⟦ D ⟧  42
    ──────────────────────────────────────────────────── (rseal β)
      42  ⊑⟦ rseal β D ⟧  42 ⟨ β ♯ ℕ ⟩
    ──────────────────────────────────────────────────── (lseal α)
      42 ⟨ α ♯ ℕ ⟩  ⊑⟦ lseal α (rseal β D) ⟧  42 ⟨ β ♯ ℕ ⟩

The seals' representations are the types of the layers under them:
`ℕ = rightTy(D)` and `ℕ = leftTy(rseal β D)`.  The entry does not
relate `42 ⟨ α ♯ ℕ ⟩` to `7 ⟨ β ♯ ℕ ⟩` (the core fails), nor to
`42 ⟨ β′ ♯ ℕ ⟩` for another name `β′` (the rule `rseal β` needs a
seal at `β`), nor to `42` (no rule removes a right seal that is not
there).

*2. A left-only name.*  The left is the `ν` program of Section 6,

    (να:=ℕ. ((λx. x) ⟨ νX. (X! → ？X) ⟩) α ⟨ α♯ → α♭ ⟩) · 42

and the right does not instantiate: `(λx. x) · (42 ⟨ ℕ! ⟩)`.  The
left allocates `α := ℕ`, and the right allocates nothing.  Inside
`λx. x` the left has `(42 ⟨ α ♯ ℕ ⟩) ⟨ α! ⟩` and the right has
`42 ⟨ ℕ! ⟩`.  The entry relates the left's payload to the whole right
value (why the payload: see "Examples: partners" in the value
relation).  With `D = desc(ι⊑★, ∅, ∅)`, and no right layer:

      𝒱⟦ ι⊑★ ⟧ 42 (42 ⟨ ℕ! ⟩)            (by 𝒮⟦ ι⊑★ ⟧)
    ──────────────────────────────────────────────────── (core)
      42  ⊑⟦ D ⟧  42 ⟨ ℕ! ⟩
    ──────────────────────────────────────────────────── (lseal α)
      42 ⟨ α ♯ ℕ ⟩  ⊑⟦ lseal α D ⟧  42 ⟨ ℕ! ⟩

*3. A right `ν̅`.*  The left is the program of example 1, and the
right is the `ν̅` program of Section 6 with `v = 42 ⟨ ℕ! ⟩`:

    left   (να:=ℕ. (ΛX. λx. x) α ⟨ α♯ → α♭ ⟩) · 42
    right  ((ΛX. λx. x) ⟨ ν̅X. (X♯ → X♭) ⟩) · v

The left allocates `α := ℕ`.  The right allocates `β₁ := ★` (`β-ν̅`,
`ν-step`), and inside `λx. x` it has `v ⟨ β₁ ♯ ★ ⟩`.  With
`D = desc(ι⊑★, ∅, ∅)`, `K₁ = rseal β₁ D` and `e = lseal α K₁`:

      𝒱⟦ ι⊑★ ⟧ 42 v
    ──────────────────────────────────────────────────── (core)
      42  ⊑⟦ D ⟧  v
    ──────────────────────────────────────────────────── (rseal β₁)
      42  ⊑⟦ K₁ ⟧  v ⟨ β₁ ♯ ★ ⟩
    ──────────────────────────────────────────────────── (lseal α)
      42 ⟨ α ♯ ℕ ⟩  ⊑⟦ e ⟧  v ⟨ β₁ ♯ ★ ⟩

The representations are `★ = rightTy(D)` and `ℕ = leftTy(K₁)`.

*4. A right `ν`.*  The left is again the program of example 1, and
the right is the `ν` program of example 2.  The right allocates
`β := ℕ`, and inside `λx. x` it has `(42 ⟨ β ♯ ℕ ⟩) ⟨ β! ⟩`, sealed
and then injected (`β!` is `(id β)!`, so `c = id β : β ⇝ β`).  With
`D = desc(ι⊑ι, ∅, ∅)`, `K₁ = rseal β D`, `K₂ = rtag β K₁` and
`e = lseal α K₂`:

      𝒱⟦ ι⊑ι ⟧ 42 42
    ──────────────────────────────────────────────────── (core)
      42  ⊑⟦ D ⟧  42
    ──────────────────────────────────────────────────── (rseal β)
      42  ⊑⟦ K₁ ⟧  42 ⟨ β ♯ ℕ ⟩
    ──────────────────────────────────────────────────── (rtag β)
      42  ⊑⟦ K₂ ⟧  (42 ⟨ β ♯ ℕ ⟩) ⟨ β! ⟩
    ──────────────────────────────────────────────────── (lseal α)
      42 ⟨ α ♯ ℕ ⟩  ⊑⟦ e ⟧  (42 ⟨ β ♯ ℕ ⟩) ⟨ β! ⟩

*5. A core with its own variables.*  A core may have a type that names
other store names, whose values are described by their own entries.
Both programs are

    (ΛY. λg. (ΛX. λx. x) [Y ⇒ Y] · g) [ℕ] · (λz. z)

with each type application compiled to a binder.  The outer binders
allocate `α₁ := ℕ` and `β₁ := ℕ`, described as in example 1 by
`e₁ = lseal α₁ (rseal β₁ desc(ι⊑ι, ∅, ∅))`.  The outer reveal wraps
the argument `λz. z` in the conceal, giving the left
`gl = (λz. z) ⟨ α₁♭ → α₁♯ ⟩` and the right
`gr = (λz. z) ⟨ β₁♭ → β₁♯ ⟩`.  The inner binders, at `Y := α₁` and
`Y := β₁`, allocate `α₂ := α₁ ⇒ α₁` and `β₂ := β₁ ⇒ β₁`, so the
arguments of the inner `λx. x` are `gl ⟨ α₂ ♯ (α₁ ⇒ α₁) ⟩` and
`gr ⟨ β₂ ♯ (β₁ ⇒ β₁) ⟩`, described by

    e₂  =  lseal α₂ (rseal β₂ D₂)
    D₂  =  desc(⇒⊑⇒ X⊑Y X⊑Y, env = {X ↦ e₁}, envR = {Y ↦ β₁})
           for the derivation X⊑Y ⊢ X ⇒ X ⊑ Y ⇒ Y
    leftTy(D₂)  = (X ⇒ X)[X := leftTy(e₁)] = α₁ ⇒ α₁
    rightTy(D₂) = (Y ⇒ Y)[Y := β₁]         = β₁ ⇒ β₁

The entry `e₂` is a tree: its layers, then the derivation
`⇒⊑⇒ X⊑Y X⊑Y`, with the entry `e₁` at each variable.  The core is
read by `𝒱`, whose clauses follow the derivation, and `𝒱` reads each
variable by decoding its entry, so the proof that `e₂` relates the two
arguments has the same tree shape.  Each node says what it checks:

    lseal α₂             (lseal α₂)  left:  gl ⟨ α₂ ♯ (α₁ ⇒ α₁) ⟩
    └─ rseal β₂          (rseal β₂)  right: gr ⟨ β₂ ♯ (β₁ ⇒ β₁) ⟩
       └─ ⇒⊑⇒            𝒱⟦ ⇒⊑⇒ ⟧ gl gr: for related arguments,
          │                 related results
          ├─ X⊑Y ↦ e₁    the arguments, by decoding e₁:
          │  └─ lseal α₁   (lseal α₁)  left:  42 ⟨ α₁ ♯ ℕ ⟩
          │     └─ rseal β₁  (rseal β₁)  right: 42 ⟨ β₁ ♯ ℕ ⟩
          │        └─ ι⊑ι      (core)  42 and 42
          └─ X⊑Y ↦ e₁    the results, by decoding e₁, as for the
                         arguments

`gl` and `gr` are related: applied to `42 ⟨ α₁♯ ⟩`, `gl` unseals
it (`β-⇒`, `seal-unseal`), returns `42`, and seals the
result, giving `42 ⟨ α₁♯ ⟩`; `gr` does likewise at `β₁`, and `e₁`
relates the two results.  If the right were instead
`(λz. 7) ⟨ β₁♭ → β₁♯ ⟩`, it would return
`7 ⟨ β₁ ♯ ℕ ⟩`, which `e₁` does not relate to `42 ⟨ α₁ ♯ ℕ ⟩`.
`WF(D₂)` holds: the first right layer of `env(X)` is `rseal β₁`, and
`β₁ = envR(Y)`.

**In the Agda.**  The Agda stores an entry's layers as two lists,
outermost first, around the core:

    here                          Agda
    lseal α₁ (… (rseal β₁ (… D))) seals α₁ αs ωs D (Entry), with
                                    αs the further left seals and
                                    ωs = [rseal β₁, …]
    rseal β, rtag β               the wrappers rseal β, rtag β (Wrap)
    leftTy(S), rightTy(S)         repL, repR; entryTy for an entry
    ⊑ᴾ⟦ e ⟧                       entry (next table)

The decoding relation has no definition of its own, generic in `P`.
Its counterpart is `entry d n w e`, which is `⊑ᴾ⟦ e ⟧` at the one `P`
that the value relation uses, `contents` ("Entries" in the value
relation).  It is a function by recursion on the layers, defined
mutually with `𝒱` in `proof/LR/Relation.agda`, with one helper for each
kind of layer:

| here | in the Agda |
|---|---|
| `Vl ⊑ᴾ⟦ e ⟧ Vr` | `entry d n w e Vl Vr` [proof/LR/Relation.agda:380](../proof/LR/Relation.agda) |
| rule (lseal α), outermost seal | the first clause of `entry` |
| rule (lseal α), further seals | `peelL` [proof/LR/Relation.agda:385](../proof/LR/Relation.agda), its clause for `X ∷ Xs` |
| "`Vl` is sealed by `α` at `R`" | `IsSeal` [proof/LR/Relation.agda:169](../proof/LR/Relation.agda), with `R` given by `repL` [proof/LR/Desc.agda:135](../proof/LR/Desc.agda) |
| rules (rseal β) and (rtag β) | `peelR` [proof/LR/Relation.agda:392](../proof/LR/Relation.agda), its clause for `W ∷ Ys`, which calls `peelW` [proof/LR/Relation.agda:229](../proof/LR/Relation.agda) |
| "`Vr` is sealed by `β` at `R`" | `IsSealᴿ` [proof/LR/Relation.agda:174](../proof/LR/Relation.agda), with `R` given by `repR` [proof/LR/Desc.agda:141](../proof/LR/Desc.agda) |
| "`Vr` is injected at `β`" | `IsInjVarᴿ` [proof/LR/Relation.agda:181](../proof/LR/Relation.agda) |
| rule (core) | `peelR`, its clause for `[]` |
| `P` | `contents d n w m` [proof/LR/Relation.agda:398](../proof/LR/Relation.agda), with the mode `m` given by `modeOf` [proof/LR/Relation.agda:301](../proof/LR/Relation.agda) |

Example: for `e = lseal α (rseal β D)`, that is
`seals α [] [ rseal β ] D`, the call `entry d n w e (V ⟨ s ⟩) (V′ ⟨ s′ ⟩)`
computes to

    IsSeal α (leftTy D) s
      × (IsSealᴿ (ιʷ w) β (rightTy D) s′ × contents d n w later D V V′)

which is the derivation of example 1, read from the bottom up.

* `Wrap` [proof/LR/Desc.agda:72](../proof/LR/Desc.agda)
* `Desc` [proof/LR/Desc.agda:99](../proof/LR/Desc.agda)
* `Entry` [proof/LR/Desc.agda:108](../proof/LR/Desc.agda)
* `leftTy` [proof/LR/Desc.agda:125](../proof/LR/Desc.agda)
* `repL` [proof/LR/Desc.agda:135](../proof/LR/Desc.agda)
* `WFDesc` [proof/LR/Desc.agda:196](../proof/LR/Desc.agda)
* `PairEntry` [proof/LR/Desc.agda:217](../proof/LR/Desc.agda)
* `OnlyEntry` [proof/LR/Desc.agda:226](../proof/LR/Desc.agda)
* the core `desc(p, env, envR)`: `desc` [proof/LR/Desc.agda:100](../proof/LR/Desc.agda);
  `atom(A, A′, R)`: `atom` [proof/LR/Desc.agda:105](../proof/LR/Desc.agda),
  with `R` an `AtomRel` [proof/LR/Desc.agda:80](../proof/LR/Desc.agda)
* types of entries: `rightTy` [proof/LR/Desc.agda:129](../proof/LR/Desc.agda),
  `repR` [proof/LR/Desc.agda:141](../proof/LR/Desc.agda),
  `entryTy` [proof/LR/Desc.agda:122](../proof/LR/Desc.agda)
* used by `WFDesc` and `OnlyEntry`: `RSealed` [proof/LR/Desc.agda:189](../proof/LR/Desc.agda),
  `CoreStar` [proof/LR/Desc.agda:203](../proof/LR/Desc.agda),
  `RightStar` [proof/LR/Desc.agda:209](../proof/LR/Desc.agda)

## Interpretations

An **interpretation** `δ` of a correspondence `Φ` over `Δ`, `Δ′`, into
a left store `ΔL` and right names `ΔR`
(`Interp` [proof/LR/Relation.agda:97](../proof/LR/Relation.agda)),
has three parts:

    δl(X)      a type over ΔL, for each X ∈ Δ
    δr(Y)      a type over ΔR, for each Y ∈ Δ′
    leaf(X)    an entry, for each X ∈ Δ

`δl(A)` substitutes `δl(X)` for every `X` in `A`, and `δr(B)` likewise.
*Why:* `δl` and `δr` give the types at which right arguments are
typed; the leaf says which values the variable relates.  Every
variable is read through an entry: the fundamental lemma closes a
term's type variables with store names, and a `∀` clause's bound
variable is a new name; the values of both are sealed.

The interpretations used below:

    ∅                     for Φ = ∅ (closedI)
    envI(env, envR)       δl(X) = entryTy(env(X)), δr = envR and
                          leaf(X) = env(X): a core's own
    δ, X⊑Y ↦ (α, β, e)    extends δl, δr and leaf (extPairI): a pair
                          clause's new names and the left name's entry
    δ, X⊑★ ↦ (α, e)       extends δl and leaf (extOnlyI)
    δ, X dead ↦ (α, e)    extends δl and leaf (extOnlyI); the leaf is
                          the new pair's entry, never read
    δ, X link Y ↦ (α, e)  extends δl and leaf (extOnlyI); the leaf is
                          the link entry
    δ↑e                   for e : w′ ⊒ w: ρL applied to δl and to each
                          leaf, ρR to δr and to each leaf
    δ↑ᴾnp, δ↑ᴼno          to the world with the new names: the left
                          names shifted past α, the right names along
                          the new pair's step (δ↑ᴼno, and the link
                          clause's shift, keep the right names)

The interpretations at the new names are typed at the new names'
stores (`suc (ΔL w)` and `ΔRᴺ np`, or `ΔR w`), not at `pairW w np t`,
so they do not depend on the tag.

* `∅` is `closedI` [proof/LR/Relation.agda:161](../proof/LR/Relation.agda),
  `envI` [proof/LR/Relation.agda:154](../proof/LR/Relation.agda),
  `extPairI` [proof/LR/Relation.agda:144](../proof/LR/Relation.agda),
  `extOnlyI` [proof/LR/Relation.agda:149](../proof/LR/Relation.agda)
* `δ↑e` is `_↑ᴵ_` [proof/LR/Relation.agda:129](../proof/LR/Relation.agda),
  `δ↑ᴾnp` is `_↑ᴾ_` [proof/LR/Relation.agda:134](../proof/LR/Relation.agda),
  `δ↑ᴼno` is `_↑ᴼ_` [proof/LR/Relation.agda:139](../proof/LR/Relation.agda),
  `transportI` [proof/LR/Relation.agda:121](../proof/LR/Relation.agda)

## Shapes of values

* A right value `Vr` is **typed at `T` in `w`**, `Typed_w(T, Vr)`, if
  every name in `T` is in `ΔR` and `⟨ ΔR , ΣR , ∅ ⟩ ⊢ Vr ⦂ T`
  (`Typedᴿ` [proof/LR/Relation.agda:187](../proof/LR/Relation.agda)).
  *Why:* the function clause asks for typed right arguments, since the
  fundamental lemma's `λ` case types the substituted body, and the
  cast lemma assumes a typed right value (see `ΣR` above).  Results of
  runs are typed by preservation, so no other clause asks.
* `V` is an **injection at the ground `G`** if `V = W ⟨ c ! ⟩` with
  `c : C ⇝ G`, where `G ::= ι | ★⇒★ | ∀★ | α`
  (`IsInjBase` [proof/LR/Relation.agda:194](../proof/LR/Relation.agda),
  `IsInj⇒` [proof/LR/Relation.agda:198](../proof/LR/Relation.agda),
  `IsInj∀` [proof/LR/Relation.agda:202](../proof/LR/Relation.agda),
  `IsInjVarᴿ` [proof/LR/Relation.agda:181](../proof/LR/Relation.agda)).
* `injOf(p, Vr)`
  (`injOf` [proof/LR/Relation.agda:222](../proof/LR/Relation.agda)),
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
  predicts (`GTSFImp/notes/logrel-dgg.md`, Section 7, F1).

## The value relation 𝒱ᵈₙ⟦ p ⟧ w δ Vl Vr

Directions
(`Dir` [proof/LR/Relation.agda:94](../proof/LR/Relation.agda)):
`d ::= ≺ | ≻`; `≺` counts the left program's steps, `≻` the right
program's.  For `p : Φ ⊢ A ⊑ A′`, an interpretation `δ` of `Φ` at `w`,
a left value `Vl` over `ΔL(w)` and a right value `Vr` over `ΔR(w)`,
`𝒱ᵈₙ⟦ p ⟧ w δ Vl Vr` is defined below, mutually with the clauses at
`★` (`𝒮`), the guarded relations `G` and `Gᵇ`, and entries
(`𝒱` [proof/LR/Relation.agda:307](../proof/LR/Relation.agda)).
A clause leaves `w` and `δ` implicit when it does not change them, and
"everything" and "nothing" are the full and the empty relation.
`ℰᵈₙ⟦ p ⟧` and `ℰᵈₙ[ 𝒲 ]` are the expression relation (next section).

The clauses for `⇒` read their arguments, and the clauses for `∀`
instantiate, in every future: they quantify over an extension
`e : w′ ⊒ w` and a stage `n′ ≤ n`, and a `∀` clause also over new
names at `w′` (`np = (β, Ar, e_α)` for a pair, `no = (e_α)` for a
left name only; the new left name is `α`).  The consumer of the clause
supplies the new names and their entry `e_α`; the producer answers
with a tag `t` for `α`, and the instantiations run from the world with
the new names, tagged `t`.  In them,

    δ′ = δ↑e      Vl′ = ρL(Vl)      Vr′ = ρS(Vr)

**In both directions:**

    𝒱ᵈₙ⟦ ι⊑ι ⟧ Vl Vr  iff  Vl = Vr = $κ for some κ

    𝒱ᵈₙ⟦ X⊑Y ⟧ Vl Vr and 𝒱ᵈₙ⟦ X⊑★ ⟧ Vl Vr  iff  entryᵈₙ(leaf(X)) Vl Vr

    𝒱ᵈₙ⟦ ⇒⊑⇒ p q ⟧ Vl Vr, for p : Φ ⊢ A ⊑ A′ and q : Φ ⊢ B ⊑ B′,  iff
      for all e, n′, and values Wl, Wr with 𝒱ᵈₙ′⟦ p ⟧ w′ δ′ Wl Wr and
      Typed_w′(δr(A′), Wr),
        ℰᵈₙ′⟦ q ⟧ w′ δ′ (Vl′ · Wl) (Vr′ · Wr)

    𝒱ᵈₙ⟦ ∀⊑∀ p ⟧ Vl Vr, for p : Φ, X⊑Y ⊢ A ⊑ B,  iff  for all e, n′,
      and new names np at w′, there is a tag t with
        ℰᵈₙ′⟦ p ⟧ (pairW w′ np t) (δ′↑ᴾnp, X⊑Y ↦ (α, β, e_α))
          (Vl′ α)  (Vr′ β)

    𝒱ᵈₙ⟦ ∀⊑ p ⟧ Vl Vr, for p : Φ, X⊑★ ⊢ A ⊑ B and d = ≺ or B ≠ ★,
      iff  if B = ★ then injOf(p, Vr), and for all e, n′, and a new
      left name no at w′, there is a tag t with
        ℰᵈₙ′⟦ p ⟧ (onlyW w′ no t) (δ′↑ᴼno, X⊑★ ↦ (α, e_α))
          (Vl′ α)  Vr′

    𝒱ᵈₙ⟦ ∀⊑ᴸ p ⟧ Vl Vr, for p : Φ, X link Y ⊢ A ⊑ B,  iff  for all e, n′,
      and a new left name nl at w′ linked to the name δ′r(Y), there is
      a tag t with
        ℰᵈₙ′⟦ p ⟧ (leftW w′ t) (δ′, X link Y ↦ (α, e_α))  (Vl′ α)  Vr′

    𝒱ᵈₙ⟦ bot-elim ⟧ = 𝒱ᵈₙ⟦ bot⊑★ ⟧ = nothing

`Vl′ α` and `Vr′ β` are the run-time applications `V •` (Section 5):
the clause's terms live in the stores with the new names, and the
right of a left-only clause stays `Vr′`, unshifted.

The `∀⊑ᴸ` clause (`allLink`) is the `∀⊑` clause with `NewLink` in
place of `NewOnly`: the consumer supplies a link entry, sealed on the
right by the existing name that `Y` stands for, and the right does not
instantiate.  The other clauses need nothing new: `𝒱` at `X⊑Y` with
`X` linked reads `X`'s leaf, the link entry, as for a paired `X`, and
a linked variable is never compared with `★`.  `Gᵇ` at `∀⊑ᴸ` is
`nothing`, for coverage only, since `∀⊑ᴸ` is never below `★`.
Example (the example of "Linked variables"): `Z`'s leaf is
`lseal γ₁ (rseal β₁ desc(★⊑★))`, so an argument `l ⟨ γ₁♯ ⟩` against
`r ⟨ β₁♯ ⟩` is read by peeling both seals and then `★⊑★` at `l`, `r`.
Monotonicity of `allLink` is `⊒-trans` and its downward closure
`𝒱≤-cast`, as for `allOnly`.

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
      Vr = Wr ⟨ c ! ⟩ is an injection at ∀★, and for all e, n′, and
      new names np at w′, there is a tag t with
        ℰᵈₙ′⟦ p ⟧ (pairW w′ np t) (δ′↑ᴾnp, X dead ↦ (α, e_α))
          (Vl′ α)  (Wr′ β)

In `𝒮ᵈₙ⟦ ⇒⊑★ p q ⟧`, `⇒⊑⇒ p q` relates `A ⇒ B` to `★ ⇒ ★`.  The
`∀⊑★` clause instantiates both sides at new names, as `∀⊑∀` does:
instantiations at unrelated types (`ℕ` against `𝔹`) are not given by
the fundamental lemma's `Λ⊑Λ`.  The two payloads of `★` are these two
clauses at `★⊑★`, one stage down and at the empty interpretation: an
injected function is read as a function at `★ ⇒ ★ ⊑ ★`, and an
injected `∀` as a `∀` at `∀X. ★ ⊑ ★`.
*Why the left ground decides `★⊑★`:* where it is a name, its partner
says what the right holds, which need not be injected at a name at all
(a left-only name has a partner `(none, e)`); at the other grounds the
right must be injected at the left's ground.

**The guard.**  In `≻` the left's steps are not counted, and left-only
operations (a projection `？α`, a reveal, an instantiation) happen at
precisions whose right type is `★`.  The guarded relation `G`
(`G` [proof/LR/Relation.agda:339](../proof/LR/Relation.agda)) reads
stage `k` at stage `k + 1`, or stage `k + 1` on a smaller left term:

    G₀⟦ p ⟧            =  everything
    Gₖ₊₁⟦ ★⊑★ ⟧        =  𝒮≻ₖ₊₁⟦ ★⊑★ ⟧    (its payloads drop a stage)
    Gₖ₊₁⟦ ι⊑★ ⟧        =  𝒮≻ₖ₊₁⟦ ι⊑★ ⟧
    Gₖ₊₁⟦ X⊑★ ⟧        =  𝒱≻ₖ₊₁⟦ X⊑★ ⟧    (the leaf)
    Gₖ₊₁⟦ p ⟧          =  𝒮≻ₖ⟦ p ⟧         for p = ⇒⊑★ q r, ∀⊑★ q
    Gₖ₊₁⟦ bot⊑★ ⟧      =  nothing
    Gₖ₊₁⟦ p ⟧          =  𝒱≻ₖ⟦ p ⟧         for every other p, except
                                            ∀⊑ into ★:

    Gₖ₊₁⟦ ∀⊑ p ⟧ Vl Vr, for p : Φ, X⊑★ ⊢ A ⊑ ★,  iff  injOf(p, Vr),
      and for all e, n′ ≤ k + 1, and a new left name no at w′, there
      is a tag t with
        ℰ≻ₙ′[ Gᵇ⟦ p ⟧ (δ′↑ᴼno, X⊑★ ↦ (α, e_α)) ] (onlyW w′ no t)
          (Vl′ α)  Vr′

The last clause is the guarded `∀⊑` clause: its body is read by `Gᵇ`
at stage `n′`.  *Why not one stage down, as the other rules into `★`:*
the body, say `X ⇒ X ⊑ ★`, is itself read through the guard, so the
stage would drop twice for one guard, and the fundamental lemma's `•⊑`
case at `B = ★` fails (`GTSFImp/notes/logrel-dgg.md`, Section 7, F2).
The new name's entry is read as every entry is; Section 15, R4, checks
that it gives the `•⊑` case the budget it needs.
`Gᵇ` (`Gᵇ` [proof/LR/Relation.agda:357](../proof/LR/Relation.agda))
is `G` at a body of a left-only `∀` into `★`.  A body is not a
variable and its bound variable occurs in it, so `★⊑★`, `ι⊑★`, `X⊑★`
and `bot⊑★` are not bodies; `∀⊑ᴸ` is never below `★`.  *Why a
separate `Gᵇ`:* at one stage `Gᵇ` calls itself only on a smaller
body, which the termination checker accepts; reading the body by `G` or
`𝒱` allows a cycle at one stage.

    Gᵇ₀⟦ p ⟧           =  everything
    Gᵇₖ₊₁⟦ p ⟧         =  Gₖ₊₁⟦ p ⟧        for p = ⇒⊑★ q r, ∀⊑ q, ∀⊑★ q
    Gᵇₖ₊₁⟦ p ⟧         =  nothing          for p = ★⊑★, ι⊑★, X⊑★, bot⊑★,
                                                   ∀⊑ᴸ q

**Entries.**  An entry is decoded by the rules for `⊑ᴾ⟦ e ⟧` (see
"Entries and descriptors"), with the core read one stage down (mode
`later`), or, in `≻` with no right layer, by `G` at the entry's own
stage `n` (mode `guarded`):

    entryᵈₙ(e) Vl Vr  iff  Vl ⊑ᴾ⟦ e ⟧ Vr,  with P = contentsᵈₙ,ₘ,
        where m = guarded if d = ≻ and e has no right layer,
        and m = later otherwise

    contentsᵈ₀,later(D)         =    everything
    contentsᵈₖ₊₁,later(D)       =    𝒱ᵈₖ⟦ p ⟧ (envI(env, envR))
    contentsᵈₙ,guarded(D)       =    Gₙ⟦ p ⟧ (envI(env, envR))
        for D = desc(p, env, envR)

*Why two modes:* the step that pays for dropping a stage must be
counted.  In `≺` the left's unseal is counted; in `≻` a right layer
is removed by a counted right step (`seal-unseal` or `tag-untag`).
In `≻` with no right layer (a left-only variable) only the left
moves, uncounted, so the contents are read at the entry's own stage,
by `G`; this is well founded because the left value lost a seal.

**Examples: partners.**  The `★⊑★` clause reads a left value injected
at a name `α` by `partner(α)` (the case `G = α`).  The examples use
the programs and entries of examples 1 and 2 in "Entries and
descriptors".

*A shared name.*  If the body of example 1 also injects `x` into `★`,
the two results are `(42 ⟨ α ♯ ℕ ⟩) ⟨ α! ⟩` and
`(42 ⟨ β ♯ ℕ ⟩) ⟨ β! ⟩`, in the world

    w  =  ⟨ [α] , [β] , [] , (β := ℕ) , partner(α) = (β, e) ⟩
    e  =  lseal α (rseal β desc(ι⊑ι, ∅, ∅))

They are related at `★⊑★`: the left ground is `α`, and
`partner(α) = (β, e)` asks the right to be injected at `β` and the
two payloads to be related by `e`, which holds by the derivation of
example 1.  With `partner(α) = (β′, e)` instead, these two values are
unrelated, since the right is not injected at `β′`.  This is what goes
wrong in the attempted proof of "Replay" above: the clause's world
gives `α₂′` the partner `β₃`, while the program's value seals and
injects at `β₂`.

*A left-only name.*  In example 2 the left has
`(42 ⟨ α ♯ ℕ ⟩) ⟨ α! ⟩` and the right has `42 ⟨ ℕ! ⟩`, in the world

    w  =  ⟨ [α] , [] , [] , ∅ , partner(α) = (none, e) ⟩
    e  =  lseal α desc(ι⊑★, ∅, ∅)

The left ground is `α` and its partner is `(none, e)`, so `e` relates
the left's payload `42 ⟨ α ♯ ℕ ⟩` to the whole right value
`42 ⟨ ℕ! ⟩`, by the derivation of example 2.

**Well-foundedness.**  `𝒱` recurses on `p` at one stage.  Every entry
has a left seal, so it is read one stage down (`later`), or by `G` at
the entry's own stage after peeling a seal (`guarded`).  `G` reads its
own stage only through partners and entries, which peel the left term,
or through the guarded `∀⊑` clause, whose body `Gᵇ` reads its own stage
only at a smaller body and whose new name's leaf is an entry; every
other call drops the stage.  The tag `Σ[ t ∈ Tag … ]` of the `∀`
clauses is data, so it does not affect termination.

In the Agda the clauses above are split into the functions below:
the `⇒⊑⇒` clause is `funRel`, the `∀⊑∀` clause `allPair`, the `∀⊑`
clause `allOnly` (guarded, `allOnlyG`), the `∀⊑ᴸ` clause `allLink`,
the clauses at `★` are `star`
(with `starGround` for the cases on `G`, `tagRel` for `G = α`, and
`baseInj`), `funStar` and `allDeadStar` (with `allDead`).  The
signatures use `Rel w`, a relation between left terms over `ΔL(w)`
and right terms over the right store of `w`, and `IRel Δ Δ′`, such a
relation at every world `w` and interpretation at `w`.  `𝒮ᵈₙ⟦ p ⟧` has
no definition of its own: it stands for the function in the table.

| here | in the Agda |
|---|---|
| `𝒱ᵈₙ⟦ p ⟧ w δ Vl Vr` | `𝒱 d n p w δ Vl Vr` [proof/LR/Relation.agda:307](../proof/LR/Relation.agda) |
| `𝒱ᵈₙ′⟦ p ⟧`, for `n′ ≤ n` | `𝒱≤` [proof/LR/Relation.agda:331](../proof/LR/Relation.agda) |
| `entryᵈₙ(e) Vl Vr` | `entry d n w e Vl Vr` [proof/LR/Relation.agda:380](../proof/LR/Relation.agda) ("Entries and descriptors") |
| `contentsᵈₙ,ₘ(D)` | `contents d n w m D` [proof/LR/Relation.agda:398](../proof/LR/Relation.agda), with `m` a `Mode` [proof/LR/Relation.agda:298](../proof/LR/Relation.agda) from `modeOf` [proof/LR/Relation.agda:301](../proof/LR/Relation.agda) |
| `𝒮ᵈₙ⟦ ★⊑★ ⟧` | `star` [proof/LR/Relation.agda:409](../proof/LR/Relation.agda) and `starGround` [proof/LR/Relation.agda:413](../proof/LR/Relation.agda); its case `G = α` is `tagRel` [proof/LR/Relation.agda:423](../proof/LR/Relation.agda) |
| `𝒮ᵈₙ⟦ ι⊑★ ⟧` | `baseInj` [proof/LR/Relation.agda:207](../proof/LR/Relation.agda) |
| `𝒮ᵈₙ⟦ ⇒⊑★ p q ⟧` | `funStar` [proof/LR/Relation.agda:441](../proof/LR/Relation.agda) |
| `𝒮ᵈₙ⟦ ∀⊑★ p ⟧` | `allDeadStar` [proof/LR/Relation.agda:509](../proof/LR/Relation.agda) |
| `Gₙ⟦ p ⟧`, `Gᵇₙ⟦ p ⟧` | `G` [proof/LR/Relation.agda:339](../proof/LR/Relation.agda), `Gᵇ` [proof/LR/Relation.agda:357](../proof/LR/Relation.agda) |

The `∀⊑∀` clause in the Agda:

    allPair d n p w δ Vl Vr =
      ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (np : NewPair w′)
      → Σ[ t ∈ Tag (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t)
          (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
            (extPairI (＇ Fin.zero) (＇ βᴺ np) (entryᴺ np)
              ((δ ↑ᴵ e) ↑ᴾ np) ↑ᴵ e′))
          (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr •)

* `peelW` [proof/LR/Relation.agda:229](../proof/LR/Relation.agda)
* `entry` [proof/LR/Relation.agda:380](../proof/LR/Relation.agda)
* `peelL` [proof/LR/Relation.agda:385](../proof/LR/Relation.agda)
* `peelR` [proof/LR/Relation.agda:392](../proof/LR/Relation.agda)
* `contents` [proof/LR/Relation.agda:398](../proof/LR/Relation.agda)
* `star` [proof/LR/Relation.agda:409](../proof/LR/Relation.agda)
* `starGround` [proof/LR/Relation.agda:413](../proof/LR/Relation.agda)
* `tagRel` [proof/LR/Relation.agda:423](../proof/LR/Relation.agda)
* `funRel` [proof/LR/Relation.agda:431](../proof/LR/Relation.agda)
* `funStar` [proof/LR/Relation.agda:441](../proof/LR/Relation.agda)
* `allPair` [proof/LR/Relation.agda:448](../proof/LR/Relation.agda)
* `allOnly` [proof/LR/Relation.agda:460](../proof/LR/Relation.agda)
* `allLink` [proof/LR/Relation.agda:472](../proof/LR/Relation.agda)
* `allOnlyG` [proof/LR/Relation.agda:486](../proof/LR/Relation.agda)
* `allDead` [proof/LR/Relation.agda:501](../proof/LR/Relation.agda)
* `allDeadStar` [proof/LR/Relation.agda:509](../proof/LR/Relation.agda)
* `Rel` [proof/LR/World.agda:165](../proof/LR/World.agda),
  `IRel` [proof/LR/Relation.agda:107](../proof/LR/Relation.agda)

## Monotonicity and downward closure

Example: if `Vl` and `Vr` are related at `∀⊑∀ p` in `w` and
`e₁ : w₁ ⊒ w`, they are related in `w₁`: the clause at `w₁` asks, for
`e₂ : w₂ ⊒ w₁` and new names at `w₂`, what the clause at `w` gives for
`e₂ ∘ e₁ : w₂ ⊒ w` and the same new names, with the same tag.  So the
`∀` clauses are monotone by `⊒-trans` alone, and downward closed in
the stage by `𝒱≤-cast`
([proof/LR/Monotone.agda:266](../proof/LR/Monotone.agda)) alone,
since a leaf, an entry, does not depend on the stage.  Equivalent
interpretations have equal leaves (`leaf≡` in
`_≈ᴵ_` [proof/LR/InterpProps.agda:43](../proof/LR/InterpProps.agda)).

A lemma that maps a clause (monotonicity, downward closure, the
interpretation lemmas, the conversion lemma's `∀` rows) keeps the tag:
it is `map₂ (ℰᵍ-map …) (f e le np)`.

* `𝒱-mono` [proof/LR/Monotone.agda:585](../proof/LR/Monotone.agda),
  `𝒱-down` [proof/LR/Monotone.agda:925](../proof/LR/Monotone.agda),
  `⊒-trans` [proof/LR/WorldProps.agda:452](../proof/LR/WorldProps.agda),
  `ℰᵍ-map` [proof/LR/InterpProps.agda:161](../proof/LR/InterpProps.agda)

## The expression relation

Counted reduction `M —→ᵏ[ χs ] N`
(`_—→^_[_]_` [proof/LR/Steps.agda:41](../proof/LR/Steps.agda)) is
exactly `k` steps of `—→[ χ ]`, each counted, pure or store-changing.

The expression relation is generic in a value relation `𝒲` that gives,
for every stage `n′ ≤ n` and extension `e : w′ ⊒ w`, a relation
`𝒲ₙ′(e)` between left terms over `ΔL(w′)` and right terms over
`ΔR(w′)` (`VRel`).  `ℰᵈₙ[ 𝒲 ] w Ml Mr`
(`ℰᵍ` [proof/LR/Relation.agda:258](../proof/LR/Relation.agda)) holds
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
(`Arrive` [proof/LR/Relation.agda:247](../proof/LR/Relation.agda))
holds if `𝒲ₙ′(e) Vl Vr` for some extension `e : w′ ⊒ w` into a world
`w′` over the two final stores, namely:

* `ΔL(w′)` is `ΔL(w)` followed by the names that `χsL` allocates, and
  `ρL` is the inclusion;
* `ΔR(w′)` is `ΔR(w)` followed by the names that `χsR` allocates, and
  `ΣR(w′)` is `ΣR(w)` with the bindings of `χsR` added;
* `χsR` allocates the reserved names of `w` first, oldest first, and
  then new names; `ΘR(w′)` is the rest of `ΘR(w)`, the names that
  `χsR` did not allocate
  (`Steps` [proof/LR/World.agda:86](../proof/LR/World.agda));
* `partner(w′)` agrees with `partner(w)` on the names of `ΔL(w)`, and
  gives the new left names any partners (they are existentially
  chosen).

*Why:* the right's allocations are fixed by the world, so the relation
can never identify two right names.  The partners of the left names
that a run allocates are chosen by whoever proves `ℰ`.  Example: in
`genExample` (Section 6) the left's binder allocates `α := ℕ` and the
body injects its argument at `α`; the proof sets `partner(α)` to say
what those values are related to.  A `∀` clause's new left name is not
among them: the clause's consumer allocated it before the run, and the
clause's producer tags it (Finding F2 below).

The expression relation at a derivation reads `𝒱` in each future:

    ℰᵈₙ⟦ p ⟧ w δ  =  ℰᵈₙ[ 𝒲 ] w,   where 𝒲ₙ′(e) = 𝒱ᵈₙ′⟦ p ⟧ w′ (δ↑e)

(`ℰ` [proof/LR/Relation.agda:518](../proof/LR/Relation.agda)).  The
cast lemma and the fundamental lemma's environments also ask for the
right value to be typed (see `Typed` above for why):

    𝒱ᵀᵈₙ⟦ p ⟧ w δ Vl Vr  iff  Typed_w(δr(A′), Vr) and 𝒱ᵈₙ⟦ p ⟧ w δ Vl Vr

(`𝒱ᵀ` [proof/LR/Relation.agda:528](../proof/LR/Relation.agda)).

* `VRel` [proof/LR/Relation.agda:241](../proof/LR/Relation.agda),
  `Runs` [proof/LR/Steps.agda:56](../proof/LR/Steps.agda),
  `stepExt` [proof/LR/WorldProps.agda:197](../proof/LR/WorldProps.agda)

## Finding F2: the producer chooses the new left name's tag

Example (P1; source programs, more precise first):

    mp   (ΛX. λx:X. (x : ★)) [ℕ] 3
    lp   ((ΛY. λy:Y. (y : ★)) : ★ → ★) 3

Both reach a value: the mp `3 ⟨ α♯ ⟩ ⟨ α! ⟩` (allocating `α := ℕ`), the
lp `3 ⟨ ℕ! ⟩ ⟨ β₁♯ ⟩ ⟨ β₁! ⟩` (allocating `β₁ := ★`).  So the
guarantee holds for this pair.  In the first design of Step 2, in which
the clause's consumer fixed the new left name's tag to the leaf
(`(just β, E)` in `pairW`, `(nothing, E)` in `onlyW`), the relation did
not relate them.

In the cast calculus this is the cast lemma at a left `∀X. c` against
a right `ν̅`, from `∀⊑∀` to `∀⊑` (now `rightInstRow` at the path
`here`), at the values

    Vl = ΛX. λx. x ⟨ X! ⟩          Vr = ΛY. λy. y ⟨ Y! ⟩

related at `∀⊑∀ (X⊑Y ⇒⊑⇒ ★⊑★)`, with the casts

    left   ∀X. (id_X → id_★)
    right  ⌈ inst Y. (？Y ↦ id ★) ⌉ = ν̅β. (β♯ → id_★)

and target `∀⊑ (X⊑★ ⇒⊑⇒ ★⊑★)`.  The right runs to
`U = (λy. y ⟨ β₁! ⟩) ⟨ β₁♯ → id_★ ⟩`, allocating `β₁ := ★`.  The goal
is the left-only clause of `Vl ⟨ ∀X. … ⟩` against `U`, for every new
left name `α` and every `OnlyEntry` `E`.  Take
`E = seals α [] [] (desc ι⊑★ [] [])`: left `ℕ` values sealed by `α`
against right `ℕ` injections; the arguments `3 ⟨ α♯ ⟩` and `3 ⟨ ℕ! ⟩`
are related at `X⊑★` by `E`.  Then

    left   (Vl ⟨ ∀X. … ⟩) α · 3 ⟨ α♯ ⟩  —↠  3 ⟨ α♯ ⟩ ⟨ α! ⟩
    right  U · 3 ⟨ ℕ! ⟩                 —↠  3 ⟨ ℕ! ⟩ ⟨ β₁♯ ⟩ ⟨ β₁! ⟩

At `★⊑★` the left is tagged by `α`, whose tag in `onlyW` was
`(nothing, E)`, so `star` asked `entry E (3 ⟨ α♯ ⟩)
(3 ⟨ ℕ! ⟩ ⟨ β₁♯ ⟩ ⟨ β₁! ⟩)`, that is `baseInj ℕ 3 (… ⟨ β₁! ⟩)`, which
is empty (`β₁!` is not `ℕ!`), at every positive stage.  The failing
statement: `𝒱 ≺ n (∀⊑ (X⊑★ ⇒⊑⇒ ★⊑★)) w′ δ (Vl ⟨ ∀X. … ⟩) U` for
`n ≥ 3`, where `w′` is the arrival world of the right's run.  The tag
that works is `(just β₁, seals α [] [rseal β₁] (ι⊑★))`, while the
argument needs the leaf `seals α [] [] (ι⊑★)`: leaf and tag must
differ.

The pair clause has the same problem (C1): cast P1's programs once
more through `∀X. X → ★`, so that the lp then allocates `β₂ := ℕ`:

    mp   (((ΛX. λx:X. (x : ★)) : ∀X. X → ★) : ∀X. X → ★) [ℕ] 3
    lp   (((ΛY. λy:Y. (y : ★)) : ★ → ★)    : ∀Y. Y → ★) [ℕ] 3

The lp's result is `3 ⟨ β₂♯ ⟩ ⟨ β₂! ⟩ ⟨ β₁♯ ⟩ ⟨ β₁! ⟩`.  Case 7 (left
`∀X. c`, right `ν`, from `∀⊑` to `∀⊑∀`) meets `pairW`, which fixed
`α`'s tag to `(just β₂, …)` where the result needs `(just β₁, …)`.

*Why Step 1a did not hit it:* there the left's `α` was allocated inside
the clause's run, so the proof chose its tag (`Arrive`'s `tags`) after
the right's `β₁` existed.  In Step 2 the consumer allocates `α` by its
own `ν-step` before the clause runs.

**Fix A+ (decided 2026-12-16).**  In every `∀` clause (`allPair`,
`allOnly`, `allOnlyG`, `allDead`, and option Q's `allLink`) the
consumer still supplies the new names and the leaf entry, and the
producer supplies the new left name's tag, `Σ[ t ∈ Tag … ]`;
`pairW w np t` and `leftW w t` take it.  On P1, lemma L at `here`
calls its hypothesis (the pair clause of `Vl` and `Vr`) at the replay
world with `α` paired to `β₁`, gets the
hypothesis's tag `(just β₁, seals α [] [rseal β₁] (ι⊑★))`, and returns
it.  On C1, case 7 copies the tag of its left-only hypothesis, so the
hypothesis's world and the goal's world are the same world, and no
tag-irrelevance lemma (estimated at about 400 lines) is needed.  The
options (A, A+, B, B+), their checks on P1 and C1, and the sizes are in
[step2-f2-options.md](step2-f2-options.md); A and B (a change to the
left-only clause only) fail C1, and B+ (the same choice made by
`Arrive`, after the run) passes at the price of an `ℰ` variant and its
lemma family.

Every producer either copies a hypothesis clause's tag or, when no `∀`
hypothesis binds `X`, sets the tag the leaf gives:

| producer | tag |
|---|---|
| `Λ⊑Λ` (`CompatLam`), left `ν` against right `ν` (`CaseGenGen`) | `(just β, leaf)` |
| `Λ⊑` (`CompatLamOnly`), left `ν` alone (`CaseLGen`'s `tG`, used by `CaseGen`) | `(nothing, leaf)` |
| left `ν` into a linked target (`LinkGen.genLinkVal`) | `(nothing, leaf without its outer rseal β)` |
| lemma L (`RightInst`), case 7, `CaseAll`, `CaseLAll`, `CaseLInst`, `caseInstOnly`, the other link rows | the hypothesis's tag |

Why `genLinkVal` does not use the leaf: see "The link rows" below.

A producer that needs its hypothesis clause at every lower stage reads
it once, at `n′`, and gets the lower stages by downward closure
(`ℰ-down` [proof/LR/Expression.agda:517](../proof/LR/Expression.agda)),
so that one tag serves all of them.  Example: the type application's
reveal at a pair clause (`RevealSubst`'s `revV`) reads its hypothesis
once as `tr`, returns the tag `proj₁ tr`, and feeds
`ℰ-down d k≤ p _ (… (proj₂ tr))` to the body at every `k ≤ n′`.

* `tG` [proof/LR/CaseLGen.agda:384](../proof/LR/CaseLGen.agda),
  `caseInstOnly` [proof/LR/CaseInstInst.agda:264](../proof/LR/CaseInstInst.agda),
  `revV` [proof/LR/RevealSubst.agda:1287](../proof/LR/RevealSubst.agda)

## The fundamental lemma

The semantic judgment `Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ p`
(`_∣_⊨_⊑_⦂_⊑_∶_` [proof/LR/Semantic.agda:112](../proof/LR/Semantic.agda)) says:
the right term is typed, and for every direction, stage `n`, world `w`,
embeddings `ηL`, `ηR` of the term's type variables into the stores,
interpretation `δ` satisfying `FundI`, and closing substitutions related by `𝒢`,

    ℰᵈₙ⟦ p ⟧ w δ (close ηL σL M) (close ηR σR M′).

`FundI` (`FundI` [proof/LR/Semantic.agda:63](../proof/LR/Semantic.agda)) fixes
the fundamental lemma's interpretations: every type variable is a store
variable, every leaf an entry, a paired variable's store variable has
its right variable as partner with that entry (`tagP`), a left-only one
has none (`tagO`, `(nothing, entry)`); each entry is sealed outermost
by its variable's store name, and a paired one also on the right by
its partner's (`entL`, `rsealP`); and no right variable is an orphan
(`noOrphan`). `𝒢`
(`𝒢` [proof/LR/Semantic.agda:89](../proof/LR/Semantic.agda)) relates the
substitutions pointwise, right values typed.

    Theorem (fundamental).
      If Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p then Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ p.

`fundamental` [proof/LR/Fundamental.agda:24](../proof/LR/Fundamental.agda), one
compatibility lemma per rule: `compat-x`, `compat-κ`, `compat-ƛ`, `compat-·`,
`compat-⊕`, `compat-Λ⊑Λ`, `compat-Λ⊑`, `compat-•⊑•`, `compat-•⊑`, `compat-⟨⟩`,
`compat-⊑⟨⟩`.  It takes `⦃ NoRv Φ ⦄` ("Where no link occurs"), and
`compat-⟨⟩` takes the cast lemma, `castLemma`, as an argument.

* `compat-Λ⊑Λ` and `compat-Λ⊑` (`CompatLam`, `CompatLamOnly`) are the
  producers of the pair and the left-only clause.  The consumer gives
  the new names and the entry; the lemma runs the body under the
  interpretation extended by the new names and answers with the tag
  that `FundI` needs: `(just β, entry)` for `Λ⊑Λ` (`tagP`), and
  `(nothing, entry)` for `Λ⊑` (`tagO`), since the body's `x ⟨ X! ⟩` is
  read against the right's `y`.
* `compat-•⊑•` and `compat-•⊑`
  ([proof/LR/CompatTyApp.agda:50](../proof/LR/CompatTyApp.agda), and 75) are the
  consumers.  A type application is a binder (`tyApp`) over the
  operator: the operators run to values related at `∀⊑∀ p` (at
  `∀⊑ p`), a bind (`ℰ-bind₂`) whose plugs are the binders, and the
  binders are related by `tyAppPair` (`tyAppOnly`) of
  `proof/LR/TyAppReveal` in the values' world.  There the consumer
  allocates by its `ν-step`s (`νPair` on both sides, `νOnly≺` and
  `νOnly≻` on the left only), gives the clause the new names with the
  entry of the type arguments' precision `q`, takes the clause's tag
  `t` for the arrival world (`newTags w ρ t`), and reveals the body
  ("The type application's reveal", below).
* `compat-⟨⟩`, via the cast lemma.

Supporting lemmas: Kripke monotonicity and downward closure
(`proof/LR/Monotone.agda`), the bind lemma
(`ℰ-bind` [proof/LR/Expression.agda:482](../proof/LR/Expression.agda)), backward
reduction
(`ℰ-anti-≺` [proof/LR/Expression.agda:144](../proof/LR/Expression.agda) and
`ℰ-anti-≻`), uniqueness of two-context derivations
(`proof/LR/PrecisionUnique.agda`).

* `close η σ M`: `close` [proof/LR/Semantic.agda:56](../proof/LR/Semantic.agda)
* the compatibility lemmas: `compat-x` [proof/LR/CompatTerm.agda:59](../proof/LR/CompatTerm.agda),
  `compat-κ` [proof/LR/CompatTerm.agda:72](../proof/LR/CompatTerm.agda),
  `compat-ƛ` [proof/LR/CompatTerm.agda:98](../proof/LR/CompatTerm.agda),
  `compat-·` [proof/LR/CompatTerm.agda:140](../proof/LR/CompatTerm.agda),
  `compat-⊕` [proof/LR/CompatTerm.agda:222](../proof/LR/CompatTerm.agda),
  `compat-Λ⊑Λ` [proof/LR/CompatLam.agda:134](../proof/LR/CompatLam.agda),
  `compat-Λ⊑` [proof/LR/CompatLamOnly.agda:460](../proof/LR/CompatLamOnly.agda),
  `compat-•⊑•` [proof/LR/CompatTyApp.agda:50](../proof/LR/CompatTyApp.agda),
  `compat-•⊑` [proof/LR/CompatTyApp.agda:75](../proof/LR/CompatTyApp.agda),
  `compat-⟨⟩` [proof/LR/CompatCast.agda:488](../proof/LR/CompatCast.agda),
  `compat-⊑⟨⟩` [proof/LR/CompatCast.agda:521](../proof/LR/CompatCast.agda)
* the fields of `FundI`: `tagP` [proof/LR/Semantic.agda:70](../proof/LR/Semantic.agda),
  `tagO` [proof/LR/Semantic.agda:73](../proof/LR/Semantic.agda),
  `entL` [proof/LR/Semantic.agda:77](../proof/LR/Semantic.agda),
  `rsealP` [proof/LR/Semantic.agda:78](../proof/LR/Semantic.agda),
  `noOrphan` [proof/LR/Semantic.agda:81](../proof/LR/Semantic.agda)
* supporting lemmas: `𝒱-mono` [proof/LR/Monotone.agda:585](../proof/LR/Monotone.agda),
  `𝒱-down` [proof/LR/Monotone.agda:925](../proof/LR/Monotone.agda),
  `ℰ-bind₂` [proof/LR/Expression.agda:348](../proof/LR/Expression.agda),
  `ℰ-anti-≻` [proof/LR/Expression.agda:174](../proof/LR/Expression.agda),
  `⊑-unique` [proof/LR/PrecisionUnique.agda:94](../proof/LR/PrecisionUnique.agda)

## The binder's body is an evaluation context

Example: `plug (bodyν ℕ c) L = (ν:= ℕ ∙ L ⟨ c ⟩)`.  The binder's body
is the frame `bodyν A c` of `proof/LR/Frame`, so the bind lemma runs
the operator of a type application to a value inside its binder.  Runs
inside a binder (`ν-↠`, `ν-steps`) rename `A` and `c` along the run's
embedding: after the body allocates `γ := 𝔹`, the binder is
`ν:= ⇑A ∙ L′ ⟨ renameᵐ⇝ (keep wk) c ⟩`.  There is no frame for `V α`,
which always applies a value.

* `Frame` [proof/LR/Frame.agda:25](../proof/LR/Frame.agda),
  `bodyν` [proof/LR/Frame.agda:31](../proof/LR/Frame.agda),
  `plug` [proof/LR/Frame.agda:40](../proof/LR/Frame.agda),
  `ν-↠` [proof/LR/FrameProps.agda:211](../proof/LR/FrameProps.agda),
  `ν-steps` [proof/LR/FrameProps.agda:203](../proof/LR/FrameProps.agda)

## The cast lemma

`CastLemma` [proof/LR/CastLemma.agda:986](../proof/LR/CastLemma.agda): for eager
casts `c : ν ⊢ C ∼ A` and `c′ : ν′ ⊢ C′ ∼ A′`, derivations `p : C ⊑ C′` and
`r : A ⊑ A′`, and hypotheses `h` about the interpretation
(`CastHyp` [proof/LR/CastLemma.agda:385](../proof/LR/CastLemma.agda)),

    if Vl, Vr are values and 𝒱ᵈₙ⟦ p ⟧ Vl Vr (Vr typed) then
       ℰᵈₙ⟦ r ⟧ (Vl ⟨ c read at the left ⟩) (Vr ⟨ c′ read at the right ⟩).

The casts are evidence over the type context, read at the world
through the interpretation (`subst∼`) and then embedded by `⌈_⌉ˢ` at
the seal environments `eL`, `eR` of `CastHyp`.  At the top the
environments are `none`; the body of `inst c` embeds as
`⌈ c ⌉ˢ (sealed⁺ ∷ s)`, so the induction hypothesis at the body takes
`eL = sealed⁺ ∷ eL h`.  Example: the right cast `inst Y. (？Y ↦ id ★)`
is read as `ν̅β. (β♯ → id_★)`, and after the right's `β-ν̅` and
`ν-step` its body is read with `β` sealed, at `★`.  The cast lemma at
the variables (`VarI`) stays a hypothesis, which the caller
discharges.  `CastCase c c′` is the lemma at two given casts, the shape
of an induction hypothesis; `CastCaseL c` is the left cast alone, the
right value unmoved.

`castLemma : CastLemma`
([proof/LR/CastInduction.agda:641](../proof/LR/CastInduction.agda))
proves it for every row, with no premise, by well-founded recursion on
the sum of the casts' sizes (`castSize`); the induction hypothesis
`Below k` and the row type `CaseAt c c′ p r` are in
`proof/LR/CastRows`.  The left cast alone (the right `id ★`) is
`CastInductionL.castLemmaL`.  The case modules: `CastCases` to
`CastCases4`, `DropId`, `CaseBInj`, `CaseBInst`, `CaseBFun`,
`CaseBRows`, `CaseBProj` (function, injection and projection rows),
`CaseAll`, `CaseLAll`, `CaseLAllShapes` (`∀ᶜ` rows), `Case7`,
`Case7Body`, `Case7Pair`, `Case7Gen` (case 7), `CaseLInst`,
`CaseInstInst` (`caseInstOnly`, case 4), `CaseLGen`, `CaseGen`,
`CaseGenGen` (`gen` rows), `RightInst` with `LemmaL` (every right
`ν̅`), and the link rows `LinkRows`, `LinkRowsOnly`, `LinkToOnly`,
`LinkLL`, `LinkInst`, `LinkGen`, with their helpers `LinkPos`,
`LinkInstVar`, `LinkGenRel`, `VarILink`, `Case6Var`.

It dispatches on the left cast's head and then on the right's:

* `id`: from the variables' hypotheses.  An identity cast at a `∀`
  clause's new name is one `β-id` step, related at the same entry
  (`selfP-id` [proof/LR/IdentityCast.agda:221](../proof/LR/IdentityCast.agda)).
* Any left head against a right `id ★`: the left cast alone
  (`dropIdR`, from `castLemmaL`), the right's `β-id` step added.
* `↦` against `↦`, `c′ !`, `？ c′`: both `β-⇒`, or the right's
  `ground` / `expand` step first.  The `↦` against `↦` case
  (`case↦↦`) takes the right argument cast's validity (`ValidR`) as a
  premise, so that the right argument stays typed; the induction
  discharges it by `validAt`, from `CastHyp`'s `okR` and `igR`.
* `∀ᶜ` against `∀ᶜ`; against `ν` (case 7).
* A left `∀ᶜ`, `inst` or `gen` against a right `ν̅`: one row,
  `rightInstRow` (see "The one row for a right `ν̅`" below), whatever
  the source and target.  Examples: a left `∀ᶜ` from `∀⊑∀` to `∀⊑`,
  a left `∀ᶜ` from `∀⊑` to `∀⊑∀`, a left `gen` into `∀⊑∀`, and `inst`
  against `inst`.
* `!` against `!`; `？` against `？`.
* A left `inst` from `∀⊑` (case 4, `caseInstOnly`): the left runs
  `β-ν̅` and `ν-step`, then the hypothesis at its body against the
  whole right cast.
* `gen` against `gen` (case 1), `gen` against a right value cast
  (case 5).
* A source or target whose head is `∀⊑ᴸ`: the link rows (see "The
  link rows" below).
* `bot-elim` (empty: no closed value of `∀X.X`) and `bot-intro` (the
  left blames).
* Many rows are impossible by the shapes of precision
  (`proof/LR/Positions.agda`).

How the cases that produce a `∀` clause choose its tag (Finding F2):

* **Lemma L** (every right `ν̅`).  The right runs `β-ν̅` and `ν-step`,
  allocating `β₁ := ★`, before the left instantiates.  For each new
  left name of the goal's clause, L reads its hypothesis (the pair
  clause of the two values) at a replay world: the hypothesis world
  with the new left name added, `β₁` taken from the reservation on the
  right, and the right names allocated since reserved (Section 15,
  R3).  The re-run of the right's instantiation there is the program's
  run, by determinism.  L copies the hypothesis's tag through the
  replay world, and the transfer lemmas `ℰ-replay≻ᵛ`, `ℰ-replay≺ᵛ`,
  which keep tags, carry the result to the goal's world.  In `≻` the
  hypothesis is read `K` stages up (`LStage`), `K` the length of the
  right's run; `RightInst` steps the right's allocation back by
  `antiR₁⁺`.  `compat-Λ⊑` replays the right's run the same way
  (`ℰ-stepReplay`
  [proof/LR/CastLemma.agda:1177](../proof/LR/CastLemma.agda)).
* **Case 7** (left `∀ᶜ`, right `ν`, from `∀⊑` to `∀⊑∀`).  The goal's
  consumer gives a new pair; the case calls its left-only hypothesis at
  the left name with the leaf `seals α Xs (rtag β ∷ rseal β ∷ Ys) c`
  (its right values pass the right's `β!` first) and copies that
  hypothesis's tag.  The hypothesis's world and the goal's world are
  then the same world; only the interpretation of `X` differs, which
  the body cast's `β!` rows convert.
* **Producers without a `∀` hypothesis** set the tag the leaf gives:
  `(just β, leaf)` where both sides allocate (`gen` against `gen`),
  `(nothing, leaf)` where only the left does (a left `gen` alone).

The rows were found to be reachable by compiled programs
([cast-reachability.md](../../GTSFImp/notes/cast-reachability.md)); for example the right cast
`inst Y. gen Z. ((Z!) ↦ (？Y ↦ Y!))` arises from
`(λf:∀Z. Z ⇒ ★ ⇒ ★. f[ℕ] 3 true) (h ∀Y. ★ ⇒ Y ⇒ Y)`. The right cast alone (rule
`⊑⟨⟩`) needs only `？(id ★ ↦ id ★)`
(`castLemmaR` [proof/LR/CastLemmaR.agda:35](../proof/LR/CastLemmaR.agda)).

* the statement: `CastCase` [proof/LR/CastLemma.agda:976](../proof/LR/CastLemma.agda),
  `CastCaseL` [proof/LR/CastLemma.agda:994](../proof/LR/CastLemma.agda),
  `VarI` [proof/LR/CastLemma.agda:315](../proof/LR/CastLemma.agda)
* the induction: `castSize` [proof/Consistency.agda:82](../proof/Consistency.agda),
  `Below` [proof/LR/CastRows.agda:33](../proof/LR/CastRows.agda),
  `CaseAt` [proof/LR/CastRows.agda:39](../proof/LR/CastRows.agda),
  `castLemmaL` [proof/LR/CastInductionL.agda:213](../proof/LR/CastInductionL.agda),
  `dropIdR` [proof/LR/CastLemma.agda:1005](../proof/LR/CastLemma.agda)
* validity of right casts: `ValidR` [proof/LR/CastCases2.agda:244](../proof/LR/CastCases2.agda),
  `validAt` [proof/LR/CastLemma.agda:963](../proof/LR/CastLemma.agda),
  `case↦↦` [proof/LR/CastCases2.agda:266](../proof/LR/CastCases2.agda)
* replay: `ℰ-replay≻ᵛ` [proof/LR/Replay.agda:341](../proof/LR/Replay.agda),
  `ℰ-replay≺ᵛ` [proof/LR/Replay.agda:374](../proof/LR/Replay.agda),
  `LStage` [proof/LR/LemmaL.agda:230](../proof/LR/LemmaL.agda),
  `antiR₁⁺` [proof/LR/CastLemma.agda:1152](../proof/LR/CastLemma.agda)

## The cast lemma's hypotheses at an `rvar` (`rvN`)

`CastHyp`'s field `rvN` says that every `rvar` `Y` (of the source or
the target correspondence) reads as a right store name `β₀` that the
right's casts seal: `σR Y = β₀`, `δr Y = β₀`, and the right's
coercion environment has mode `X♯` at `Y`.  The link clause's
`NewLink` needs the first two, and the variable rows at a linked
variable need the third.  Example: in `rightInstRow`'s hypotheses `Y`
is 0, `σR 0` is the allocated `β₁`, and the environment `ν̅ᵐ νC` has
`X♯` at 0.  The right's cast at an `rvar` is then read by cases on the
evidence (`VarILink.tagAt`, `projAt`): `VarI` sees only
`to-★ sR Y eq`, and at mode `X♯` the one possibility is
`(id β₀) !`, embedded as `β₀ ♭ ★`.  Where no `rvar` can occur
(`CompatCast`'s hypotheses) the caller takes `⦃ NoRv Φ ⦄` instead.

* `CastHyp` [proof/LR/CastLemma.agda:385](../proof/LR/CastLemma.agda)
* `rvN` [proof/LR/CastLemma.agda:410](../proof/LR/CastLemma.agda),
  `tagAt` [proof/LR/VarILink.agda:57](../proof/LR/VarILink.agda),
  `projAt` [proof/LR/VarILink.agda:69](../proof/LR/VarILink.agda)

## Lemma L: the left value against the right's instantiation

Example first.  In the example of "Linked variables", from the
hypothesis that `K` and `K′` are related at
`∀⊑ (∀⊑∀ (X⊑★ ⇒ (Z⊑Y ⇒ X⊑★)))` in the cast's world `w`, and the
right's run `K′ β₁ —↠ P` from the store `w, β₁ := ★`, lemma L gives
that `K` and `P` are related at `∀⊑ (∀⊑ᴸ (X⊑★ ⇒ (Z⊑Y ⇒ X⊑★)))` in
the run's arrival world, with `Y` read as `β₁`.

Statement.  `Path p` says where the right binder's partner sits in a
derivation `p : Φ ⊢ A ⊑ ∀Y.B`: at the head (`here`, `p = ∀⊑∀ q`), or
under left-only (`under-only`, `∀⊑`) and linked (`under-link`,
`∀⊑ᴸ`) binders.  `linkAt π : rvar Φ ⊢ A ⊑ B` is `p` with that partner
linked to the new `rvar` (at `here`, `∀⊑ᴸ rv-here` over the pair body
renamed by `pair≅link`).  Then, if the right allocates `β₁ := ★` and
runs `Vr •` to a value `P` in `K` steps, and `Vl`, `Vr` are related at
`p` (at stage `n + K` in `≻`), then `Vl` and `P` are related at
`linkAt π` in the run's arrival world, with the `rvar` read as `β₁`.

Proof, by induction on the path.  At `here` (`L-here`): at a clause
of the goal (a future `G′` of the arrival and a new left name linked
to `β₁`), read the hypothesis's pair clause at the replay world of
`G′` over the cast's store, the new pair being (the new left name,
`β₁` taken from the reservation, `takeAny`) at the clause's link
entry, a `PairEntry β₁ ★`.  Its tag is the goal's.  The right re-runs
`Vr •` from the same store, so by determinism it arrives at the
program's `P`, and the arrival releases into `G′` (`ℰ-replay≺ᵛ`,
`ℰ-replay≻ᵛ`, `ℰ-world`).  The left never steps.  Below a left-only
or linked binder: the goal's clause is the hypothesis's (`allOnly`,
`allLink`) at the replay world, with the same entry and tag; the left
runs there while the right value stays (`ℰ-swap≺`, `ℰ-swap≻`), its
arrival is again a replay world, where L holds by induction, and that
run's arrival is moved to the goal's by `𝒱-mono` along a release
extension.  A link in the prefix names a right name older than `β₁`,
which is in the cast's store, so the hypothesis's `NewLink` is the
goal's.

*Why L is stated at the arrival world, not over every future:* the
prefix cases need L at a replay world that they compute, and moving
the conclusion to the goal's arrival by monotonicity is one step.
Example (path `under-only here`): the goal's left-only `α` is read
from the hypothesis's `allOnly` at the replay world `R₀`, the left
`K α` runs there, and L at `here` is called at that arrival with `β₁`
taken from the reservation.

L does not remove replay: it reads the hypothesis at a world in which
`β₁` is new while later right names exist, which is a reserved name.

* `Path` [proof/LR/LemmaL.agda:157](../proof/LR/LemmaL.agda)
* `linkAt` [proof/LR/LemmaL.agda:211](../proof/LR/LemmaL.agda)
* `L` [proof/LR/LemmaL.agda:760](../proof/LR/LemmaL.agda)
* `here` [proof/LR/LemmaL.agda:158](../proof/LR/LemmaL.agda),
  `under-only` [proof/LR/LemmaL.agda:160](../proof/LR/LemmaL.agda),
  `under-link` [proof/LR/LemmaL.agda:163](../proof/LR/LemmaL.agda),
  `L-here` [proof/LR/LemmaL.agda:385](../proof/LR/LemmaL.agda),
  `takeAny` [proof/LR/LemmaL.agda:118](../proof/LR/LemmaL.agda),
  `ℰ-world` [proof/LR/LemmaL.agda:90](../proof/LR/LemmaL.agda),
  `ℰ-swap≺` [proof/LR/LemmaL.agda:473](../proof/LR/LemmaL.agda),
  `ℰ-swap≻` [proof/LR/LemmaL.agda:499](../proof/LR/LemmaL.agda)

## The one row for a right `ν̅`

Every row whose right cast is `inst c′` (embedded `ν̅Y. c′`) is one
row, whatever the left cast `cl` and the source `p` are:

1. The right runs `Vr ⟨ ν̅Y. c′ ⟩ —→ νβ:=★. … —→[β₁:=★] (Vr β₁) ⟨ c′ ⟩`.
   The left does not move.
2. `p`'s right type is `∀Y.B`, so `p` has a `Path` (`RightInst.path`):
   its head is `∀⊑∀`, `∀⊑` or `∀⊑ᴸ`, and `bot-elim` is impossible (its
   right type `∀★` has no variable, while a `ν̅` body contains `Y`).
   `here` needs `NonVar A` and `0 ∈ A`, which `rightInstRow` derives
   from the right body (`nonVarL`, `pair←`).
3. Lemma L, inside the bind of the casts (`ℰ-bind₂ᵀ`, `ℰ-runR`), gives
   `Vl` against `P` at `linkAt π`, with `P` typed by preservation.
4. The induction hypothesis at `cl` against `c′` (smaller by one),
   from `linkAt π` under `rvar Φs` to the target weakened to
   `rvar Φt` (`wkRv`; `Y` occurs nowhere in the target's types), with
   `σR Y = β₁` and `Y` sealed in `eR`, read back at the target by
   `𝒱-ren`.

Examples.  Left `∀ᶜ c` from `∀⊑` (`X` left-only) into `∀⊑∀` takes
the path `under-only here`.  A left `gen c` takes the path of its
source, which is not a `∀` on the left.  Both sides
`inst (？X ↦ X!)` on `Λ ƛ x`, from `∀X.X→X ⊑ ∀X.X→X` to
`★→★ ⊑ ★→★`, take `here`: the right's `ν̅` runs first, L relates the
left value to the right's body at the link of `X` to `β₁`, and the
hypothesis relates the whole left `inst` to the right's body `？X ↦ X!`.

*Why the bind and not the right's run first:* `run-⟨⟩`'s coercion
lives in a renamed environment that is not the cast's.  The row needs
no validity premise: `inst-value` runs `Vr •` to a value.

* `rightInstRow` [proof/LR/RightInst.agda:633](../proof/LR/RightInst.agda)
* `path` [proof/LR/RightInst.agda:252](../proof/LR/RightInst.agda),
  `nonVarL` [proof/LR/RightInst.agda:229](../proof/LR/RightInst.agda),
  `wkRv` [proof/LR/RightInst.agda:220](../proof/LR/RightInst.agda),
  `ℰ-bind₂ᵀ` [proof/LR/Expression.agda:463](../proof/LR/Expression.agda),
  `ℰ-runR` [proof/LR/CastLemma.agda:1110](../proof/LR/CastLemma.agda),
  `𝒱-ren` [proof/LR/SubstLemma.agda:336](../proof/LR/SubstLemma.agda)

## The link rows

After the one row for a right `ν̅`, the induction hypothesis meets
sources and targets whose head is `∀⊑ᴸ`.  They are dispatched by one
function, `linkRow` (`LinkRows.linkRows`, with `genLinkVal` as a module
parameter because `LinkGen` imports `LinkRows` for its type), which
copies the induction's dispatch (`instRow`, `bangRow`, `projRow`,
`genRow`, …) rather than importing it, since `CastInduction` imports
`LinkRows`.  Example: `step∀ c c′ … p r` with `p = ∀⊑ᴸ …` calls
`linkRow (∀ᶜ c) c′ … (inj₁ isLink)`; a left `？ c` against a right
`？ c′` with target `∀⊑ᴸ` goes to `case？？` through
`LinkRows.projRow`.  The rows:

* `linkToOnly↦`, `linkToOnly∀` (`LinkToOnly`, a linked source into a
  left-only target, against a right value cast `↦` or `∀ᶜ`): read the
  source's link clause in the goal's own world `leftW w′ t` (the right
  does not move), at the entry `pairEntryOf β E` for the goal's
  left-only entry `E`.  Example: target entry `seals α [] [] (ι⊑★)`,
  link entry `seals α [] [rseal β₁] (ι⊑★)`.
* `onlyToLink` (`LinkRowsOnly`, a left-only source into a linked
  target): takes `C′ ≢ ★` and reads the source at the unsealed entry.
* `linkToLink`, `linkLL` (`LinkLL`): read the source at the target's
  `NewLink` once the two `rvar`s agree.  Example: left
  `∀ᶜ (id X ↦ id X)`, right `id Y ↦ id Y`, from `∀X.X→X ⊑ Y→Y` (`X`
  linked to `Y`) to the same: both clauses are read at
  `seals α [] [rseal β] (★⊑★)` with `β` `Y`'s name.  The other shapes
  of the left cast alone are refuted by positions (`CaseLAllShapes`:
  `crossPLL`, `crossLPL`, `crossOLL`, `crossLOL`, `instLinkL`,
  `genLinkL`; `LinkPos`).
* `instLink` (`LinkInst`, a left `inst` from a linked source): reads
  the source's link clause in the cast's own world, `β` being the
  store name `Y` reads as (`rvN`); the target's new leaf is `no₀`'s
  `seals 0 [] [] (★⊑★)`.  Example: left `inst (？X ↦ X!)` on `Λ ƛ x`,
  right `？Y ↦ Y! : Y→Y ∼ ★→★` on `ƛ y` with `Y` read as `β`, from
  `∀X.X→X ⊑ Y→Y` (`X` linked to `Y`) to `★→★ ⊑ ★→★`.  The left runs
  to `(ƛ x)⟨α♯ ↦ α♭⟩`, the right is `(ƛ y)⟨β♯ ↦ β♭⟩`; on the
  arguments `3⟨ℕ!⟩` both unseal back to `3⟨ℕ!⟩`, read through the link
  entry `seals α [] [rseal β] (★⊑★)`, and `α` never reaches the
  target's leaf.
* `genLinkVal` (`LinkGen`, a left `gen` into a linked target, against
  a right value cast): the left's new name `α` is tagged
  `(nothing, E_T)`, where `E_T` is the link entry `E_L` without its
  outer `rseal β`.  `LinkGen` gets `E_T` by matching the clause's
  `PairEntry` (as `onlyToLink` does), so `E_L` is `pairEntryOf β E_T`,
  and it reuses `LinkRowsOnly`'s interpretations (`δBO`, `srcOL≈`),
  which are generic in the tag; `LinkGenRel` has `toKeptLink`,
  `fromKeptLink`.  Example: left `gen (X! ↦ ？X) : ★→★ ∼ ∀X.X→X` on
  `ƛ x`, right `Y! ↦ ？Y` on `ƛ y` with `Y` read as `β`, from
  `★→★ ⊑ ★→★` to `∀X.X→X ⊑ Y→Y` (`X` linked to `Y`).  With
  `E_L = seals α [] [rseal β] (ι⊑★)`, the left `3⟨α♯⟩` steps to
  `3⟨α♯⟩⟨α!⟩⟨？α⟩ —→ 3⟨α♯⟩` against the right's `3⟨ℕ!⟩⟨β♯⟩`.
  *Why not `E_L`:* the flipped `toP` row relates `3⟨α♯⟩⟨α!⟩` to the
  right after its unseal, `3⟨ℕ!⟩`; read through `E_L` that would need
  `3⟨ℕ!⟩` sealed by `β` again.  A tag `(just β, …)` fails too: the
  right has no `β!` injection.

* `linkRows` [proof/LR/LinkRows.agda:600](../proof/LR/LinkRows.agda)
* `genLinkVal` [proof/LR/LinkGen.agda:399](../proof/LR/LinkGen.agda)
* `instLink` [proof/LR/LinkInst.agda:391](../proof/LR/LinkInst.agda)
* the other rows: `linkToOnly↦` [proof/LR/LinkToOnly.agda:424](../proof/LR/LinkToOnly.agda),
  `linkToOnly∀` [proof/LR/LinkToOnly.agda:436](../proof/LR/LinkToOnly.agda),
  `onlyToLink` [proof/LR/LinkRowsOnly.agda:389](../proof/LR/LinkRowsOnly.agda),
  `linkToLink` [proof/LR/LinkLL.agda:469](../proof/LR/LinkLL.agda),
  `linkLL` [proof/LR/LinkLL.agda:368](../proof/LR/LinkLL.agda)
* the dispatch: `linkRow` [proof/LR/CastInduction.agda:133](../proof/LR/CastInduction.agda),
  `instRow` [proof/LR/LinkRows.agda:416](../proof/LR/LinkRows.agda),
  `bangRow` [proof/LR/LinkRows.agda:300](../proof/LR/LinkRows.agda),
  `projRow` [proof/LR/LinkRows.agda:323](../proof/LR/LinkRows.agda),
  `genRow` [proof/LR/LinkRows.agda:509](../proof/LR/LinkRows.agda),
  `case？？` [proof/LR/CaseBProj.agda:519](../proof/LR/CaseBProj.agda)
* the impossible rows: `crossPLL` [proof/LR/CaseLAllShapes.agda:69](../proof/LR/CaseLAllShapes.agda),
  `crossLPL` [proof/LR/CaseLAllShapes.agda:80](../proof/LR/CaseLAllShapes.agda),
  `crossOLL` [proof/LR/CaseLAllShapes.agda:91](../proof/LR/CaseLAllShapes.agda),
  `crossLOL` [proof/LR/CaseLAllShapes.agda:100](../proof/LR/CaseLAllShapes.agda),
  `instLinkL` [proof/LR/CaseLAllShapes.agda:152](../proof/LR/CaseLAllShapes.agda),
  `genLinkL` [proof/LR/CaseLAllShapes.agda:162](../proof/LR/CaseLAllShapes.agda)
* helpers: `pairEntryOf` [proof/LR/LemmaL.agda:141](../proof/LR/LemmaL.agda),
  `toKeptLink` [proof/LR/LinkGenRel.agda:103](../proof/LR/LinkGenRel.agda),
  `fromKeptLink` [proof/LR/LinkGenRel.agda:216](../proof/LR/LinkGenRel.agda),
  `δBO` [proof/LR/LinkRowsOnly.agda:125](../proof/LR/LinkRowsOnly.agda),
  `srcOL≈` [proof/LR/LinkRowsOnly.agda:266](../proof/LR/LinkRowsOnly.agda)

## Case 7: reading a clause in another world

Case 7 is a left `∀ᶜ` against a right `ν`.  Its producers take the
source's clause at the same new names' world and return its tag
(`MainP`, `MainO`): at `∀ᶜ (id X ↦ id X)` on both sides, the target's
clause at `pairW w′ np t` reads the source's at the same world.  Into
`∀⊑∀` (`Case7Gen.MainG`) the case reads the source's left-only clause
in `midW w′ np` (`w′` with only `β` added, the entry tagged at `β`)
and moves it to `pairW w′ np t` by `ℰ-swap` (`TagSwap`: worlds equal
but for pointwise-equal tags).  Example: right `gen` at
`∀X.X→★ ⊑ ∀Y.Y→Y`, new names `α`, `β`.  The induction hypothesis is
at the bodies, where the right body's variable is bound by the
right's `gen` and paired with nothing: the source's left-only
variable is read as `gen`'s orphan by renaming along `toGonly`
(`only Φ` to `gonly Φ`: the left the identity, the right `suc`), and
results are moved back by `𝒱-ren`.  `case7` and
`case7o` take the right cast's validity (`ValidR`, as `case↦↦`):
`Vr ⟨ νᶜ … ⟩` is a value by `♯-ν`.

* `case7` [proof/LR/Case7.agda:60](../proof/LR/Case7.agda),
  `case7o` [proof/LR/Case7.agda:40](../proof/LR/Case7.agda),
  `MainP` [proof/LR/Case7Pair.agda:311](../proof/LR/Case7Pair.agda),
  `MainO` [proof/LR/Case7Body.agda:294](../proof/LR/Case7Body.agda),
  `MainG` [proof/LR/Case7Gen.agda:649](../proof/LR/Case7Gen.agda),
  `midW` [proof/LR/Case7Gen.agda:624](../proof/LR/Case7Gen.agda),
  `toGonly` [proof/LR/Case7Gen.agda:637](../proof/LR/Case7Gen.agda),
  `ℰ-swap` [proof/LR/TagSwap.agda:33](../proof/LR/TagSwap.agda)

## The guarded left-only clause reuses the plain one

At a body that is not a variable and contains one, `Gᵇ≻ₙ⟦ p ⟧` and
`𝒱≻ₙ⟦ p ⟧` agree at every stage (`Gᵇ→𝒱`, `𝒱→Gᵇ`), so the cases of
the left-only clause serve the guarded one.  Example: at `X → ★`,
stage 0 is everything on both sides, and stage `k+1` is
`funStar ≻ k` on both.  The dead clause's hypotheses (`hypDead`) extend the
left only; the right is `CastHyp-↑` along `pairW⊒`.  Example: left
`∀ᶜ (id ★)`, right `(Λ ($1 ⟨ℕ!⟩)) ⟨∀★!⟩`, at `∀X.★ ⊑ ★`.

* `Gᵇ→𝒱` [proof/LR/CaseLAll.agda:84](../proof/LR/CaseLAll.agda),
  `𝒱→Gᵇ` [proof/LR/CaseLAll.agda:99](../proof/LR/CaseLAll.agda),
  `hypDead` [proof/LR/CaseLAll.agda:538](../proof/LR/CaseLAll.agda),
  `CastHyp-↑` [proof/LR/CastLemma.agda:899](../proof/LR/CastLemma.agda)

## Where `GenSafe` comes from in the cast lemma

`CastHyp` carries no eagerness, and validity only of right casts
(`validAt`).  `GenSafe` of a left `gen` body comes from `Eager` and
`NotInst`, which the callers pass (`CaseLGen`'s `genSafeS`).
Example: a `gen` body `inst c₀` embeds as `ν̅`, and `V⟨ν(ν̅ …)⟩` is not
a value.  A producer of a `gen` without a source clause sets the tag
from its own leaf: `(nothing, entryᴼ no)` (`CaseLGen.tG`) or
`(just β, entryᴺ np)` (`CaseGenGen.tP`).  Example: left
`(ƛ x)⟨ν(X! ↦ ？X)⟩`: `？α` applied to `W⟨α!⟩` reads
`tag α = (nothing, E)`, the entry `X⊑★` needs.

* `NotInst` [proof/LR/EagerCast.agda:34](../proof/LR/EagerCast.agda),
  `genSafeS` [proof/LR/CaseLGen.agda:126](../proof/LR/CaseLGen.agda),
  `tG` [proof/LR/CaseLGen.agda:384](../proof/LR/CaseLGen.agda),
  `tP` [proof/LR/CaseGenGen.agda:335](../proof/LR/CaseGenGen.agda)

## `InstValue`: runs of `V α` and of a `ν̅` cast

`inst-value` runs `V •` to a value, which is why `rightInstRow` needs
no validity premise.  `inst-cast-value` needs the cast's validity,
since a `ν̅` body `νβ. ν̅γ. d` (whose `ν` body is not `GenSafe`) stops
at `U ⟨ νᶜ (ν̅ᶜ d) ⟩`.  The side conditions `NonVar A` and `0 ∈ A` of
`ν̅` and `∀⊑` stay: `(Λ (true ⟨𝔹!⟩)) ⟨∀ᶜ (？ℕ)⟩ : ∀X. ℕ` blames once
it is applied to a name and run.

* `inst-value` [proof/TypeSafety/InstValue.agda:524](../proof/TypeSafety/InstValue.agda)
* `inst-cast-value` [proof/TypeSafety/InstValue.agda:536](../proof/TypeSafety/InstValue.agda)

## `compat-Λ⊑`: the right's run read once

`compat-Λ⊑Λ` steps both sides by `β-Λ•` and reads the premise at
`pairW w′ np (just β, E)`.  `compat-Λ⊑` reads the premise at the body
once, at `w` with a placeholder name `no₀ w` (entry
`seals 0 [] [] (★⊑★)`), to get the right's run, and then replays that
run at each clause (`ℰ-stepReplay`).  Example: the right
`(ƛ x) · (ƛ x)` runs one step to `ƛ x`.  Into `★` the injection is
read off by a case split on `p` (`injOf≺`, `injOf≻`).

* `compat-Λ⊑` [proof/LR/CompatLamOnly.agda:460](../proof/LR/CompatLamOnly.agda),
  `no₀` [proof/LR/CompatLamOnly.agda:105](../proof/LR/CompatLamOnly.agda),
  `injOf≺` [proof/LR/CompatLamOnly.agda:136](../proof/LR/CompatLamOnly.agda),
  `injOf≻` [proof/LR/CompatLamOnly.agda:154](../proof/LR/CompatLamOnly.agda)

## `CompatCast`'s base cases at a variable

The base cases at a variable are generic in the ground instance
(`tagO*`, `tagP*`, `projO*`, `projP*`), since a cross-mode variable's
cast embeds as a plain `_!`, not as a tag at a variable.  Example: for
`ν ‼ Z ≡ ★∼X∼★`, `toW sL Z eq to★-cross` is `_! ⦃ X∼★ᶜ eq ⦄ (id α)`.
`compat-⟨⟩` takes the cast lemma as an argument; `compat-⊑⟨⟩` uses
`castLemmaR` (the right cast alone).

* `tagO*` [proof/LR/CompatCast.agda:200](../proof/LR/CompatCast.agda),
  `tagP*` [proof/LR/CompatCast.agda:216](../proof/LR/CompatCast.agda),
  `projO*` [proof/LR/CompatCast.agda:234](../proof/LR/CompatCast.agda),
  `projP*` [proof/LR/CompatCast.agda:245](../proof/LR/CompatCast.agda),
  `toW` [proof/LR/CastLemma.agda:277](../proof/LR/CastLemma.agda)

## Finding F3: why the relation has linked variables

Example rows: a left `∀X. c₁` against a right `ν̅β. c₁′`, from
`∀⊑ p₁` (`X` left-only) to `∀⊑∀ r₁`; a left `νX. c₁` against a right
`ν̅β. c₁′`, into `∀⊑∀`.  The right runs first:

    Vr ⟨ν̅β. c₁′⟩  —→  νβ:=★. Vr β ⟨c₁′⟩  —→[β₁:=★]  (Vr β₁) ⟨c₁′⟩  —↠  U

`Vr β₁` is created only by `ν-step`, so no frame takes `Vr` to it,
and the hypothesis at `c₁` against the whole `ν̅β. c₁′` gives a
left-only conclusion where the goal is a pair clause.  What relates
the left value to `U` has a right variable bound to the existing name
`β₁`, which a correspondence without `rvar` cannot state.  Eager casts
stack such binders without bound, for example the right chain
`ν̅Y. ν̅W. νY′. (Y′! → Y♯ → W♯ → ？Y′)` against
`∀X. ν̅Z. ν̅V. (id_X → Z♯ → V♯ → id_X)`, so the fact must be a `𝒱`
fact that holds between any two levels.

Option Q ([step2-q-check.md](step2-q-check.md)) adds it to the
relation: `rvar`, `link`, `∀⊑ᴸ` and `allLink` ("Linked variables"),
lemma L, and one row for every right `ν̅` ("The one row for a right
`ν̅`").  The cast lemma's own induction on cast size then peels the
levels one at a time, in any order.

*History.*  Step 1a proved these rows by relating the left to
`Vr ⟨c₁′[★/0]⟩`, a term reached from `Vr` by a frame, which Step 2's
rules never form.  A first Step 2 route (option P,
[step2-f3-check.md](step2-f3-check.md)) went down to the innermost
bodies and needed an inner induction whose invariant is not a `𝒱`
fact; option Q replaced it.

## Finding F4: links in the target are inhabited

Q's paper check listed the new rows by their sources, all linked.
With a right cast, the target can be linked too, through a function's
domain (`flipHyp` swaps source and target):

    Φs = Φt = rvar [],  left ∀ᶜ (id X ↦ id X),  right id Y ↦ id Y
    source = target = ∀⊑ᴸ rv-here (X⊑Y ↔-link-here ⇒ X⊑Y ↔-link-here)

and, the flip of `linkToOnly`, source `∀⊑ (X⊑★ ⇒ X⊑★)` against
target `∀⊑ᴸ (X⊑Y ⇒ X⊑Y)` with right `Y! ↦ ？Y`.  The second needs the
link entry `seals α Xs (rseal β ∷ Ys) c` without its seal to be a
left-only entry, which holds: `repR Ys c ≡ ★` gives `RightStar Ys c`.
Not a counterexample: these are the rows `linkToLink`, `linkLL` and
`onlyToLink` of "The link rows", which are proved.

* `flipHyp` [proof/LR/CastLemma.agda:857](../proof/LR/CastLemma.agda),
  `linkToLink` [proof/LR/LinkLL.agda:469](../proof/LR/LinkLL.agda),
  `linkLL` [proof/LR/LinkLL.agda:368](../proof/LR/LinkLL.agda),
  `onlyToLink` [proof/LR/LinkRowsOnly.agda:389](../proof/LR/LinkRowsOnly.agda)

## The conversion lemma

A generated reveal turns values related with `X` read as a store name
`α` into values related with `X` read as its representation; a conceal
goes back (`proof/LR/ConvLemma.agda`, the hypotheses `ConvI`
[proof/LR/ConvLemma.agda:674](../proof/LR/ConvLemma.agda)):

    if 𝒱ᵈₖ⟦ p ⟧ δs Vl Vr then
       ℰᵈₖ⟦ p ⟧ δt (Vl ⟨ A⟪α↑R⟫ ⟩) (the right's reveal of Vr)

by induction on `p`; at `★` the right is not converted.  The converted
variable can be paired, left-only, dead, or none (a store variable no
variable of `Φ` stands for).  A `∀` clause's body runs after a pure
`β-∀•` step on each side that converts, at the clause's new names.

The hypotheses are syntactic.  Example: converting `X` in `X ⇒ Y`,
where `Y`'s leaf is the entry of a store name `γ ≠ α`, the generated
reveal leaves `id_γ` at `Y`'s position, which steps by `β-id`; so the
lemma asks only that every other variable's leaf be the same entry
under both interpretations and its left type be `★` or a store name
other than `α`.

`ConvLemma` holds the lemma's cases (the variable cases, `FunConv`,
`PairConv`, `OnlyConv`, `DeadConv`, `ConMb`) but no module assembles
them into an induction, and no other module uses them: the type
application's reveal is proved with a substitution target (next
section, and Finding F1), and the cast lemma's runs wrap no generated
reveal.  The definitions of `ConvLemma` that `RevealSubst`,
`TyAppReveal` and the cast lemma's cases use are the helpers (`CMode`,
`RId`, `PreB`, `PreM`, `pre≡`, `pre-typed`, `SelfI-pair`, …).

*History.*  Step 1a closed every semantic leaf under conversions, by
an induction proved together with the lemma; with entries as leaves
that closure is not needed.

* `FunConv` [proof/LR/ConvLemma.agda:1736](../proof/LR/ConvLemma.agda),
  `PairConv` [proof/LR/ConvLemma.agda:1905](../proof/LR/ConvLemma.agda),
  `OnlyConv` [proof/LR/ConvLemma.agda:2084](../proof/LR/ConvLemma.agda),
  `DeadConv` [proof/LR/ConvLemma.agda:2267](../proof/LR/ConvLemma.agda),
  `ConMb` [proof/LR/ConvLemma.agda:190](../proof/LR/ConvLemma.agda),
  `CMode` [proof/LR/ConvLemma.agda:98](../proof/LR/ConvLemma.agda),
  `RId` [proof/LR/ConvLemma.agda:306](../proof/LR/ConvLemma.agda),
  `PreB` [proof/LR/ConvLemma.agda:362](../proof/LR/ConvLemma.agda),
  `PreM` [proof/LR/ConvLemma.agda:483](../proof/LR/ConvLemma.agda),
  `pre≡` [proof/LR/ConvLemma.agda:366](../proof/LR/ConvLemma.agda),
  `pre-typed` [proof/LR/ConvLemma.agda:550](../proof/LR/ConvLemma.agda),
  `SelfI-pair` [proof/LR/ConvLemma.agda:972](../proof/LR/ConvLemma.agda)

## The type application's reveal

`tyAppPair` [proof/LR/TyAppReveal.agda:652](../proof/LR/TyAppReveal.agda)
and `tyAppOnly`
[proof/LR/TyAppReveal.agda:699](../proof/LR/TyAppReveal.agda) relate
the binders of a type application: values related at `∀⊑∀ p` (at
`∀⊑ p`), instantiated at the type arguments, are related at `r`, the
derivation at the substituted types.  The body's reveal
`A⟪α↑T⟫` is proved by the reveal with a substitution target
(`revS` [proof/LR/RevealSubst.agda:2036](../proof/LR/RevealSubst.agda),
`conS` [proof/LR/RevealSubst.agda:2091](../proof/LR/RevealSubst.agda),
hypotheses `RevI`): values related at `p` with `X ↦ E` (the binder's
new names' entry, whose contents are `q`, the type arguments'
precision, under the current interpretation) become, after the reveal,
related at `p[X := q]` under the current interpretation.  The
hypotheses hold at every stage, so there is no stage bound, and the
guarded clause `allOnlyG` reads the same entry as `allOnly`.  The
reveal reads only the leaf, never a tag.

Example: `X ⇒ X ⊑ ★` with `E = seals α [] [] (ι⊑★)` gives
`ℕ ⇒ ℕ ⊑ ★`.

* `νPair` [proof/LR/TyAppReveal.agda:178](../proof/LR/TyAppReveal.agda),
  `νOnly≺` [proof/LR/TyAppReveal.agda:200](../proof/LR/TyAppReveal.agda),
  `νOnly≻` [proof/LR/TyAppReveal.agda:213](../proof/LR/TyAppReveal.agda)
* `bodyP` [proof/LR/TyAppReveal.agda:496](../proof/LR/TyAppReveal.agda),
  `bodyO` [proof/LR/TyAppReveal.agda:620](../proof/LR/TyAppReveal.agda)
* `RevI` [proof/LR/RevealSubst.agda:120](../proof/LR/RevealSubst.agda)

In the substitution lemmas of the `∀` clauses the new name's entry is
the same on both sides, so the bound variable agrees by `refl`.

## Finding F1: the type application's reveal cannot land at an interpretation

Example: `(ΛX. λx:X. x) [ℕ]` against `(ΛX. λx:X. x) ⟨ … ⟩` of type `★`
(the `•⊑` case, in `≻`).  The left binder allocates `α := ℕ`, and
`(ΛX. …) α` is related at the body `X ⇒ X ⊑ ★` with `X ↦ E`,
`E = seals α [] [] (ι⊑★)`.  The reveal `α♯ → α♭` then takes the
argument `3` to `3 ⟨ α♯ ⟩`, and the result back to `3`.  The
conversion lemma concludes at the same derivation under a target
interpretation, so here it would need
`entry (leaf δt X) 3 (3 ⟨ ℕ! ⟩)`; but every entry starts with a left
seal (`entry … (seals …) ($ 3) _` is empty), so no target
interpretation works.  (Step 1a avoided this with a semantic leaf
that read `𝒱` at the type argument's precision; entries are syntax.)

The statement that fails is the proof's own lemma, not the design: the
values are related at the substituted derivation
`(X ⇒ X ⊑ ★)[X := ι⊑★] = ℕ ⇒ ℕ ⊑ ★`.  So the type application's reveal
is proved with a substitution target (above); the relation and the
rules are unchanged.

## Seal spots

A generated coercion's mode moves as it is built: the domain of `→` is
at `flipᵐ μ`, the body of `∀` at `extᵐ μ`.  Example: in
`(α ⇒ α)⟪α↑ℕ⟫ = α♯ → α♭`, the seal `α♯` is at `flipᵐ μ` and the unseal
`α♭` at `μ`.  The lemmas about generated coercions therefore take a
mode with the proof that `α` is sealable at it, packaged as one value:

    record Spot (α : TyVar Δ) : Set where
      field  {spotᵐ} : Env∼ Δ
             spot‼   : spotᵐ ‼ α ≡ X♯

with `flipₛ`, `sucₛ`, `renₛ` for the moves and `sealₛ α` for the mode
`sealᵐ` that the compiler uses.  The record is needed because Agda
cannot infer `μ` from a proof of `μ ‼ α ≡ X♯` (the mode is not
determined by the equation), so passing the two separately leaves the
mode as an unsolved metavariable at every use.  Example: `compat-•⊑•`
reads the program's reveal, renamed twice, at the spot
`renₛ (keep ρL) (renₛ (keep ηL) (sealₛ zero))`.

* `Spot` [proof/LR/ConvSyntax.agda:218](../proof/LR/ConvSyntax.agda)
* `flipₛ` [proof/LR/ConvSyntax.agda:242](../proof/LR/ConvSyntax.agda),
  `sucₛ` [proof/LR/ConvSyntax.agda:246](../proof/LR/ConvSyntax.agda),
  `renₛ` [proof/LR/ConvSyntax.agda:250](../proof/LR/ConvSyntax.agda),
  `sealₛ` [proof/LR/ConvSyntax.agda:255](../proof/LR/ConvSyntax.agda)

## From the fundamental lemma to the guarantee

`dgg` [proof/LR/Guarantee.agda:438](../proof/LR/Guarantee.agda) takes
no premise; `dynamic-gradual-guarantee` is `dgg`, and
`GradualGuaranteeExamples` applies it unparameterized.

* `closedℰ` [proof/LR/Guarantee.agda:148](../proof/LR/Guarantee.agda): at
  `Φ = []`, the initial world and the empty interpretation, related closed
  programs are in `ℰᵈₙ` for both directions and every `n`.
* the initial world: `w₀` [proof/LR/Guarantee.agda:120](../proof/LR/Guarantee.agda)
* Adequacy, by determinism. If the left reaches `V` in `k` steps,
  `ℰ≺ (k + n + 1)` can only be its third disjunct, so the right reaches a value
  related at stage `n`
  (`rightOf` [proof/LR/Guarantee.agda:269](../proof/LR/Guarantee.agda));
  `leftOf` [proof/LR/Guarantee.agda:292](../proof/LR/Guarantee.agda) is the mirror in `≻`, where the left may blame. Divergence (parts 2
  and 4) is the contrapositive of convergence on the other side.
* The observation at a base type is read off `𝒱` at stage 0: at
  `ι⊑ι` both values are `$κ`, at `ι⊑★` (in `≺`) the right value is
  `$κ ⟨ ι! ⟩`, and into a base type only `ι⊑ι` applies.


# 11. Relational parametricity and contextual equivalence

Design note: [one-relation.md](one-relation.md).  The relation is the
guarantee's (Section 10).  There is no other relation and no hypothesis.

## Parametricity

    Theorem (parametricity).  If ∅ ∣ ∅ ⊢ M ⦂ A in the source (derivation
      M⊢), then (compileᴱ M⊢, compileᴱ M⊢) ∈ ℰᵈₙ⟦ A ⊑ A ⟧ in the empty
      world, for both directions d and every stage n.

    Theorem (parametricity-open).  The same under type variables Δ and
      term variables Γ, for the semantic judgment.

Proof: a compiled program is more precise than itself, so the guarantee's
fundamental theorem applies (`refl⊑`).  This gives relations between
unrelated types because the `∀` clause quantifies over the new names'
entries, and an entry may end in `atom(A, A′, R)` for any `R` (Section 10,
"Entries and descriptors").

Example: `M = ΛX. λx. x : ∀X. X ⇒ X`.  Give the new names α, β the entry
with `R = {(3, true)}`.  Then `3 ⟨ α♯ ⟩` and `true ⟨ β♯ ⟩` are related at
`X`, so the results of `M α` and `M β` on them are sealed values whose
payloads `R` relates: `3` and `true`.

* `parametricity` [Parametricity.agda:38](../Parametricity.agda),
  `parametricity-open` [Parametricity.agda:43](../Parametricity.agda)
* `refl⊑` [proof/LR/Refl.agda:61](../proof/LR/Refl.agda)

## Contextual equivalence

`Γ ⊢ M ≃ M′ ⦂ A`: in every compiled source context of base type whose hole
has type `A` in `Γ`, the two programs return the same constants, and one
blames, or diverges, if and only if the other does.  `Γ ⊢ M ≲ M′ ⦂ A` is
approximation up to blame.  For closed programs `M ≃ᶜ M′ ⦂ A` allows the
hole under any binders.  `Q ≈ᶜᵗˣ Q′` ranges over all contexts of the cast
calculus.

    Theorem (related-≃).  If M and M′ are related at A ⊑ A both ways,
      then Γ ⊢ M ≃ M′ ⦂ A.  Related one way: Γ ⊢ M ≲ M′ ⦂ A (related-≲).

Example: `λx:★. (λz:★. z) ((λy:ℕ. y) x)` approximates the same program with
`y:★`, up to blame (`precision-≲`).  Applied to `true`, the first blames
and the second returns `true`
([ContextualRuns.agda](ContextualRuns.agda), checked).

* `SrcCxt` [ContextualEquivalence.agda:99](../ContextualEquivalence.agda), `Obs≃` [ContextualEquivalence.agda:173](../ContextualEquivalence.agda),
  `_≈ᶜᵗˣ_` [ContextualEquivalence.agda:85](../ContextualEquivalence.agda), `_≃ᶜ_⦂_` [ContextualEquivalence.agda:197](../ContextualEquivalence.agda)
* `related-≲` [Parametricity.agda:48](../Parametricity.agda), `related-≃` [Parametricity.agda:53](../Parametricity.agda),
  `precision-≲` [Parametricity.agda:58](../Parametricity.agda)
* `_⊢_≃_⦂_` [ContextualEquivalence.agda:186](../ContextualEquivalence.agda),
  `_⊢_≲_⦂_` [ContextualEquivalence.agda:182](../ContextualEquivalence.agda),
  `_≲ᶜ_⦂_` [ContextualEquivalence.agda:193](../ContextualEquivalence.agda),
  `Obs≲` [ContextualEquivalence.agda:164](../ContextualEquivalence.agda)
* contexts of the cast calculus: `Cxt` [ContextualEquivalence.agda:47](../ContextualEquivalence.agda); plugging: `_⟪_⟫` [ContextualEquivalence.agda:62](../ContextualEquivalence.agda),
  `_⟦_⟧` [ContextualEquivalence.agda:128](../ContextualEquivalence.agda),
  `Fits` [ContextualEquivalence.agda:147](../ContextualEquivalence.agda)


# 12. Free theorems

Each free theorem applies `parametricity` to a closed compiled program `F`
of a polymorphic type, with relations chosen for the type variables, and
reads off the result of a run.  For `F : ∀X. B` write `F [A]` for the
compiled type application (Section 7)

    F [A]  =  tyApp F B A  =  να:=A. F α ⟨ B⟪α↑A⟫ ⟩

and `F [A] [B]` for two of them.  Every theorem assumes that the run
returns a value `W` (`free-id-blames`: that it blames).  "`W` is `a`"
(`IsTm a W`) means `a`, closed, weakened into the names the run allocated.
Arguments are values of the cast calculus; those of the second instance
(`a′`, `b′`, `z′`) must be typed.

The statements are in [FreeTheorems.agda](../FreeTheorems.agda); the
proofs are in `proof/LR/FreeTheorems.agda`, `FreeIter.agda`, `FreeK.agda`
and `FreeComp.agda`, and in `proof/Contextual/`.  Examples checked by
`refl` are in [FreeTheoremRuns.agda](FreeTheoremRuns.agda),
[OneRelationRuns.agda](OneRelationRuns.agda),
[FreeCompRuns.agda](FreeCompRuns.agda),
[ParamNuRuns.agda](ParamNuRuns.agda) and
[IdWrapRuns.agda](IdWrapRuns.agda).

| Theorem | Type of `F` | If the instance returns `W`, then |
|---|---|---|
| `free-id` | `∀X. X ⇒ X` | `F [A] a` returned `a`, and `F [A′] a′` returns `a′` |
| `free-const` | `∀X. X ⇒ ι` | `W` is a constant, and `F [A′] a′` returns the same one |
| `free-choice` | `∀X. X ⇒ X ⇒ X` | `F [A′] a′ b′` returns, and both choose the same argument |
| `free-empty` | `∀X. X` | impossible |
| `free-iter-id` | `∀X. (X ⇒ X) ⇒ X ⇒ X` | at the identity and `z`, `W` is `z`, and `F [A′] (λx. x) z′` returns `z′` |
| `free-k` | `∀X. ∀Y. X ⇒ Y ⇒ X` | `W` is `a` under reflexive proxies, and `F [A′] [B′] a′ b′` returns `a′` under them |
| `free-comp` | `∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y` | `F [A] [B] f a ≃ᶜ f a ⦂ B` |

Examples (checked): `(ΛX. λx. λy. y) [𝔹] · true · false —↠ false`;
`(ΛX. λx. 7) [ℕ] · 3 —↠ 7` and `(ΛX. λx. 7) [𝔹] · true —↠ 7`;
`(ΛX. λs. λz. s (s z)) [ℕ] · (λx. x) · 4 —↠ 4`.

* `free-id` [FreeTheorems.agda:55](../FreeTheorems.agda), `free-id-blames` [FreeTheorems.agda:66](../FreeTheorems.agda),
  `free-const` [FreeTheorems.agda:87](../FreeTheorems.agda), `free-choice` [FreeTheorems.agda:96](../FreeTheorems.agda),
  `free-empty` [FreeTheorems.agda:108](../FreeTheorems.agda), `free-iter-id` [FreeTheorems.agda:114](../FreeTheorems.agda),
  `free-k` [FreeTheorems.agda:134](../FreeTheorems.agda)
* `free-id-⊑` [FreeTheorems.agda:75](../FreeTheorems.agda): against a less precise
  program of type `★ ⇒ ★`, parametricity and graduality at once
* "`W` is `a`": `IsTm` [proof/LR/FreeTheorems.agda:90](../proof/LR/FreeTheorems.agda)

## How a free theorem is proved

The entries of the new names hold a chosen relation (`atomOf R`).  The
instance's `∀` clause applies at that entry, and the generated reveal
seals the arguments and unseals the result, so the results are related by
`R` (`atPair`).

Example (`free-id`, `A = ℕ ⇒ ℕ`, `a = g = λy. y`, against `A′ = 𝔹`,
`a′ = true`): `R = {(g, true)}`.  The reveal `α♯ → α♭` makes `g ⟨ α♯ ⟩`,
related at `X` to `true ⟨ β♯ ⟩`; `F`'s `∀` clause returns sealed values with
payloads in `R`; and `α♭` opens the left one to `g`.

* `atPair` [proof/LR/FreeTheorems.agda:398](../proof/LR/FreeTheorems.agda),
  `Exactly` [proof/LR/FreeTheorems.agda:708](../proof/LR/FreeTheorems.agda)
* `atomOf` [proof/LR/Observe.agda:65](../proof/LR/Observe.agda),
  `PRel` [proof/LR/Observe.agda:55](../proof/LR/Observe.agda)

## Reflexive proxies and `free-k`

A reflexive proxy (`Refl⇝ q`) is a coercion built from `id` at atoms,
`→` and `∀`.  The generator of Section 5 walks the whole type, also the
parts in which the binder's name does not occur, down to their atoms.
Since `id` exists only at atoms, it leaves a reflexive proxy at each such
part that is not an atom.

Example (checked, `run2-result`): `k2 = ΛX. ΛY. λx. λy. x` at
`[ℕ⇒ℕ] [𝔹]`, applied to `g = λy. y` and `true`.  The second binder's
reveal walks `ℕ ⇒ ℕ`, where `β` does not occur, and leaves
`p = id_ℕ → id_ℕ` on both sides of `X`'s seal:

    ((νβ:=𝔹. (να:=ℕ⇒ℕ. k2 α ⟨ r₁ ⟩) β ⟨ p → β♯ → p ⟩) · g) · true
      —↠  g ⟨ p ⟩ ⟨ α♯ ⟩ ⟨ α♭ ⟩ ⟨ p ⟩
      —→  g ⟨ p ⟩ ⟨ p ⟩                              seal-unseal

So `free-k` is not exact, and the relation chosen for `X` is "`a` under
reflexive proxies" (`Proxied`).  At a base type `β-id` removes the proxies.

* `Refl⇝` [proof/ReflexiveProxy.agda:36](../proof/ReflexiveProxy.agda),
  `Proxied` [proof/LR/FreeK.agda:63](../proof/LR/FreeK.agda)

## Contextual equivalences

If the arguments are compiled values, three free theorems say what a
program can observe: `free-id-≃` (`F [A] a ≃ᶜ a`), `free-const-≃`
(`F [A] a ≃ᶜ κ` for some `κ`) and `free-choice-≃` (`F [A] a b` is `≃ᶜ` to
`a` or to `b`).

For `free-comp` only an equivalence is true.  Example (checked,
[FreeCompRuns.agda](FreeCompRuns.agda)): `F = ΛX. ΛY. λf. λa. f a` at
`[ℕ⇒ℕ] [ℕ⇒ℕ]`, `f = λh. λx. h x` and `g = λy. y`:

    F [ℕ⇒ℕ] [ℕ⇒ℕ] · f · g  —↠  λx. (g ⟨ p ⟩ ⟨ p ⟩) x
    f · g                  —↠  λx. g x

The proxies end up inside the result.  `f` and `a` must be typed values.
`free-comp-cast` is the same equivalence in all contexts of the cast
calculus, and `free-comp-base` says that at a base type both return one
constant.  The proof is parametricity followed by a simulation between
terms that differ in reflexive proxies
([one-relation.md](one-relation.md)).

* `free-id-≃` [FreeTheorems.agda:151](../FreeTheorems.agda), `free-const-≃` [FreeTheorems.agda:160](../FreeTheorems.agda),
  `free-choice-≃` [FreeTheorems.agda:170](../FreeTheorems.agda)
* `free-comp` [FreeTheorems.agda:193](../FreeTheorems.agda), `free-comp-cast` [FreeTheorems.agda:200](../FreeTheorems.agda),
  `free-comp-base` [FreeTheorems.agda:207](../FreeTheorems.agda)

## What the free theorems leave open

Except for `free-id-blames`, no free theorem says anything when the
instance blames or diverges.  Example: in Section 6's `blameExample`,
`λx. λy. y` cast to `∀X. ∀Y. X ⇒ Y ⇒ X` blames at `[ℕ] [𝔹] 42 true` instead
of returning `true`, so the premise of `free-k` does not hold.

`free-id-blames`: if one instance of `F : ∀X. X ⇒ X` blames, then so does
every other.

## Design alternative (b): exact free theorems

[alt-id-at-every-type.md](alt-id-at-every-type.md) records, for a
later decision, the design that would make `free-k` exact: `id_A` at every
type `A`, `β-id` at every type, and a generator that emits `id_B` where its
name does not occur in `B`.  On the example above the reveal becomes
`id_{ℕ⇒ℕ} → β♯ → id_{ℕ⇒ℕ}`, both proxies step away, and the run returns
`g`; the composition example returns `λx. g x`.  The cost: progress fails
for the typed term `(λx. x) ⟨ id_{★⇒★} ! ⟩`, which is neither a value nor a
redex, and the note recommends two new reduction rules (its fix b1).  It
is not scheduled.


# 13. What is unusual about the proofs

Each point with the place in the Agda or notes that supports it.

* **`∀⊑`.**  `∀X. X ⇒ X ⊑ ★ ⇒ ★` is a rule of imprecision
  (Section 2), consistency is "common lower bound", and the guarantee
  holds for the cast calculus.
  The calculus pays with `ν̅` / `ν` casts, and the guarantee
  with the eager normal form of compiled casts (Section 7).

* **Allocation at the binder only.**  A type application compiles to
  c26's binder `να:=A. L α ⟨ c ⟩`, which is the only construct that
  allocates (`ν-step`); a `ν̅` cast becomes a binder.  Instantiation
  `V α` allocates nothing, never blames and substitutes nothing, since
  in the Agda the shift of `V` is part of the constructor `V •`
  (Sections 5 and 6).  Reduction never reads the store, so in the
  logical relation a store is just its size.

* **An observational guarantee.**  The public statement observes only
  constants (`ConstOrInj` in part 1, equal constants in part 3), not
  the logical relation, so the audit surface is the language and the
  compiler, not the relation.  The proof relates final values at every
  type.  Example: part 1 at `(λx:ℕ. x) 3 ⊑ (λx:★. x) 3` says exactly
  "3 or 3 injected".

* **New names instead of codes.**  The `∀` clauses must say what the
  bound variable's values are.  GTSFImp instantiated at any type, so its
  clauses quantified over codes (first-order syntax naming a relation,
  since a `Set`-valued relation quantified inside `Set` lands in
  `Set₁`) and built a semantic leaf from the code below the clause's
  stage.  In GTSFNu every instantiation is at a name, so the clauses
  quantify over new names and their entries, read as store names'
  entries are.  The codes, the semantic leaves and the conversion
  lemma's oracles are gone; the relation's definitions went from 601
  code lines and 166 definitions to 543 and 149.
  The price is that the clause's producer must choose the new left
  name's tag (Section 10, Finding F2), and that the relation needs
  linked variables for a right `ν̅` that runs before the left
  instantiates (Finding F3), which bring it back to 615 code lines
  and 172 definitions (counted when option Q landed).

* **Two step-counting directions.**  The DGG uses two expression
  relations (`≺` counts the left's steps, `≻` the right's), as in New,
  Jamner and Ahmed, because the guarantee is asymmetric in blame and
  divergence.  In `≻` every relation into `★` is guarded (`G`), since
  left-only casts, reveals and instantiations at `★` are not counted.

* **No function extensionality.**  Mode environments (`Env∼`) are
  vectors; order-preserving embeddings are canonical (`ε↪ᵗ` for the
  empty context), so the renaming laws hold on the nose.

* **One relation for graduality and parametricity.**  A new name's entry
  may hold any `Set`-valued relation that does not read the world
  (`atom`), so entries and worlds live in `Set₁` and nothing needs to be
  resized.  The guarantee's fundamental theorem then gives parametricity
  of compiled programs, and `free-id-⊑` uses both at once (Section 11,
  [one-relation.md](one-relation.md)).

* **Rows proved, not assumed.**  In GTSFImp the cast lemma's induction
  has no open hypotheses; the two longest-blocked rows were shown
  reachable by compiled programs before being proved
  ([cast-reachability.md](../../GTSFImp/notes/cast-reachability.md),
  [outer-replay.md](../../GTSFImp/notes/outer-replay.md)).  A proposed
  redefinition of the `∀` clauses was checked on paper and rejected
  ([decoupled-forall.md](../../GTSFImp/notes/decoupled-forall.md)).
  The same holds for GTSFNu's cast lemma: `castLemma : CastLemma` has
  no premise.  The two rows that Step 2's reduction left without a
  route (Finding F3) were not assumed; the relation gained linked
  variables (option Q) so that the induction proves them.


# 14. Where to start reading the Agda

1. `README.md`, then this file.
2. The language: `Types.agda`, `Imprecision.agda`, `Consistency.agda`
   (to `_⊢_∼_` and `refl∼`), `Coercion.agda`, `CastTerms.agda`,
   `Reduction.agda`.  Run the examples in `Example.agda`.
3. The compiler: `Elaborate.agda` (`tyApp`), `EagerCast.agda`.
4. The statement, `GradualGuarantee.agda`, and its examples,
   `GradualGuaranteeExamples.agda`.
5. DGG relation: `proof/LR/Precision.agda`, `proof/LR/Desc.agda`,
   `proof/LR/World.agda`, `proof/LR/Relation.agda`,
   `proof/LR/Semantic.agda`; the type application,
   `proof/LR/CompatTyApp.agda` and `proof/LR/TyAppReveal.agda`; the
   cast lemma's interface, `proof/LR/CastLemma.agda`.
6. The fundamental lemma and the guarantee,
   `proof/LR/Fundamental.agda` and `proof/LR/Guarantee.agda`; the cast
   lemma's dispatch, `proof/LR/CastInduction.agda`.
7. A right `ν̅`: `proof/LR/LemmaL.agda` and `proof/LR/RightInst.agda`;
   the linked rows, `proof/LR/LinkRows.agda`.
8. Parametricity and contextual equivalence: the statements,
   `ContextualEquivalence.agda`, `Parametricity.agda` and
   `FreeTheorems.agda`.
9. Their proofs: `proof/LR/Refl.agda`, `proof/LR/FreeTheorems.agda`,
   `proof/Contextual/Approximation.agda`,
   `proof/Contextual/SourceContexts.agda`.

`proof/DGG/` holds an earlier simulation-based attempt at the
guarantee (cast-term imprecision with world rebasing; much of
`GTSFImp/Rationale.md` is about it); the guarantee is proved through
`proof/LR/`.  Its two type-application rules relate `tyApp` binders,
and its `Elab` is the eager, store-free relation.
`proof/DGG/Examples2.agda` relates c26's Example 12 at the start of
the two runs and at their final values only: cast-term imprecision has
no rule for `V •`, so the states in between are not related.


# 15. Risks of Step 2 checked by hand

Before the port, each risk of Step 2 was run by hand on concrete
programs against the rules of Sections 5, 6 and 10.  None failed
except R3's transfer, which Finding F2 refuted and fix A+ repaired.
**[hand]** means checked by hand; **[sketch]** that the argument is
the shape of a proof, not a proof.

## R1. GenSafe and `(V ⟨ να. c ⟩) α —→ V ⟨ c[α] ⟩`

The result is a value.  Example: O1's `G` computes to
`V = (λy. y) ⟨ να. α! → α? ⟩`, and `V β₁ —→ (λy. y) ⟨ β₁! → β₁? ⟩`, a
value (`c → d` is inert).  In `blameExample`, `νX. νY. (X! → Y! → ？X)`,
the first instantiation gives `V ⟨ νY. (α! → Y! → ？α) ⟩`, a value
because the inner body is `GenSafe`.  The one way to break it, a `ν`
body that starts with `ν̅`, is excluded by `GenSafe` in validity;
compiled casts are eager, and reduction never forms a new `ν` body.
**[hand]**

## R2. Type preservation with modes

The plan's example is typed at every step:

    V ⟨ ν̅α. α♯ → α♭ ⟩                    ν̅'s body: α at X♯, α := ★
    —→ να:=★. V α ⟨ α♯ → α♭ ⟩             ⊢ν: (Σ, α:=★) ⊢♯ α♯ → α♭
    —→[β₁:=★] (V β₁) ⟨ β₁♯ → β₁♭ ⟩        ⊢•: V : ∀X. X ⇒ X
    —→ (λy. y) ⟨ β₁! → β₁? ⟩ ⟨ β₁♯ → β₁♭ ⟩
       inner cast: β₁ at ★∼X (tags), store-lift weakened to α := ★;
       outer cast: β₁ at X♯ (seals)

The tag `β₁!` and the seal `β₁♯` sit in different casts, each with its
own modes; c26's invariant (i) is not needed.  `β-Λ•` needs typing
under `store-lift` to weaken to `store-bind` (a `Λ`-bound variable has
no seals, since it has no store entry); `β-∀•`'s body is at mode
`X∼X`, so it has only `id` at `α`.  **[hand]**

## R3. The cast lemma's intermediate world, in the replay cases

The paper check's counterexample (Section 10, "Replay"): lemma L at
the path `here` (Section 10) uses its hypothesis, the pair clause of
`U` and `W`, at an intermediate world: the hypothesis world with `α`
added on the left and `β₁` on the right, and `β₂` reserved.  In it
`β₁` is the newest store name (taken from the reservation, which the
clause allows), and the re-run of `W β₁` takes the reserved `β₂` for its
`γ`, arriving at the program's `W′` by determinism.  This works for the
second call too (goal world `[α₁, α₁′, α₂] / [β₁, β₂]`): the
intermediate world skips `α₁` and `α₁′` on the left and is `[β₁]` with
`β₂` reserved on the right.  In the intermediate world `α` is paired
with `β₁`, while in the goal's world it is left-only; the transfer
lemmas carry the result over, since the goal copies the hypothesis's tag
(fix A+).  **[hand, sketch]**  For the O1 programs and c26's Examples 20
and 21 (a `ν̅` meeting a `να` value) the re-run allocates nothing, so
the intermediate world needs no reservation.  **[hand]**

## R4. The guarded clause with an entry in place of a semantic leaf

In `≻`, the mp `(ΛX. λx:X. x)` instantiated at `ℕ` (the `•⊑` case:
only the left instantiates) against an lp of type `★`, then applied to
`3` against `3 ⟨ ℕ! ⟩`.  The target is `ℕ ⇒ ℕ ⊑ ★`, read by `G n₁` as
`funStar ≻ (n₁ − 1)`.

* The left binder allocates `α := ℕ` (an uncounted left step in `≻`);
  the proof picks α's entry `E = seals α [] [] (ι⊑★)`.
* The guarded clause at the values' stage `n₁ = k + 1`, at `n′ = n₁`,
  gives the body `X ⇒ X ⊑ ★` by `Gᵇ (k + 1)`, which is `funStar ≻ k`
  with `X ↦ E`: the same budget the target needs.
* An argument pair at stage `m ≤ k`, `3` against `3 ⟨ ℕ! ⟩` at `ι⊑★`:
  the left's reveal seals it to `3 ⟨ α♯ ⟩`; at `X⊑★` the leaf `E`
  peels `α♯` and reads its contents by `G m (ι⊑★)` (guarded, no right
  wrapper).  The result comes back at `X⊑★`, is unsealed by the left's
  `α♭`, and is read by the same `G m′ (ι⊑★)` the target asks for.

So the entry, read at the same stage after peeling the left seal,
gives the `•⊑` case the budget it needs, with no stage bound on the
leaf.
**[hand]**

## R5. Instantiations that reach a `ν̅`

* Under a `∀X` cross (R3): replay, kept.
* At the head of a `να` body: excluded by `GenSafe` (R1).
* Inside a function coercion: runs at application, not at
  instantiation (`notes/step2-paper-check.md`, attempt 5).  **[hand]**

## c26's Examples 8 and 19

* Example 8 (instantiate `id` at `ι` and at `★`): both sides compile
  to binders, `να:=ι. id α ⟨ α♯ → α♭ ⟩` (more precise) against
  `να:=★. id α ⟨ α♯ → α♭ ⟩`; the
  `•⊑•` case pairs the two new names with the entry `ι⊑★` (the type
  arguments' precision).  Runs as in c26.  **[hand]**
* Example 19 (rebinding, `β := α`): the inner binder
  `νβ:=X. (ΛY. λy:Y. y) β ⟨ β♯ → β♭ ⟩` is typed with `X` a `Λ`-bound
  variable (no store entry; the binding `β := X` is any type).  At run
  time `X` is `α`, so `β := α`: β's entry's contents are described
  through α's entry, as store names bound to names are.  **[hand,
  sketch]**
