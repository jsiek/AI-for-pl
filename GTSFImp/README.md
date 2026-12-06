# GTSFImp

A gradually typed System F with an imprecision-based consistency
relation and runtime type allocation, mechanized in Agda.  The top
level of this directory holds the language definitions and the
statements of the main theorems; everything under `proof/` is checked
by Agda with `--safe` and need not be read to trust the results.

## The language

**Types** (`Types.agda`): type variables `X`, base types `ℕ` and `𝔹`,
the dynamic type `★`, functions `A ⇒ B`, and universals `∀X. A`.

**Imprecision** (`Imprecision.agda`): `A ⊑ B` means `A` is at least as
precise as `B`.  Besides the structural rules and `A ⊑ ★`, a universal
may be less precise than its instance at `★` (`∀⊑`), so
`∀X. X ⇒ X ⊑ ★ ⇒ ★`.

**Consistency** (`Consistency.agda`): `A ∼ B` holds with explicit
evidence (`id`, `↦`, `∀ᶜ`, injection `!`, projection `？`, `inst`,
`gen`, ...).  `Consistency2.agda` gives a deterministic, algorithmic
consistency (`∼ᵘ`) that the type checker uses.

**Source language** (`GradualTerms.agda`): the gradual surface
language with variables, annotated `λx:A. M`, application, type
abstraction `ΛX. V` (the body is a value), type application `M [A]`,
constants, and the primitives `+` on `ℕ` and `∧` on `𝔹`.  Typing uses
consistency where types meet.  `GradualTypeCheck.agda` is a type
checker for it.  Source precision `M ⊑ M′`
(`GradualTermImprecision.agda`) relates two programs that differ only
in the precision of their type annotations.

**Cast calculus** (`CastTerms.agda`, `Conversion.agda`): the target
language adds casts `M ⟨ c ⟩` carrying consistency evidence, the
conversions `M ↑ c` / `M ↓ c` that unseal and seal values at runtime
type variables, and `blame`.

**Compilation** (`Compile.agda`, `Elaborate.agda`): `compileᴱ`
translates a typed source program into the cast calculus, inserting a
cast in normal form wherever consistency was used.
`CompileTyping.agda` proves that it preserves typing.

**Reduction** (`Reduction.agda`, `TyStore.agda`): call-by-value
reduction `M —→[ χ ] N` over a type store.  A type application
allocates a fresh type variable bound to its argument in the store
(the store change `χ`), so a polymorphic body sees an abstract type
and its values are sealed and unsealed at the boundary.  Instantiation
does no other computation and never blames.  `Reduction.agda` also
defines what a run can observe: convergence, divergence (`Divergesᶜ`),
"diverges or blames", and `ConstOrInj`.  `Eval.agda` is a fuel-bounded
evaluator.  `Rationale.md` explains the design decisions.

## Public theorems

| File | Theorem |
|---|---|
| `GradualGuarantee.agda` | `dynamic-gradual-guarantee` (below) |
| `Parametricity.agda` | `parametricity`: a closed well-typed cast-calculus term is related to itself by the parametricity relation (`ParamRelation.agda`); `parametricity-compileᴱ`: so is every closed well-typed source program compiled by `compileᴱ`; `free-id` and `free-id-atom`: the free theorem for `∀X. X ⇒ X` (below); `free-id-compileᴱ`: the same for a compiled source program.  Each takes `Resizing` (`Resizing.agda`) as a hypothesis |
| `FreeTheorems.agda` | Classic free theorems (below) for `∀X. X ⇒ X ⇒ X` (`free-choice`, relationally `free-choice-rel`), `∀X. ∀Y. X ⇒ Y ⇒ X` (`free-k`), `∀X. X ⇒ ι` (`free-const`), `∀X. X` (`free-empty`) and `∀X. (X ⇒ X) ⇒ X ⇒ X` (`free-iter-id`); each takes `Resizing` |
| `ParametricGraduality.agda` | Graduality and parametricity composed (below): `parametric-graduality-forward`: if `M ⊑ M′`, a program `N` is related to `M′` by the parametricity relation, and `M` returns, then `M′` returns and `N` returns a related value; `parametric-graduality-backward`: if `N` returns, then `M′` returns a related value and `M` returns or blames; `cross-k`: the instance for `∀X. ∀Y. X ⇒ Y ⇒ X` at different type arguments and precisions.  Each takes `Resizing` |
| `CompileTyping.agda` | `compileᴱ-⊢`: `compileᴱ` preserves typing, `Δ ∣ Γ ⊢ M ⦂ A` gives `⟨ Δ , Σ , Γ ⟩ ⊢ compileᴱ M⊢ ⦂ A` for every type store `Σ`; `compileᴱ-⊢-closed`: the closed case in the empty store |
| `TypeSafety.agda` | `progress`: a closed well-typed term is a value, takes a step, or is `blame`; `preservation` and `multi-preservation`: steps preserve typing in the changed store |
| `Determinism.agda` | `det`: a term's step and its store change are unique; `det-↠-value`: two runs to values agree; `↠-value-blame`: no term both returns a value and blames |
| `ImprecisionProperties.agda` | `imprecise-star`: every closed type is `⊑ ★`; `⊑-unique`: imprecision derivations are unique |
| `ImprecisionComposition.agda` | `⊑-trans`: imprecision is transitive |
| `ImprecisionConsistency.agda` | `consistency-iff-common-lower`: two types are consistent exactly when they have a common lower bound in imprecision (for cross-free evidence) |
| `ConsistencyProperties.agda` | `consistent-star`: every closed type is `∼ ★`; `consistency↔consistency2`: algorithmic and declarative consistency agree |

**The dynamic gradual guarantee.**  Let `M ⊑ M′` be closed source
programs at types `A ⊑ B`, compiled by `compileᴱ`.

1. If `M` returns a value `V`, then `M′` returns a value `V′`; if `A`
   is a base type, `V` is a constant `κ` and `V′` is `κ` or `κ`
   injected into `★`.
2. If `M` diverges, then `M′` diverges.
3. If `M′` returns a value `V′`, then `M` blames or returns a value
   `V`; if `B` is a base type, `V` and `V′` are the same constant.
4. If `M′` diverges, then `M` diverges or blames.

For example, `(λx:ℕ. x) 3 ⊑ (λx:★. x) 3`: the left returns `3` and
the right returns `3` injected into `★`.

**Parametricity** (`notes/parametricity.md`).  Let `f` be a closed
value of type `∀X. X ⇒ X` in the cast calculus.  If `f [A] V` returns
`W`, then `W` is `V` wrapped in zero or more inert identity wrappers at
`A` (reflexive casts and conversions without seals), and `W` is `V`
itself when `A` is a base type or `★`.  For example, with
`f = (ΛX. λx. x) ⟨ ∀ᶜ (id X ↦ id X) ⟩` (what `compileᴱ` produces for
`(λh:∀X. X ⇒ X. h) (ΛX. λx:X. x)`): `f [ℕ] 3` returns `3`, and
`f [ℕ ⇒ ℕ] g` returns `g ⟨ c ⟩ ⟨ c ⟩` with `c = id ℕ ↦ id ℕ`.  `f` need not be a
value, so the theorem applies to compiled source programs directly
(`free-id-compileᴱ`).

**Free theorems** (`FreeTheorems.agda`), in the style of Wadler's
"Theorems for free!".  Each is derived from `parametricity` with the
relation chosen as on paper.  "Returns" means: if the run reaches a
value; blame and divergence are allowed outcomes.  Each result is
exact at base types and `★`, and up to identity wrappers elsewhere.

| Type of `f` | Relation | Theorem | Example (`ParametricityExamples.agda`) |
|---|---|---|---|
| `∀X. X ⇒ X ⇒ X` | `{(a, a), (b, b)}` | `f [A] a b` returns `a` or `b` | `sel [ℕ] 1 2` returns `1` |
| `∀X. X ⇒ X ⇒ X` | any `P` with `P a a′`, `P b b′` | if `f [A] a b` returns `W`, then `f [A′] a′ b′` returns some `W′` with `P W W′` | `sel [ℕ] 1 2` returns `1`, so `sel [𝔹] true false` returns `true` (`P = {(1, true), (2, false)}`) |
| `∀X. ∀Y. X ⇒ Y ⇒ X` | `{(a, a)}` at `X`, everything at `Y` | `f [A] [B] a b` returns `a` | `k2 [ℕ ⇒ ℕ] [𝔹] g true` returns `g` in two identity conversions |
| `∀X. X ⇒ ι` | `{(a, a′)}` between `A` and `A′` | `f [A] a` and `f [A′] a′` return the same constant | `konst [ℕ] 3` returns `true`, so `konst [ℕ ⇒ ℕ] g` returns `true` |
| `∀X. X` | the empty relation | `f [A]` never returns a value | `(ΛX. 0 ⟨ ℕ ! ⟩) ⟨ bot-intro ⟩ [ℕ]` blames |
| `∀X. (X ⇒ X) ⇒ X ⇒ X` | `{(z, z)}`, the identity preserves it | `f [A] (λx. x) z` returns `z` | `twice [ℕ] (λx. x) 3` returns `3` |

**Graduality and parametricity composed** (`ParametricGraduality.agda`,
`notes/merged-relation.md`).  Closed source programs `M ⊑ M′`, and a
program `N` related to the compiled `M′` by the parametricity relation
(at any type, under any interpretation of its type variables).  If `M`
returns, then `M′` returns and `N` returns a value related to `M′`'s.
If `N` returns (with `N` on the left of the parametricity relation),
then `M′` returns a related value and `M` returns or blames.  Example
(`cross-k`, programs in `CrossPrograms.agda`): for every `F ⊑ F′` at
`∀X. ∀Y. X ⇒ Y ⇒ X`, if `F [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3` returns, then
`F′ [𝔹 ⇒ 𝔹] [★] (λx:𝔹. x) 3` returns its first argument up to identity
wrappers: the two programs differ in the precision of `F`, in the type
argument for `X`, and in the precision of the type argument for `Y`.
`ParametricGradualityExamples.agda` applies it to an evaluated run of
`K = ΛX. ΛY. λx:X. λy:Y. x`.

## Layout

### Directories

| Directory | Contents |
|---|---|
| `.` (top level) | Language definitions, public theorem statements, examples |
| `proof/` | Proofs of the public theorems; checked by Agda, not needed for auditing |
| `notes/` | Design notes for the dynamic gradual guarantee, for parametricity, and for combining them |
| `experimental/` | Self-contained experiments with alternative presentations; not part of the development (see its `README.md`) |
| `alt/` | An alternative term syntax; not part of the development |

### Top-level files

Language definitions:

| File | Contents |
|---|---|
| `Types.agda` | Type syntax, type variables, renaming and substitution of types |
| `Primitives.agda` | Constants (`ℕ`, `𝔹`), primitive operators and their types |
| `Imprecision.agda` | Type imprecision `A ⊑ B` |
| `Consistency.agda` | Type consistency `A ∼ B` with evidence |
| `Consistency2.agda` | Algorithmic consistency `∼ᵘ` |
| `TermCtx.agda` | Term-variable typing contexts |
| `GradualTerms.agda` | Source syntax and typing |
| `GradualTermImprecision.agda` | Source precision `M ⊑ M′` |
| `GradualTypeCheck.agda` | Type checker for the source language |
| `TyStore.agda` | Type stores: runtime type variables and their bindings |
| `Conversion.agda` | Seal/unseal conversions `↑` and `↓` |
| `CastTerms.agda` | Cast-calculus syntax, values and typing |
| `Reduction.agda` | Store-changing reduction and run observations |
| `Compile.agda` | Compilation of source programs to the cast calculus |
| `EagerCast.agda` | Normal form of casts used by `compileᴱ` |
| `TypeRenaming.agda` | Type-renaming operations that `EagerCast` computes with |
| `Elaborate.agda` | `compileᴱ`, the compiler the guarantee is stated for |
| `Eval.agda` | Fuel-bounded evaluator |
| `Resizing.agda` | The resizing hypothesis and the `Prop` connectives of the parametricity relation |
| `ParamWorld.agda` | Worlds of the parametricity relation: stratified relations and pairs of names |
| `ParamRelation.agda` | The parametricity relation `𝒱`, `ℰ`, identity wrappers (`IdStep`, `IdWrap`) and their closure (`Close`) |
| `CrossPrograms.agda` | The source programs of `cross-k`, with their typing and precision derivations |

Theorem statements: `GradualGuarantee.agda`, `Parametricity.agda`,
`FreeTheorems.agda`, `ParametricGraduality.agda`, `CompileTyping.agda`, `TypeSafety.agda`, `Determinism.agda`, `ImprecisionProperties.agda`,
`ImprecisionComposition.agda`, `ImprecisionConsistency.agda`,
`ConsistencyProperties.agda` (see the table above).

Examples:

| File | Contents |
|---|---|
| `Example.agda` | Closed programs exercising `inst`, `gen`, injection and projection at type variables, and blame, each typed and evaluated |
| `GradualTypeCheckExamples.agda` | Type checker runs, accepted and rejected |
| `ConsistencyExamples.agda` | Consistency derivations for a polymorphic type |
| `SourceConsistencyExamples.agda` | Dynamic code inside polymorphic source programs: typing, compilation, success and blame |
| `GradualGuaranteeExamples.agda` | The guarantee applied to concrete program pairs, including one where the more precise program blames |
| `ParametricityExamples.agda` | The free theorems on evaluated runs: `∀X. X ⇒ X` at `ℕ` (exact) and at `ℕ ⇒ ℕ` (up to identity wrappers), also for a compiled source program; one example per theorem of `FreeTheorems.agda` (table above) |
| `ParametricGradualityExamples.agda` | `cross-k` on an evaluated run of `K [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3`, and the run of `K [𝔹 ⇒ 𝔹] [★] (λx:𝔹. x) 3` |

Other files: `All.agda` imports every top-level module; `Rationale.md`
explains the design decisions; `Makefile` runs the checks.

## Checking

```
make check    # agda --safe All.agda, plus a scan for postulates,
              # holes and unsafe pragmas
```

`All.agda` imports every top-level module.
