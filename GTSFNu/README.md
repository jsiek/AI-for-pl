# GTSFNu

An experiment in moving GTSFImp's proof of the dynamic gradual
guarantee toward the calculus of cambridge26
(`papers/cambridge26.lagda.md`), one design difference per step.  The
plan, with every departure from cambridge26 and its reason, is
`notes/plan.md`.

**Status: Step 3.**  The development started as a copy of the part of
`GTSFImp/` that the guarantee uses (`alt/` and `experimental/` left
out).  Step 2 replaced GTSFImp's instantiation by cambridge26's binder:
a type application compiles to `να:=A. L α ⟨ c ⟩`, the only construct
that allocates a type name, and instantiating a value at a name
allocates nothing.  The guarantee's logical relation quantifies over
new names instead of codes, and its correspondences can link a left
variable to a right name that a right `ν̅` already allocated.  Step 3
added relational parametricity, with its own logical relation, its
fundamental theorem and eight free theorems.  `make check` passes.
`dynamic-gradual-guarantee` is proved with no premise; the
parametricity theorems take the resizing hypothesis `Resizing` as an
argument (not a postulate).  `notes/overview.md` describes the
current development.  A follow-up experiment proves parametricity and
the free theorems for compiled programs from the guarantee's own
relation, without `Resizing` (`proof/LR/FreeTheorems.agda`,
`FreeIter.agda`, `FreeK.agda`, `FreeComp.agda`), with `free-comp` stated
as contextual equivalence (`proof/Contextual/`).  Terms related by the
guarantee's relation approximate each other in every compiled context,
and terms related both ways are contextually equivalent there
(`proof/Contextual/Approximation.agda`).  Details, and what this does
and does not replace, are in `notes/one-relation.md`.
The top level holds the language definitions and the statements of the
main theorems; everything under `proof/` is checked by Agda with
`--safe` and need not be read to trust the results.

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

**Cast calculus** (`CastTerms.agda`, `Coercion.agda`): the target
language adds casts `M ⟨ c ⟩` carrying coercions `c : μ ⊢ A ⇝ B`
(evidence embedded by `⌈_⌉`, plus the seal `α ♯ R`, the unseal
`α ♭ R`, and `νX. c` and `ν̅X. c` that bind a name for the body of a
cast), the binder `να:=A. L α ⟨ c ⟩`, the instantiation `V α` of a
value at a name, and `blame`.

**Compilation** (`Elaborate.agda`): `compileᴱ` translates a typed
source program into the cast calculus, inserting a cast in normal form
wherever consistency was used; a type application `M [A]` becomes the
binder `tyApp`, `να:=A. M α ⟨ B⟪α↑A⟫ ⟩`.
`CompileTyping.agda` proves that it preserves typing.

**Reduction** (`Reduction.agda`, `TyStore.agda`): call-by-value
reduction `M —→[ χ ] N` over a type store.  The binder
`να:=A. L α ⟨ c ⟩` allocates a fresh type name bound to `A` in the
store (the store change `χ`, rule `ν-step`); no other rule allocates.
The polymorphic body sees an abstract name, and the cast `c` seals and
unseals its values at the boundary.  Instantiating a value at a name
substitutes nothing and never blames.  `Reduction.agda` also
defines what a run can observe: convergence, divergence (`Divergesᶜ`),
"diverges or blames", and `ConstOrInj`.  `Eval.agda` is a fuel-bounded
evaluator.  `GTSFImp/Rationale.md` explains the design decisions.

## Public theorems

| File | Theorem |
|---|---|
| `GradualGuarantee.agda` | `dynamic-gradual-guarantee` (below) |
| `Parametricity.agda` | `fundamental`: a well-typed term is related to itself by the parametricity relation; `parametricity`: the closed case, at every stage; `parametricity-compileᴱ`: the same for every compiled source program; `free-id`, `free-id-compileᴱ` (below) |
| `FreeTheorems.agda` | `free-choice`, `free-const`, `free-empty`, `free-iter-id`, `free-k`, `free-comp`, `free-comp-base` (below) |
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

**Free theorems.**  Each is a corollary of `fundamental` for a closed,
well-typed `F` at a polymorphic type.  For `∀X. X ⇒ X` (`free-id`): if
`F [A] V` returns a value `W`, then `W` is `V`, for every type `A` and
every value `V`.  The others: `∀X. X ⇒ X ⇒ X` returns one of its
arguments; `∀X. X ⇒ ι` returns one constant at every instantiation;
`∀X. X` returns no value; `∀X. (X ⇒ X) ⇒ X ⇒ X` at the identity returns
its second argument.  Two are not exact, because a binder's generated
coercion wraps arguments of function type in reflexive proxies such
as `p = id_ℕ ↦ id_ℕ`:

- `free-k` (`∀X. ∀Y. X ⇒ Y ⇒ X`): the result is the first argument
  under reflexive proxies (`IdWrap`); the K combinator
  `ΛX. ΛY. λx. λy. x` at `[ℕ⇒ℕ] [𝔹] g true` returns `g ⟨p⟩ ⟨p⟩`.
- `free-comp` (`∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`): if `F [A] [B] f a` returns
  `W`, then `f a` returns some `W′`, and `W` and `W′` are related at
  `B` at every stage; `free-comp-base`: if `B` is a base type, they are
  one constant.

All free theorems assume the program returns a value: they say
nothing about blame or divergence.  `notes/overview.md`, Sections 11
and 12, has the relation, the statements and checked examples;
`notes/alt-id-at-every-type.md` records a design alternative that
would make `free-k` and `free-comp` exact.

## Layout

### Directories

| Directory | Contents |
|---|---|
| `.` (top level) | Language definitions, public theorem statements, examples |
| `proof/` | Proofs of the public theorems; checked by Agda, not needed for auditing |
| `notes/` | `plan.md`, the steps of the experiment; `overview.md`, a guided tour of the definitions, relations and theorems, with links into the Agda; one note per step.  GTSFImp's other design notes stay in `GTSFImp/notes/` |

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
| `Coercion.agda` | Coercions `μ ⊢ A ⇝ B`: embedded evidence, seals, unseals |
| `CastTerms.agda` | Cast-calculus syntax, values and typing |
| `Reduction.agda` | Store-changing reduction and run observations |
| `EagerCast.agda` | Normal form of casts used by `compileᴱ` |
| `TypeRenaming.agda` | Type-renaming operations that `EagerCast` computes with |
| `Elaborate.agda` | `compileᴱ`, the compiler the guarantee is stated for, and `tyApp` |
| `Eval.agda` | Fuel-bounded evaluator; reads a run back as its rules and terms |
| `Resizing.agda` | The resizing hypothesis `Resizing` (a record, taken as an argument) and the `Prop`-valued connectives |
| `ParamWorld.agda` | Worlds for parametricity: name pairs with stage-indexed relations, world extension |
| `ParamRelation.agda` | The parametricity relation: values `𝒱` and expressions `ℰ` |

Theorem statements: `GradualGuarantee.agda`, `Parametricity.agda`,
`FreeTheorems.agda`, `CompileTyping.agda`, `TypeSafety.agda`,
`Determinism.agda`, `ImprecisionProperties.agda`,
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

Other files: `All.agda` imports every top-level module; `Makefile`
runs the checks.  The design decisions are in `GTSFImp/Rationale.md`.

## Checking

```
make check    # agda --safe All.agda, plus a scan for postulates,
              # holes and unsafe pragmas
```

`All.agda` imports every top-level module.  `make check` passes
(`--safe`, no postulates, no holes); a clean build took 206 s on
2026-12-21.  The runs in `notes/ParamNuRuns.agda`,
`notes/IdWrapRuns.agda`, `notes/FreeTheoremRuns.agda` and
`notes/OneRelationRuns.agda` are checked
separately (`agda --safe`).
