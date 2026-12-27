# Runtime imprecision: extrinsic or intrinsic?

This experiment defines the value relation on derivations of a second,
small judgment, runtime imprecision, in place of the entries, descriptors
and wrapper lists of `proof/LR/Desc.agda`.  The two directories hold the
same development in two styles.  Nothing under `proof/LR` uses either.

- `Extrinsic/`: raw derivations, `RImp ΔL ΔR`, and a separate typing
  judgment `D ⦂ A ⊑ᴿ B`.
- `Intrinsic/`: derivations indexed by their two types, `RImp ΔL ΔR A B`.

Each has the files `Syntax`, `World`, `Relation` (`𝒱`, `ℰ`), `Monotone`
(`𝒱-mono`, `𝒱-down`) and `Rows` (tests).  `Extrinsic/` also has `Clauses`,
the forms of the value relation's clauses that the proofs use, and the cast
lemma, `castLemma` in `CastInduction`.  All check with `agda --safe`.
`Intrinsic/` keeps an earlier value relation, with a relation `ℰnt` on
entries, the name `𝒟` for `𝒱ᴿ`, and the current development's stages.

## The judgment

A derivation is a closure `clo p δ` (a compile-time derivation p with an
interpretation δ of its variables), a chosen relation `atom`, or one of
these behind right seals `sealᴿ` and right tags `tagᴿ`.  An entry is a
derivation behind one left seal.

Example (program C1 of `notes/step2-f2-options.md`).  The left value
`3⟨α♯⟩⟨α!⟩` is related to `3⟨β₂♯⟩⟨β₂!⟩⟨β₁♯⟩⟨β₁!⟩` by the tag of α.  In
the extrinsic version, with β₁ = 1 and β₂ = 0, it is

    sealᴸ α ℕ (tagᴿ (sealᴿ (tagᴿ (sealᴿ (clo ι⊑ι []) 0 ℕ) 0) 1 ★) 1)

and in the intrinsic version the names and types move to the indices:

    sealᴸ (tagᴿ (sealᴿ (tagᴿ (sealᴿ (clo ι⊑ι [] refl refl)))))

`c1` in `Rows` proves the two values related, and `c1-other` that
`3⟨β₂♯⟩⟨β₂!⟩` is not related to the left value.

## The value relation

`Extrinsic/Relation` has the value relation at two kinds of index: `𝒱` at a
compile-time derivation p with an interpretation δ, and `𝒱ᴿ` at a runtime
derivation, with one clause for each of its forms.  A value at a variable X
is sealed at the name of X's entry, and the contents are related by `𝒱ᴿ`:

    𝒱 d n (X⊑Y {X = X} x) w δ (V ⟨ s ⟩) Vr =
      let e = leaf δ X in
      IsSeal (name e) (conTy e) s × 𝒱ᴿ d n w (content e) V Vr

Example: `3⟨α♯⟩` and `3⟨β♯⟩` are related at X if X's entry is
`sealᴸ α ℕ (sealᴿ (clo ι⊑ι closedI) β ℕ)`.  The clause removes `α♯`, `𝒱ᴿ` at
`sealᴿ` removes `β♯`, and at `clo` the two `3`s are related by `𝒱` at `ι⊑ι`.

`𝒱ᴿ` at `clo p δ` is `𝒱` at p and δ, at the same stage (`core` in `Rows`).
The proofs state the variable clauses as one predicate, `SealedAt` in
`InterpProps`, which is not part of the definition.

## Stages

A stage is spent only where both sides eliminate a value.  The function
clause takes arguments related at a stage k < n and gives results related
at stage k + 1.  It is as follows, leaving out the bookkeeping for the
termination checker, the renamings into the later world w′, and the premises
that Wl and Wr are values and Wr is typed:

    𝒱 d n (⇒⊑⇒ p q) w δ Vl Vr =
      ∀ w′ ⊒ w, k < n, Wl, Wr → 𝒱 d k p w′ δ Wl Wr
      → ℰ d (k + 1) q w′ δ (Vl · Wl) (Vr · Wr)

Example: `(ƛ x. x) · 3` takes one counted step to `3`.  The arguments are
related at stage k, the applications at stage k + 1, and after the step the
results are related at stage k.

- A `∀` instantiated on both sides has the same stages: any k < n, with the
  results at stage k + 1.
- A `∀` instantiated on the left only spends no stage, since the right
  takes no step: the body is related at any n′ ≤ n.
- Seals, tags and closures spend no stage.

No clause of `𝒱` depends on the direction d.  Only the expression relation
does: `≺` counts the left's steps and `≻` the right's.  In the current
relation a stage is spent at the contents of a seal, at a stage chosen by
a `Mode` computed from the wrappers, and `≻` into `★` is an exception.

Three parts of `Extrinsic/Relation` are there for the termination checker.
`𝒱<`, `ℰ<` and `𝒮≤` read the relation at a bounded stage, and `𝒮` holds the
clauses of `𝒱` for functions and `∀`s.  `Clauses` proves that they are `𝒱`
and `ℰ` at plain stages, and most of the proofs use the forms given there.

## Comparison

| | Extrinsic | Intrinsic |
|---|---|---|
| `Syntax` (lines) | 283 | 322 |
| `World` | 207 | 230 |
| `Relation` | 269 | 321 |
| `Monotone` | 494 | 708 |
| Laws of renaming | `≡`, by `rewrite` | `≅`, with a congruence lemma per constructor |
| Typing | a judgment, with a lemma that renaming keeps it | none |
| Interpretation of Φ | two vectors, for any Φ | a type with one constructor per binder of Φ |
| Equations inside the data | none | on `clo`, `atom` and `link` |
| Old tags in a new world | a renaming | a renaming, then a transport on the name |

The `Relation` and `Monotone` rows also differ because the two directories
have different value relations.

Where typing is used.  `Relation` and `Monotone` do not mention the
extrinsic typing judgment.  `World` stores a typing derivation with each
new name.

The cast lemma.  Its hypothesis and its conclusion are read at two
correspondences, Φs and Φt, with the same types and other entries.  In
case 7, for example, a new pair is read as left-only with an unmatched
right variable.

- Extrinsic: the source is `δ ⟪ es ⟫`, as in the current proof, and it has
  the target's right types by computation (`⟪⟫-δr`).  That it interprets
  Φs is a separate fact (`case7-src`).
- Intrinsic: the source and the target have different types, `Env Φs` and
  `Env Φt`.  That they share their types is a pair of equations
  (`Shared`), which every case would carry.

## Recommendation

Extrinsic.  The intrinsic version removes a typing judgment that the
relation and its monotonicity never use, and pays for that with
heterogeneous equality in the renaming laws and with the equations of
`Shared` in the cast lemma.

## The cast lemma, ported

`Extrinsic/CastInduction` proves `castLemma`, with the statement of
`proof/LR/CastLemma` read over the new `𝒱` and `ℰ`: every eager left cast
against every eager right cast, at any source and target precision, in both
directions.  Definitions that do not depend on worlds are imported from
`proof/LR`; the others are ported, one file per file of `proof/LR`.

Example (the right unseals a linked name).  The left value `V⟨α♯⟩` is
related to `W⟨β♯⟩` by the entry `sealᴸ α A (sealᴿ D β ★)`.  The right's
cast `β♭` steps to W, and the case needs `V⟨α♯⟩` related to W by
`sealᴸ α A D`.

- Current proof: the wrapper lists are peeled and rebuilt, in `≻` the
  contents move from one `Mode` to the other, and the case needs the
  premise `RightStar`, that the entry's right type is `★`.
- Here: one lemma, `unsealE` in `Case6Var`, takes the seal off.  Nothing
  changes stage, and there is no premise.

What changed in the proof:

- `peelL`, `peelR`, `modeOf`, `RightStar`, `WFDesc` and the lemmas about
  them have no counterpart.
- The interpretations are vectors, and no proof had to tabulate a
  function: a new source interpretation is the target with its entries
  replaced, `δ ⟪ es ⟫`.  Equality of interpretations is `≡`, where the
  current proof has a pointwise relation `≈ᴵ`.
- `CastHyp` has one more field, `σL`, the left types that the casts read.
  The current one uses `δl δ` there and changes δ under each `gen` and
  `inst`.
- No case uses the typing judgment to relate values.  It is only passed
  along, inside `NewPair`, `NewOnly` and `NewLink`.

Size, in lines of code without comments, headers and imports.  Both columns
count the definitions that depend on worlds or interpretations and that
the cast lemma needs, and not what `Extrinsic/` still imports.

| | `proof/LR` | `Extrinsic/` |
|---|---|---|
| All | 13,042 | 11,431 |
| Definitions and renaming laws (`Desc`, `World`, `WorldProps`, `Relation`; here `Syntax`, `World`, `Relation`) | 370 | 472 |
| `Clauses` | none | 295 |
| `InterpProps` | 297 | 131 |
| `Monotone` | 746 | 418 |
| `Case6Var` | 182 | 76 |
| `LinkGenRel` | 173 | 84 |
| `Case7Gen` | 500 | 453 |

So the port is about 12% smaller.  The saving is in the files about entries
and stages; the cases that build evaluations and worlds are about the same
length.

## Not tested

The fundamental lemma, contextual equivalence and the free theorems are not
ported.  They would show whether `CastHyp` with `σL` is convenient to
establish at a cast in a program.
