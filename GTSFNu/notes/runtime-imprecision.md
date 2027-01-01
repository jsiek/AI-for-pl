# Runtime imprecision: why the relation is defined this way

The value relation of `proof/LR` describes the values of a runtime type
name by a derivation of a small judgment, **runtime imprecision**.  The
definitions are in [overview.md](overview.md), Section 10, "Runtime
imprecision" and "The value relation".  This note records the design: what
it replaced, and why the derivations are extrinsically typed.

## The judgment on one example

Program C1 of [step2-f2-options.md](step2-f2-options.md).  The left value
`3⟨α♯⟩⟨α!⟩` is related to `3⟨β₂♯⟩⟨β₂!⟩⟨β₁♯⟩⟨β₁!⟩`.  The tag of α says so:

    sealᴸ α ℕ (tagᴿ (sealᴿ (tagᴿ (sealᴿ (clo ι⊑ι ∅) β₂ ℕ) β₂) β₁ ★) β₁)

Read from the outside in, the left value is sealed at α, and the right one
is tagged at β₁, sealed at β₁, tagged at β₂ and sealed at β₂.  The contents,
`3` and `3`, are related at `ι⊑ι`.  `c1` in
[RuntimeImprecisionRuns.agda](RuntimeImprecisionRuns.agda) proves it, and
`c1-other` that `3⟨β₂♯⟩⟨β₂!⟩` is not related to the left value.

## What it replaced

The relation before commit `fa4717d7` (included) described the same values
by an entry with two lists of wrappers around a descriptor,

    seals α [] [rtag β₁, rseal β₁, rtag β₂, rseal β₂] (desc ι⊑ι …)

and read it with auxiliary functions: `peelL` and `peelR` took the wrappers
off the values, and a `Mode` computed from the wrappers said at which stage
the contents were related.  Relations into `★` in the direction `≻` had
definitions of their own (`G`, `Gᵇ`, `allOnlyG`).

| | Before | Now |
|---|---|---|
| Values of a name | `entry`, `peelL`, `peelR`, `contents`, `modeOf` | one clause of `𝒱ᴿ` per form of derivation |
| A tag | a partner (or none) and an entry | an entry |
| Left seals in an entry | a list | exactly one |
| Stages | one spent at a seal's contents, except in `≻` under some wrappers | spent only where both sides eliminate a value |
| `≻` into `★` | separate definitions | the clauses of `𝒱` |
| Direction | in most clauses | only in the expression relation |
| Interpretations | functions, compared pointwise | vectors, compared by `≡` |

Two consequences for the proofs:

- *The right unseals a linked name.*  The left value `V⟨α♯⟩` is related to
  `W⟨β♯⟩` by `sealᴸ α A (sealᴿ D β ★)`, and the right's cast `β♭` steps to
  `W`.  The case needs `V⟨α♯⟩` related to `W` by `sealᴸ α A D`, which is the
  clause of `sealᴿ`.  Before, the wrapper lists were taken apart and rebuilt,
  and the contents moved from one `Mode` to another.
- *The reveal after a type application.*  A seal costs no stage, so
  revealing `3⟨α♯⟩` and `3⟨β♯⟩` gives `3` and `3` related at the same stage.
  The lemma is about values (`revS`), counts no stages and has one mode of
  conversion, where the earlier one had four.

Lines of code, without comments and blank lines:

| | Before | Now |
|---|---:|---:|
| `proof/LR` | 31,327 | 25,512 |
| of which the reveal (`ConvLemma`, `RevealSubst`; now also `Reveal`) | 3,850 | 975 |
| of which `Monotone` | 970 | 637 |
| `proof/Contextual` | 2,113 | 2,107 |
| GTSFNu | 48,516 | 42,696 |

## Extrinsic or intrinsic typing

Derivations can be raw, `RImp ΔL ΔR`, with a separate judgment
`D ⦂ A ⊑ᴿ B` (extrinsic), or indexed by their two types, `RImp ΔL ΔR A B`
(intrinsic).  Both were developed up to monotonicity.  In the intrinsic
version the tag of C1 is

    sealᴸ (tagᴿ (sealᴿ (tagᴿ (sealᴿ (clo ι⊑ι [] refl refl)))))

since the names and types are in the indices.

| | Extrinsic | Intrinsic |
|---|---|---|
| Laws of renaming | `≡`, by `rewrite` | `≅`, with a congruence lemma per constructor |
| Typing | a judgment, with a lemma that renaming keeps it | none |
| Interpretation of `Φ` | two vectors, for any `Φ` | a type with one constructor per binder of `Φ` |
| Equations inside the data | none | on `clo`, `atom` and the link entry |
| Old tags in a new world | a renaming | a renaming, then a transport on the name |
| Derivations, worlds, monotonicity (lines) | 984 | 1,260 |

**Extrinsic was chosen**, for two reasons.

- The value relation and its monotonicity never use the typing judgment.
  The intrinsic version would save the judgment and pay with heterogeneous
  equality.
- The cast lemma reads one interpretation at two correspondences, `Φs` and
  `Φt`.  In case 7, for example, a new pair is read as left-only with an
  unmatched right variable.  Extrinsically both have the type `Interp`.
  Intrinsically they have different types, `Env Φs` and `Env Φt`, and every
  case would carry equations saying that they agree on their types.

The typing judgment is used in the clauses' new names (`NewPair`, `NewOnly`,
`NewLink`) and in the fundamental lemma's hypotheses (`FundI`).

The intrinsic version is at commit `fa4717d7`, in
`GTSFNu/experimental/RuntimeImprecision/Intrinsic/`.
