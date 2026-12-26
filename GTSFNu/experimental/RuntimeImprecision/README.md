# Runtime imprecision: extrinsic or intrinsic?

This experiment defines the value relation on derivations of a second,
small judgment, runtime imprecision, in place of the entries, descriptors
and wrapper lists of `proof/LR/Desc.agda`.  The two directories hold the
same development in two styles.  Nothing under `proof/LR` uses either.

- `Extrinsic/`: raw derivations, `RImp ΔL ΔR`, and a separate typing
  judgment `D ⦂ A ⊑ᴿ B`.
- `Intrinsic/`: derivations indexed by their two types, `RImp ΔL ΔR A B`.

Each has the files `Syntax`, `World`, `Relation` (`𝒱`, `ℰ`), `Monotone`
(`𝒱-mono`, `𝒱-down`) and `Rows` (tests).  All check with `agda --safe`.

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

## Stages

Only the closure spends a stage; a seal or a tag spends none.  The
current relation chooses a stage for the contents by a `Mode` computed
from the wrappers.  Here there is no mode, and Agda accepts the
termination of `𝒱` as it stands.

The relation differs from the current one in one place: in `≻`, a core
into `★` behind a right wrapper is read one stage higher, so it says more.
`Rows` checks the rules this affects: `core-in` puts values into a core
without losing a stage, `core-out★` takes them out of a core into `★`
without losing one, `core-out` loses one stage at other types, and
`seal-in` and `seal-out` add and remove a right seal at one stage.

## Comparison

| | Extrinsic | Intrinsic |
|---|---|---|
| `Syntax` (lines) | 257 | 322 |
| `World` | 199 | 230 |
| `Relation` | 311 | 321 |
| `Monotone` | 704 | 708 |
| Laws of renaming | `≡`, by `rewrite` | `≅`, with a congruence lemma per constructor |
| Typing | a judgment, with a lemma that renaming keeps it | none |
| Interpretation of Φ | two vectors, for any Φ | a type with one constructor per binder of Φ |
| Equations inside the data | none | on `clo`, `atom` and `link` |
| Old tags in a new world | a renaming | a renaming, then a transport on the name |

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

## Not tested

The cast lemma, the fundamental lemma and the free theorems are not
ported.  The current proofs build interpretations from functions; here
they are vectors, so these proofs would have to tabulate the functions.
How much that costs is not measured.
