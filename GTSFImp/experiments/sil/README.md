# Step-Indexed Logic experiment

The DGG logical relation of `proof/LR/Relation.agda` written in
Step-Indexed Logic (SIL), with a slice of its proofs, and a `∀` clause
over SIL predicates.  Findings and numbers:
[notes/sil-experiment.md](../../notes/sil-experiment.md).

| File | Contents |
|---|---|
| `SIL1Relation.agda` | the relation in SIL version 1 |
| `SIL1Proofs.agda` | downward closure, generic expression lemmas, `funRel-mono` |
| `SIL2Slice.agda` | the expression closure in SIL version 2, one proof in its logic |
| `SIL2Param.agda` | a System F `∀` clause over SIL predicates (question 4) |
| `metrics.py` | the line and name counts of the note |

`make check` type-checks all four with `--safe` and runs the
postulate check.

## Vendored SIL

`sil1/` and `sil2/` are copies of the two versions of
<https://github.com/jsiek/step-indexed-logic>, commit
`6bb2ca2ea8304839e9d9c9aab38ccd688ce80c46` (2024-12-16), directory
`src/`: only the modules each version imports.  The repository has no
license file; it is Jeremy Siek's own library.

Changes, so that the copies check with Agda 2.8.0, standard library
2.4 and `--safe`:

- `sil1/StepIndexedLogic.agda`: option `--rewriting` (unused) replaced
  by `--safe`; `≤-step` no longer imported (removed from the standard
  library); the pattern `_≤′_.≤′-refl` written as `≤′-refl` and
  `≤′-reflexive refl`; `⩦-refl`, `⩦-sym`, `⩦-trans` at `_⇔_` replaced by
  `⇔-refl`, `⇔-sym`, `⇔-trans` (instance search no longer finds the
  generic ones there).
- `sil2/StepIndexedLogic2.lagda`: option `--rewriting` and its 12
  `REWRITE` rules (`let-⊥ᵒ` … `let-∃ᵒ`) removed; `--safe` rejects them.
  The equations remain as lemmas.
- `sil2/EquivalenceRelation.lagda`: copied unchanged (imported by
  `Env.lagda`).
