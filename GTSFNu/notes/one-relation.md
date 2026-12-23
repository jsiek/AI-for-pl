# One logical relation for the DGG and parametricity

Work in progress.  Question: can GTSFNu's guarantee and its
parametricity theorem be proved with one logical relation?

Design under test: add a semantic core to the entries of `proof/LR/`.

```text
desc p env envR     payloads related at a precision derivation (today)
atom A A′ R         payloads related by any relation R (new)
```

`(3 ⟨ α♯ ⟩, true ⟨ β♯ ⟩)` is then related by the entry
`seals α [] [rseal β] (atom ℕ 𝔹 {(3, true)})`, which no `desc` core can
say: `ℕ ⊑ 𝔹` has no derivation.
