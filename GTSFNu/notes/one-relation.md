# One logical relation for the DGG and parametricity

**Answer: yes, for compiled programs.**  The relation that proves the
dynamic gradual guarantee (`proof/LR/`), with one constructor added,
also gives relational parametricity, with no `Resizing` hypothesis.
`make check` passes.  "What this does not give" lists what
`proof/Param/` proves and this does not.

## The question on one example

`F = ΛX. λx:X. x` and `G = λx:★. x`, with `F ⊑ G`.

- The guarantee relates `F` to `G`: `F [ℕ] 3` returns `3`, and `G 3`
  returns `3` injected into `★`.
- Parametricity relates `F` to itself at unrelated types: `F [ℕ] 3`
  returns `3`, and `F [𝔹] true` returns `true`.

Both proofs instantiate `∀X. X ⇒ X` at a new pair of names α, β and say
which sealed values are related there.  The guarantee needs the pair
`(3 ⟨ α♯ ⟩, 3 ⟨ β♯ ⟩)`.  Parametricity needs `(3 ⟨ α♯ ⟩, true ⟨ β♯ ⟩)`.

## The change: an entry may hold any relation

A new name's entry lists its seals and ends in a core.

```text
desc p env envR       payloads related at a precision derivation (before)
atom A A′ R ρl ρr     payloads related by any relation R (new)
```

`seals α [] [rseal β] (atom ℕ 𝔹 {(3, true)} …)` relates
`3 ⟨ α♯ ⟩` to `true ⟨ β♯ ⟩`.  No `desc` core can, because `ℕ ⊑ 𝔹` has no
derivation.

`R` (`AtomRel`, `proof/LR/Desc.agda`) is `Set`-valued, may depend on the
stage and the stores, is kept when the stores grow, and is closed
downward in the stage.  It does not read the world.

The `∀` clauses already quantified over entries, so they now quantify
over all such `R`, both for a new pair of names and for a new left name
alone.  The fundamental theorem's type application still supplies a
`desc` core.

## Why the proof of the guarantee survives

The cast lemma peels seals and passes the core on, so no row of it
needed a new argument.  The lemmas about cores got a new case: renaming,
monotonicity, downward closure, cores into `★`, and the change between
the two ways a core is read (`later→guarded`).  The statement in `GradualGuarantee.agda`
is unchanged.

## Why PR #250's obstacle does not arise

There, a relation chosen for a name was stored in the world and itself
took a world, so it had to be read one stage down.  For a left-only name
in the direction `≻` that lost a stage the proof could not pay for.
Here `atom` takes no world, and `desc` is syntax, interpreted at whatever
stage it is met.

## Universes

An entry holds a relation, so `Desc`, `Entry`, `World` and `𝒱` move from
`Set` to `Set₁`.  `R` stays in `Set`, so there is no circle and nothing
to resize.  The price: `R` cannot be defined from `𝒱` itself.

## Parametricity

`reflℰ` (`proof/LR/Refl.agda`): a closed compiled program is related to
itself in the empty world, at every stage and in both directions.  Its
proof is that a compiled program is more precise than itself, followed by
the guarantee's fundamental theorem.

`proof/LR/FreeTheorems.agda` instantiates `reflℰ` at `atom` entries.  `T`
and `T′` are any two closed types.

| Type | Theorem |
|---|---|
| `∀X. X ⇒ X` | `ident`: if `F [T] a` returns `W`, then `W` is `a`, and `F [T′] a′` returns `a′` |
| `∀X. X ⇒ X` | `ident-blames`: if `F [T′] a′` blames, then so does `F [T] a` |
| `∀X. X ⇒ ι` | `const`: if `F [T] a` returns a constant, then `F [T′] a′` returns the same one |
| `∀X. X ⇒ X ⇒ X` | `choice`: if `F [T] a b` returns, then `F [T′] a′ b′` returns, and both choose the same argument |
| `∀X. X` | `empty-∀`: no instance returns a value |

In the first four, `a′` (and `b′`) must be well typed at `T′`.  `a` and
`b` need not be typed.

## A theorem that needs both properties

`ident-⊑`: let `M ⊑ M′` with `M : ∀X. X ⇒ X` and `M′ : ★ ⇒ ★`.  If
`M [T] a` returns a value, then `M′ v` returns `v`, for every closed
value `v : ★`.

For the `F` and `G` above: `F [ℕ] 3` returns `3`, so `G` applied to
`true` injected into `★` returns `true` injected into `★`
(`notes/OneRelationRuns.agda`, checked).

The proof instantiates the left alone, at the entry
`seals α [] [] (atom ℕ ★ {(3, true injected)} …)`.  The guarantee's old
entries could not hold that relation, and the parametricity relation
relates terms of one type, so neither old relation yields this directly.

## Blame

In the direction `≻`, if the right blames then the left does.  The old
parametricity relation has the other half: if the left blames then the
right does.  For the identity type the difference disappears:
`ident-blames` at `(T, a)`, `(T′, a′)` and again with the two swapped
gives "one blames if and only if the other does", when both arguments are
typed.  A general statement of this for every type is not proved.

## What this does not give

- **Terms that are not compiled programs.**  `reflℰ` covers compiled
  source programs.  `Parametricity.fundamental` covers every well-typed
  cast term, including ones with conversions, because cast-calculus
  precision has no rule for a conversion outside a type application.
- **Relations that read the world.**  `proof/Param/` lets a chosen
  relation depend on the world, and so on the relations chosen for other
  names.  An `atom` cannot.
- **`free-comp`** (`∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`).  Its proof chooses, for
  `Y`, a relation defined from `𝒱`.  `𝒱` is in `Set₁` and `R` must be in
  `Set`, so that proof does not carry over.
- **`free-iter-id` and `free-k`** were not attempted.  `free-k` also
  needs `atPair` in a nonempty world, for its second binder; here
  `atPair` starts from the empty one.

## Decision

Whether to retire `proof/Param/`.  Keeping it keeps what the list above says is missing;
retiring it leaves one relation, no `Resizing`, and removes about 7,000
lines.
