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

`proof/LR/FreeTheorems.agda`, `FreeIter.agda` and `FreeK.agda`
instantiate `reflℰ` at `atom` entries.  `T` and `T′` (and `S`, `S′`) are
any closed types.

| Type | Theorem |
|---|---|
| `∀X. X ⇒ X` | `ident`: if `F [T] a` returns `W`, then `W` is `a`, and `F [T′] a′` returns `a′` |
| `∀X. X ⇒ X` | `ident-blames`: if `F [T′] a′` blames, then so does `F [T] a` |
| `∀X. X ⇒ ι` | `const`: if `F [T] a` returns a constant, then `F [T′] a′` returns the same one |
| `∀X. X ⇒ X ⇒ X` | `choice`: if `F [T] a b` returns, then `F [T′] a′ b′` returns, and both choose the same argument |
| `∀X. X` | `empty-∀`: no instance returns a value |
| `∀X. (X ⇒ X) ⇒ X ⇒ X` | `iter-rel`: at any `R` that `s`, `s′` preserve and `z`, `z′` satisfy, if `F [T] s z` returns `W`, then `F [T′] s′ z′` returns some `W′`, and `R` relates them |
| `∀X. ∀Y. X ⇒ Y ⇒ X` | `k`: if `F [T] [S] a b` returns, it returns `a` under reflexive proxies, and `F [T′] [S′] a′ b′` returns `a′` under them |

Every theorem that mentions right-hand arguments (`a′`, `b′`, `s′`, `z′`)
needs them well typed.  The left-hand ones need not be typed.

`iter-rel` has two instances.

- `iter-id`: at the identity the result is exactly `z`.  This is
  `free-iter-id`, and it also says what the other instance returns.
- `iter-double`: at `R = {(n, n + n)}`, if iterating `+1` from `0`
  returns `n`, then iterating `+2` from `0` returns `n + n`.  For
  `ΛX. λs. λz. s (s (s z))` these are `3` and `6`
  (`notes/OneRelationRuns.agda`).

`k` says "under reflexive proxies" for the reason `free-k` does:
`(ΛX. ΛY. λx. λy. x) [ℕ ⇒ ℕ] [𝔹]` returns its first argument under two
copies of `id ↦ id`.  It has two binders, so two chosen relations, in one
world.

## `free-comp`, up to contextual equivalence

`∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`.  Take `F = ΛX. ΛY. λf. λa. f a`,
`f = λh. λx. h x` and `a = λy. y`, at `X = Y = ℕ ⇒ ℕ`
(`notes/FreeCompRuns.agda`, checked).

```text
f a                       returns  λx. a x                          no new names
F [ℕ ⇒ ℕ] [ℕ ⇒ ℕ] f a     returns  λx. (a ⟨id ↦ id⟩ ⟨id ↦ id⟩) x    two new names
```

The results are not equal, but no program can tell them apart.

**Theorem** (`free-comp`, `proof/Contextual/FreeComp.agda`).  Let `F` be
a compiled program of this type, and `f : A ⇒ B` and `a : A` closed typed
values.  If `F [A] [B] f a` returns a value, then
`F [A] [B] f a ≈ᶜᵗˣ f a`.

`Q ≈ᶜᵗˣ Q′` (`proof/Contextual/Equivalence.agda`) says: in every context
`C` for which `C[Q]` and `C[Q′]` both have the base type `ι`, `C[Q]`
returns a constant `κ` if and only if `C[Q′]` does, and `C[Q]` blames if
and only if `C[Q′]` does.  So one diverges if and only if the other does.
Contexts range over all cast terms, not only compiled ones.

The proof has two parts.

1. **Parametricity** (`comp`, `proof/LR/FreeComp.agda`).  The other
   instance is `F [ℕ] [ℕ] (λx. 0) 0`.  `X` is related by "`a` under
   proxies, against `0`", and `Y` by "a value that `f` returns from such
   an argument, against `0`".  Both speak only of runs, so they are in
   `Set` and an `atom` can hold them.  The conclusion: what
   `F [A] [B] f a` returns is what `f a₂` returns, up to renaming, where
   `a₂` is `a` under proxies.
2. **A simulation** (`sim`, `proof/Contextual/Simulation.agda`).  Two
   terms that differ only in reflexive proxies, in the numbering of names
   and in the programs in a context's holes run in step.  It relates
   `f a₂` to `f a`, and then `C[F [A] [B] f a]` to `C[f a]`.

This statement and `free-comp` in `FreeTheorems.agda` differ.  The old one
relates the two results by the parametricity relation at `B`.  The
new one is about what programs can observe, and does not mention a
relation.

**Does the relation itself give contextual equivalence?**  Not as it
stands: the relation says nothing about contexts, and closing it under
them is not proved.  The simulation does that part here.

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
- **Chosen relations that read the world** (next section).

## Do chosen relations need to read the world?

Take `R = {(3, true)}`.  It gives the same answer in every world, and so
does every relation chosen for a free theorem above.

In New's thesis (*A Semantic Foundation for Sound Gradual Typing*, 2020,
Figure 10.27) the definition does allow dependence: a relation in
`Rel_n[A_l, A_r]` is a set of triples (world, value, value), closed under
world extension.  To define this, worlds and relations are stratified by
the step index, since worlds contain relations.  What he uses it for:

- **Free theorems (Section 10.7).**  The relations are the singleton
  `{(w, V_A, V_B) | w ⊒ w₀}` (Theorems 273, 274, 278, 279), the empty
  relation (277) and `{(true, false), (false, true)}` (Lemma 275).  The
  only use of the world is `w ⊒ w₀`, which keeps the values in scope.  An
  `atom` gets the same from its store embeddings `ρl`, `ρr`.
- **Known type variables `X ≅ A` (Figure 10.28).**  The relation for `X`
  is the value relation at `A`, which does read the world.  Here that is
  a `desc` entry, which holds the precision derivation and is interpreted
  in the current world.

So both of his uses are covered: relations that do not read the world by
`atom`, and the value relation at a type by `desc`.  What is missing is a
relation that is neither, such as "related at `B` to the result of
`f · a`", which the proof of `free-comp` in `proof/Param/` uses.

## Size

Lines of code, without comments and blank lines.

| | Two relations (`main`) | One relation, `proof/Param/` retired |
|---|---:|---:|
| Definitions of relations and worlds | 836 | 552 |
| Proof of the guarantee | 28,673 | 28,749 |
| Proof of parametricity | 3,009 | 75 |
| Free theorems | 1,994 | 2,055 |
| Contextual equivalence | 0 | 1,622 |
| **Total** | **34,512** | **33,053** |

With `proof/Param/` retired, the total is 1,459 lines smaller, 4%.  In the
left column `free-comp` takes 972 lines and is stated with the relation.
In the right column it takes 2,066 (444 for the parametricity part and
1,622 for contextual equivalence) and is stated with contextual
equivalence.  Without `free-comp` on the right, the total is 30,987, 10%
smaller.

- **Parametricity gets much smaller.**  The guarantee's fundamental
  theorem does the work, so `Refl.agda` (75 lines) replaces 3,009.
- **The total does not.**  The proof of the guarantee is 83% of it, and
  sharing leaves that proof as it was.
- **One concept fewer to learn, but the harder one stays.**  The second
  relation, its worlds and `Resizing` (317 lines) go.  The relation that
  stays gains one constructor and moves to `Set₁`.  It is larger than the
  one retired: it has two directions, relates terms of two types, and has
  clauses for precision that parametricity does not use.

While both developments are kept, the merged one adds to the total.

## Decision

Whether to retire `proof/Param/`.  Its fundamental theorem for cast terms
that are not compiled programs is not wanted, and `free-comp` now holds up
to contextual equivalence.  What would still be lost is its old
statement, that the two results are related at `B`.
