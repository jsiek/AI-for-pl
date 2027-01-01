# One logical relation for the DGG and parametricity

**Answer: yes, for compiled programs.**  The relation that proves the
dynamic gradual guarantee (`proof/LR/`), with one constructor added,
also gives relational parametricity, with no `Resizing` hypothesis.
`make check` passes.  The
separate parametricity relation of Step 3 (`proof/Param/`, last at commit
`c4b71b1a`) is retired.  The public statements are in
`Parametricity.agda`, `FreeTheorems.agda` and `ContextualEquivalence.agda`.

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

A new name's entry describes the seals and what is under them
([overview.md](overview.md), Section 10, "Runtime imprecision").

```text
clo p δ               payloads related at a precision derivation (before)
atom A A′ R ρl ρr     payloads related by any relation R (new)
```

`sealᴸ α ℕ (sealᴿ (atom ℕ 𝔹 {(3, true)} …) β 𝔹)` relates
`3 ⟨ α♯ ⟩` to `true ⟨ β♯ ⟩`.  No closure `clo` can, because `ℕ ⊑ 𝔹` has no
derivation.

`R` (`AtomRel`, `proof/LR/RuntimeImprecision.agda`) is `Set`-valued, may depend on the
stage and the stores, is kept when the stores grow, and is closed
downward in the stage.  It does not read the world.

The `∀` clauses already quantified over entries, so they now quantify
over all such `R`, both for a new pair of names and for a new left name
alone.  The fundamental theorem's type application still supplies a
closure.

## Why the proof of the guarantee survives

The cast lemma takes seals off and passes the contents on, so no row of it
needed a new argument.  The lemmas about derivations got a new case:
renaming, monotonicity and downward closure.  The statement in `GradualGuarantee.agda`
is unchanged.

## Why PR #250's obstacle does not arise

There, a relation chosen for a name was stored in the world and itself
took a world, so it had to be read one stage down.  For a left-only name
in the direction `≻` that lost a stage the proof could not pay for.
Here `atom` takes no world, and `clo` is syntax, interpreted at whatever
stage it is met.

## Universes

An entry holds a relation, so `RImp`, `Entry`, `World` and `𝒱` move from
`Set` to `Set₁`.  `R` stays in `Set`, so there is no circle and nothing
to resize.  The price: `R` cannot be defined from `𝒱` itself.

## Parametricity

`reflℰ` (`proof/LR/Guarantee.agda`): a closed compiled program is related to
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

**Theorem** (`free-comp-cast`, `FreeTheorems.agda`).  Let `F` be
a compiled program of this type, and `f : A ⇒ B` and `a : A` closed typed
values.  If `F [A] [B] f a` returns a value, then
`F [A] [B] f a ≈ᶜᵗˣ f a`.

`Q ≈ᶜᵗˣ Q′` (`ContextualEquivalence.agda`) says: in every context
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

**In compiled source contexts** (`free-comp`, `FreeTheorems.agda`).  With
the same premises, `F [A] [B] f a ≃ᶜ f a ⦂ B`: the two are equivalent in
every compiled source context, with the hole under any `λ`s and `Λ`s
(next section).  So for the example above and the context
`(λh:ℕ ⇒ ℕ. h 5) □`, both programs return `5`.

It follows from the theorem above (`≈-≃`,
`proof/Contextual/SourceContexts.agda`): a compiled source context is one
of the cast contexts (`cxt`), and it stays typed when a typed program
fills its hole (`plug-typed`).  So this version, too, depends on the
simulation.

**At a base type** (`free-comp-base`): if `B = ι`, both programs return
one constant.

**Why the relation alone does not give it yet.**  `⊨-≃` needs the two
programs related both ways.

- `F [A] [B] f a` on the left looks provable: a world's left scope may
  grow in any way.
- `F [A] [B] f a` on the right does not go through.  In the example, the
  right store has the two names `X := ℕ ⇒ ℕ` and `Y := ℕ ⇒ ℕ` below any
  that `f` creates, and the result must be related in a world whose right
  store is that one.  The chosen relation for `Y` holds only terms, so it
  forgets which names were created when.  An `atom` would have to record
  the right store.

One direction is not enough: it leaves open that `C[F [A] [B] f a]` blames
and `C[f a]` does not.

## Related terms are contextually equivalent

`M` and `M′` below both have type `★ ⇒ ★`, and `M ⊑ M′`
(`notes/ContextualRuns.agda`, checked).

```text
M  = λx:★. (λz:★. z) ((λy:ℕ. y) x)
M′ = λx:★. (λz:★. z) ((λy:★. y) x)

context                    with M        with M′
(λn:ℕ. n) (□ 3)            returns 3     returns 3
(λb:𝔹. b) (□ true)         blames        returns true
```

So `M` approximates `M′`, up to blame, and `M′` does not approximate `M`.

**Contexts** (`SrcCxt`, `ContextualEquivalence.agda`) are typed
source contexts, compiled.  The hole may have any type and may be under
`λ` and `Λ`, so `M` and `M′` may be open.  Under a `Λ`, both instances of
its body must be values (`Fits`).

**Definitions.**  `Γ ⊢ M ≲ M′ ⦂ A`: in every context `C` of base type,

- if `C[M]` returns `κ`, then `C[M′]` returns `κ`
- if `C[M′]` returns `κ`, then `C[M]` returns `κ` or blames
- if `C[M′]` blames, then `C[M]` blames
- if `C[M]` diverges, then `C[M′]` diverges

`Γ ⊢ M ≃ M′ ⦂ A`: in every such context the two return the same
constants, and one blames, or diverges, if and only if the other does.

`M ≲ᶜ M′ ⦂ A` and `M ≃ᶜ M′ ⦂ A`, for closed programs: the same for every
`Γ`.  The difference matters: a hole in `[]` is under no binder, so
`[] ⊢ M ≃ M′ ⦂ A` says nothing about the context `λx:ℕ. □`, and
`M ≃ᶜ M′ ⦂ A` does.

**Theorem** (`⊨-≲`).  If `M` and `M′` are related at `A ⊑ A` by the
semantic judgment, then `Γ ⊢ M ≲ M′ ⦂ A`.  **Corollary** (`⊨-≃`).  If they
are related both ways, then `Γ ⊢ M ≃ M′ ⦂ A`.

The proof is a congruence (`congruence`), one compatibility lemma for each
constructor of a context, followed by the guarantee's adequacy argument.
The compatibility lemmas already took semantically related subterms.

**Closed programs** (`closed-⊨`).  If closed typed programs are related in
the empty context, then they are related in every context.  So `⊑ᴳ-≲`, the
instance for closed source programs with `M ⊑ M′` at one type, concludes
`M ≲ᶜ M′`.

**Programs that run to a compiled program** (`⇝-≃`,
`proof/Contextual/Running.agda`).  If a closed typed `M` runs to `N`, up
to the names the run creates, and `N` is a compiled program, then
`M ≃ᶜ N`.  So `(λx:ℕ. x) 3 ≃ᶜ 3`.  With parametricity this turns three free
theorems into equivalences.  Each assumes that the instance returns a
value, and that `a` and `b` are compiled values.

| Theorem | Type of `F` | Conclusion |
|---|---|---|
| `free-id-≃` | `∀X. X ⇒ X` | `F [T] a ≃ᶜ a` |
| `free-const-≃` | `∀X. X ⇒ ι` | `F [T] a ≃ᶜ κ` for some `κ` |
| `free-choice-≃` | `∀X. X ⇒ X ⇒ X` | `F [T] a b ≃ᶜ a` or `F [T] a b ≃ᶜ b` |

**Limits.**

- Contexts are compiled ones.  The relation has no compatibility lemma
  for seals or arbitrary coercions.  `≈ᶜᵗˣ` above covers those too.
- Being related in the empty world is not shown to imply being related in
  every world.  A world's right scope may only grow with newer names
  (`Grows`), and a run's new names on top of an older store are not such
  a growth.  `⇝-≃` avoids the question: it goes back from `N`, which is
  related to itself in every world.
- The converse, that contextually equivalent terms are related, is not
  proved.

## A theorem that needs both properties

`ident-⊑`: let `M ⊑ M′` with `M : ∀X. X ⇒ X` and `M′ : ★ ⇒ ★`.  If
`M [T] a` returns a value, then `M′ v` returns `v`, for every closed
value `v : ★`.

For the `F` and `G` above: `F [ℕ] 3` returns `3`, so `G` applied to
`true` injected into `★` returns `true` injected into `★`
(`notes/OneRelationRuns.agda`, checked).

The proof instantiates the left alone, at the entry
`sealᴸ α ℕ (atom ℕ ★ {(3, true injected)} …)`.  The guarantee's old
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
  source programs.  The retired relation covered every well-typed cast
  term, including ones with seals, for which cast-calculus precision has no
  rule outside a type application.
- **`free-comp` stated with a relation.**  The retired statement related
  the two results at `B`.  Contextual equivalence replaces it.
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
  a `clo` entry, which holds the precision derivation and is interpreted
  in the current world.

So both of his uses are covered: relations that do not read the world by
`atom`, and the value relation at a type by `clo`.  What is missing is a
relation that is neither, such as "related at `B` to the result of
`f · a`", which the retired proof of `free-comp` used.

## Size

Lines of code in GTSFNu, without comments, blank lines and `notes/`, when
the two relations were merged.  The relation has since been restated
([runtime-imprecision.md](runtime-imprecision.md)), which brings the total to
42,696.

| | Lines |
|---|---:|
| `main`, with two relations | 49,138 |
| Removed: worlds, relation and `Resizing` | −314 |
| Removed: proofs (`proof/Param/`) | −4,845 |
| Removed: old statements | −136 |
| Added: changes to the guarantee's relation and proof | +110 |
| Added: parametricity (`Refl.agda`) | +69 |
| Added: proofs of the free theorems | +1,956 |
| Added: proofs about contextual equivalence | +2,113 |
| Added: reflexive proxies, moved out of `proof/Param/` | +88 |
| Added: new statements and `All.agda` | +337 |
| **With one relation** | **48,516** |

So the total is 622 lines smaller, 1.3%.  Without contextual equivalence,
which `main` does not have, it would be about 5% smaller.

- **Parametricity gets much smaller.**  The guarantee's fundamental
  theorem does the work.
- **The total does not.**  Most of the development is the proof of the
  guarantee, and sharing leaves that proof as it was.
- **One concept fewer to learn, but the harder one stays.**  The second
  relation, its worlds and `Resizing` are gone.  The relation that stays
  gains one constructor and moves to `Set₁`.  It is larger than the one
  retired: it has two directions, relates terms of two types, and has
  clauses for precision that parametricity does not use.
