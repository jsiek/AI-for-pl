# Step 2: ν and instantiation, as in GTSF (design)

Step 2 of [plan.md](plan.md).  Notation as in the plan (c26's).  When
the step is done, the lasting content moves into
[overview.md](overview.md).


## Status

Stage 1 (this note, with the counterexample hunt) is written; no Agda
has changed yet.  Next: stage 2, definitions and type safety.  Open
problems: none found (see "Counterexample hunt").


## Example: before and after

The plan's example (comparison, Section 3.1), the less precise program
of O1: `G` computes to `V = (λy. y) ⟨ να. α! → α? ⟩` and is then cast
to `★ → ★`.

Step 1a (GTSFImp's runs; the evidence `ν̅X. (？X → X!)` closes `X` at
`★` and reveals):

    V ⟨ ν̅X. (？X → X!) ⟩
    —→[β₁:=★]  (V ⦂∀X.(X⇒X) [β₁]) ⟨ β₁♯ → β₁♭ ⟩ ⟨ id_★ → id_★ ⟩   β-inst
    —→[β₂:=β₁] (λy. y) ⟨ β₂! → ？β₂ ⟩ ⟨ β₂♯ → β₂♭ ⟩
                 ⟨ β₁♯ → β₁♭ ⟩ ⟨ id_★ → id_★ ⟩                     β-gen

Two allocations, the second inside the instantiation: a `∀` clause
that re-runs the instantiation from another world allocates in a world
it did not choose, which is why GTSFImp needs replay for this program.

Step 2 (c26's runs):

    V ⟨ ν̅α. α♯ → α♭ ⟩
    —→          να:=★. V α ⟨ α♯ → α♭ ⟩                            β-ν̅
    —→[β₁:=★]   (V β₁) ⟨ β₁♯ → β₁♭ ⟩                              ν-step
    —→          (λy. y) ⟨ β₁! → β₁? ⟩ ⟨ β₁♯ → β₁♭ ⟩                β-ν•

One allocation, made by the binder.  The instantiation
`(V⟨να.c⟩) β₁ —→ V⟨c[β₁]⟩` allocates nothing, so a re-run from any
world arrives at the program's own value.

A type application in the more precise program, before and after:

    Step 1a   (ΛX. λx. x) ⦂∀(X⇒X) [ℕ] · 3
              —→[α:=ℕ]  (λx. x) ⟨ α♯ → α♭ ⟩ · 3                    β-Λ
              —→  ((λx. x) · 3 ⟨ α♯ ⟩) ⟨ α♭ ⟩                       β-⇒
              —→  3 ⟨ α♯ ⟩ ⟨ α♭ ⟩                                   β
              —→  3                                                 seal-unseal

    Step 2    (να:=ℕ. (ΛX. λx. x) α ⟨ α♯ → α♭ ⟩) · 3
              —→[α:=ℕ]  ((ΛX. λx. x) α) ⟨ α♯ → α♭ ⟩ · 3             ν-step
              —→  (λx. x) ⟨ α♯ → α♭ ⟩ · 3                           β-Λ•
              —→  ((λx. x) · 3 ⟨ α♯ ⟩) ⟨ α♭ ⟩                       β-⇒
              —→  3 ⟨ α♯ ⟩ ⟨ α♭ ⟩                                   β
              —→  3                                                 seal-unseal

One step more: the allocation and the instantiation are now separate
steps.  With two type applications, `(ΛX. ΛY. λx:X. x) [ℕ] [𝔹] 3`,
Step 1a allocates three times (`α := ℕ`, then `β := 𝔹` by `β-∀♯` and
`β′ := β` by the inner `β-Λ`); Step 2 allocates twice, once per
binder, and the generated `∀Y. (α♯ → α♭)` is instantiated by
`β-∀•`, which allocates nothing.


## Terms

    Term  L, M, N  ::=  … | να:=A. L α ⟨ c ⟩ | V α | M ⟨ c ⟩ | …

with the type application `M ⦂∀X.B [A]` deleted.

* `να:=A. L α ⟨ c ⟩`, the binder: `L : ∀X.C`, and `c : C[α] ⇝ B` is a
  coercion in the scope extended by `α`.  In the Agda
  `ν:= A ∙ L ⟨ c ⟩ : Term Δ` with `c` at `suc Δ`, its variable 0 being
  `α`.
* `V α`, the run-time application at the newest name.  In the Agda
  `V • : Term (suc Δ)` for `V : Term Δ`: the term `V` was formed
  before `α` was allocated, and `•` applies it to the newest name,
  variable 0.  So the shift of `V` is part of the constructor, and the
  instantiation rules below need no substitution at all (see "Why no
  substitution").  `V •` is created only by the allocation step.
* Coercions: `νX. c` (GTSFImp's `gen`) and `ν̅X. c` (GTSFImp's `inst`)
  are renamed `ν_` and `ν̅_` in the Agda; `∀♯` is deleted.

## Coercion typing and modes

    ν̅ᵐ μ ⊢ c : A ⇝ ⇑B          (ν̅ᵐ μ = μ, X at X♯)
    ---------------------------------- (ν̅)  A not a variable, X ∈ A,
    μ ⊢ ν̅X. c : ∀X.A ⇝ B                     B ≠ ★

    genᵐ μ ⊢ c : ⇑A ⇝ B
    ---------------------------------- (ν)   B not a variable, X ∈ B,
    μ ⊢ νX. c : A ⇝ ∀X.B                     A ≠ ★

* The body of `ν̅X. c` binds `X` at mode `X♯` (GTSF's `instᵈ` gives
  `seal-or-id`), where Step 1a bound it at `X∼★`.  So `c` holds seals
  at `X` with representation `★`, as in c26 (`c[α] : B[α] =⇒_{Σ,α:=★} A`,
  line 2495), and no tags at `X`.  Example:
  `ν̅α. α♯ → α♭ : ∀X. X ⇒ X ⇝ ★ ⇒ ★`.
* The body of `νX. c` keeps `★∼X` (GTSF's `genᵈ`, `tag-or-id`).
* Evidence still has `inst` at `X∼★` (consistency is unchanged), so
  the embedding `⌈_⌉` of evidence into coercions is no longer the
  identity on `inst`: inside an `inst` body a tag at the bound
  variable becomes an unseal at `★`, and a projection a seal at `★`.
  Example: `⌈ inst X. (？X ↦ X!) ⌉ = ν̅α. α♯ → α♭`.  This is
  well defined because in evidence a tag at a variable is always
  `(id X) !` and a projection `？(id X)` (a coercion into a variable
  from a type that is neither that variable nor `★` does not exist,
  `nonstar-nonvar-to-var-impossible`).  In the Agda, `⌈_⌉` is defined
  over a relation between the evidence's and the coercion's modes
  that is the identity except at `ν̅`-bound variables (`X∼★` or `★∼X`
  against `X♯`).

## Coercion validity (Σ ⊢♯ c)

Step 1a's `Σ ⊢♯ c` admitted embedded evidence wholesale and said
where seals may occur, because a `∀♯` under a tag was stuck.  With
`∀♯` gone, the check becomes structural, as c26's `Σ ⊆ Γ`: every seal
agrees with the store; under `∀X` and `νX` the store is lifted (`X` has
no entry); under `ν̅X` it binds `X := ★`.  In addition the body of every
`νX. c` is `GenSafe` (next section).  The compiler's coercions are
valid by a lemma (`⌈⌉-valid`, from the eager normal form).

## GenSafe

    GenSafe c  ::=  c → d | ∀X. c | νX. c (c GenSafe)

`ν̅X. c` is no longer `GenSafe` (the plan's departure: a `να` body does
not start with `ν̅`).  Otherwise `(V⟨να.ν̅γ.d⟩) α —→ V⟨ν̅γ.d[α]⟩`
would allocate `γ` inside an instantiation (paper check, Section 6,
attempt 2).  The compiler never produces such a body: its casts are in
GTSFImp's eager normal form (`proof/LR/EagerCast.agda`), in which a
`gen` body is `c ↦ d`, `∀ᶜ c` or `gen g`; `eager` swaps
`gen (inst d)` to `inst (gen d̃)`.  Example: the evidence
`∀Y. Y ⇒ ★ ∼ ∀X. ★ ⇒ X` is `gen X. inst Y. (？Y ↦ ？X)` before and
`inst Y. gen X. (…)` after `eager`; its embedding
`ν̅Y. νX. (…)` allocates at the cast, as c26's narrowing normal form
`ν̅β.…;να.…` does.

Because `GenSafe` is part of `Σ ⊢♯ c`, the risk "is GenSafe preserved
by `(V⟨να.c⟩) α —→ V⟨c[α]⟩`" reduces to: the body's validity is
carried along, and a `GenSafe` coercion is inert, so `V ⟨ c ⟩` is a
value.

## Term typing

    Γ ⊢ L ⦂ ∀X.C    c : μ ⊢ C ⇝ ⇑B    (Σ, α:=A) ⊢♯ c
    ---------------------------------------------- (⊢ν)
    Γ ⊢ να:=A. L α ⟨ c ⟩ ⦂ B

    ⟨ Δ , Σ , ∅ ⟩ ⊢ V ⦂ ∀X.C    Value V
    ------------------------------------- (⊢•)
    ⟨ Δ, α , (Σ, α:=A) , ∅ ⟩ ⊢ V α ⦂ C[α]

* `⊢•` types `V α` only in a store whose newest entry is `α`, and only
  in the empty term context (run-time terms are closed).  Its
  conclusion's context is not a variable, so the typing judgment's
  context becomes an index rather than a parameter.
* `Λ`-bound variables have no store entry (`store-lift`), as now.
* **RuntimeOK** (GTSF's `NuTerms`): `V α` may occur only at the
  redex, the place the allocation step put it: `No•` terms, `(V α)`
  itself, and the congruence positions in evaluation order, with every
  other part `No•`.  Typing alone does not exclude
  `(να:=B. L β ⟨ e ⟩) · (V α)`, which is typed (both under the store
  whose newest name is `α`) but whose left allocation would shift the
  right `V α` off the newest name.  Preservation takes `RuntimeOK` as a
  hypothesis and preserves it; compiled terms are `No•`.

## Reduction

Pure steps (`—→`), new or changed:

    (ΛX. V) α               —→  V[α]                 (β-Λ•)
    (W ⟨ ∀X. c ⟩) α          —→  (W α) ⟨ c[α] ⟩       (β-∀•)
    (W ⟨ νX. c ⟩) α          —→  W ⟨ c[α] ⟩           (β-ν•)
    W ⟨ ν̅X. c ⟩              —→  να:=★. W α ⟨ c ⟩      (β-ν̅)
    να:=A. blame α ⟨ c ⟩     —→  blame                (blame-ν)

The only allocation (`—→[ χ ]`):

    να:=A. V α ⟨ c ⟩  —→[α:=A]  (V α) ⟨ c ⟩            (ν-step)

with the congruence `ξ-ν` for the binder's body.  Deleted: `β-Λ`,
`β-inst`, `β-gen`, `β-∀♯` (the allocating rules), `β-∀` with its
substitution `c [ C ]⇝`, `ξ-•` and `blame-•`.  There is no `ξ-•`:
`V α` always applies a value.

**Why no substitution.**  In the Agda, `(Λ V) • —→ V`: `Λ V : Term Δ`
has body `V : Term (suc Δ)` whose variable 0 is the bound `X`, and
`(Λ V) • : Term (suc Δ)` reads variable 0 as the newest name `α`.  So
`V` is already `V[α]`.  Likewise `(W ⟨ ∀ᶜ c ⟩) • —→ (W •) ⟨ c ⟩` and
`(W ⟨ ν c ⟩) • —→ ⇑ᵗᵐ W ⟨ c ⟩`: the body `c` at `suc Δ` is `c[α]`.
The opening `c [ C ]⇝` and the closing `c [ ★/0 ]⇝`, and the
substitution environments `SubstEnv⇝` they need (Step 1a, overview
"Substitution into coercions"), are then used by no rule.

## Compilation

    ⟦ M [A] ⟧  =  να:=A. ⟦ M ⟧ α ⟨ B⟪α↑A⟫ ⟩         (M : ∀X.B)

where `B⟪α↑A⟫ : B[α] ⇝ B[A]` is the generated reveal (c26's `B[α♯]`,
lines 2466-2471), now built with `∀X. c` where Step 1a used `∀♯`.  Its
seals at `α` have representation `A`, which the binder's store entry
`α := A` validates.

## The relation's `∀` clauses

A clause quantifies over futures with one new name on each side, the
newest, instead of over codes `S`.  For `p : Φ, X⊑Y ⊢ A ⊑ B`:

    𝒱ᵈₙ⟦ ∀⊑∀ p ⟧ Vl Vr  iff  for every e : w′ ⊒ w, n′ ≤ n, and every
      pair of new names (α left, β right) added to w′, with α tagged
      by (β, E) for a well-formed entry E = seals α Xs (rseal β ∷ Ys) c
      whose right representation is β's store binding:
        ℰᵈₙ′⟦ p ⟧ w″ (δ′, X⊑Y ↦ (α, β, E))  (Vl′ α)  (Vr′ β)

In the Agda, a record `NewPair w` (the right binding `Ar`, the right
step `Step1 (pre w) (bind Ar) p′ ρ` (a fresh name, or the oldest
reserved one), the entry and its well-formedness) and the world
`pairW w np ⊒ w`.  The left-only clause (`∀⊑`, `allOnly`, `allOnlyG`)
adds a left name only, tagged `(nothing, E)` with `E`'s right values at
`★` (Step 1's `OnlyS`), and relates `Vl′ α` to `Vr′`.  The dead clause
(`∀⊑★`) is the pair clause over a dead variable.

The leaf of `X` is the name's entry `E` (a syntactic leaf), read as
store names' entries are: after peeling the left seal `α♯`, one stage
down, or in `≻` with no right wrapper by `G` at the same stage.  So:

* `Leaf` becomes `Entry`; the semantic leaves (`sem`, `RelΩ`,
  `leafBelow`, `descBelow`, `leafG`, `descG`, `onlyLeaf`, `laterΩ`,
  `leafBelowS`, `onlyLeafS`) go;
* the codes (`SDesc`, `WFS`, `OnlyS` as a record predicate,
  `leftTyS`, `rightTyS`, `peelSL`, `peelSR`) go: their fields are the
  entry's; `∸1-≤′` goes with the guarded clause's leaf bound;
* `PreTy` goes from the clauses: `Vr′ β` needs no type annotation or
  type argument in the right store.

Replay stays (plan, option B): a world `w′ ⊒ w` may reserve right
names, and the new right name may be the oldest reserved one
(`Step1`'s `take`).


## Counterexample hunt

Each risk was run by hand on concrete programs against the rules
above.  **[hand]** means checked by hand; **[sketch]** that the
argument is the shape of a proof, not a proof.  None fails.

### R1. GenSafe and `(V⟨να.c⟩) α —→ V⟨c[α]⟩`

* O1's `G` computes to `V = (λy. y) ⟨ να. α! → α? ⟩`;
  `(V) β₁ —→ (λy. y) ⟨ β₁! → β₁? ⟩`, a value (`c → d` is inert).
  **[hand]**
* Overview's `blameExample`, `νX. νY. (X! → Y! → ？X)`: the first
  instantiation gives `V ⟨ νY. (α! → Y! → ？α) ⟩`, a value because the
  inner body is `GenSafe`.  **[hand]**
* The one way to break it, a `ν` body starting with `ν̅`: excluded by
  `GenSafe` in validity; compiled casts are eager (no `gen (inst …)`),
  and reduction never forms a new `ν` body (it only shifts coercions,
  which keeps heads).  **[hand]**

### R2. Type preservation with modes

The plan's example, typed at every step **[hand]**:

    V ⟨ ν̅α. α♯ → α♭ ⟩                    ν̅'s body: α at X♯, α := ★
    —→ να:=★. V α ⟨ α♯ → α♭ ⟩             ⊢ν: (Σ, α:=★) ⊢♯ α♯ → α♭
    —→[β₁:=★] (V β₁) ⟨ β₁♯ → β₁♭ ⟩        ⊢•: V : ∀X. X ⇒ X
    —→ (λy. y) ⟨ β₁! → β₁? ⟩ ⟨ β₁♯ → β₁♭ ⟩
       inner cast: β₁ at ★∼X (tags), store-lift weakened to α := ★;
       outer cast: β₁ at X♯ (seals)
    applied to 3 ⟨ℕ!⟩:
    —→ ((λy. y) ⟨ β₁! → β₁? ⟩ · 3 ⟨ℕ!⟩ ⟨ β₁♯ ⟩) ⟨ β₁♭ ⟩     β-⇒
    —→ … —→ 3 ⟨ℕ!⟩ ⟨ β₁♯ ⟩ ⟨ β₁! ⟩ ⟨ ？β₁ ⟩ ⟨ β₁♭ ⟩
    —→ 3 ⟨ℕ!⟩ ⟨ β₁♯ ⟩ ⟨ β₁♭ ⟩ —→ 3 ⟨ℕ!⟩                tag-untag, seal-unseal

The tag `β₁!` and the seal `β₁♯` sit in different casts, each with its
own modes; c26's invariant (i) is not needed (as in Step 1a).  The
other steps: `β-Λ•` needs typing under `store-lift` to weaken to
`store-bind` (a `Λ`-bound variable has no seals, since it has no store
entry); `β-∀•`'s body is at mode `X∼X`, so it has only `id` at `α`.
**[hand]**

### R3. The cast lemma's intermediate world, in the replay cases

The paper check's counterexample: the lp casts
`W = U ⟨ ∀X. ν̅γ. (id_X → γ♯ → id_X) ⟩` by `ν̅β. (β♯ → id_★ → β♭)`:

    W ⟨ ν̅β. … ⟩ —→ νβ:=★. … —→[β₁:=★] (W β₁) ⟨…⟩
      —→ (U β₁) ⟨ ν̅γ. … ⟩ ⟨…⟩ —→ (ΛY. λx.λy. x) ⟨ ν̅γ. … ⟩ ⟨…⟩
      —→ νγ:=★. … —→[β₂:=★] … —→ W′ = (λx.λy.x) ⟨ id→β₂♯→id ⟩ ⟨…⟩

For each left instantiation `α` of the goal's clause, case 6 uses the
hypothesis (pair clause of `U`, `W`) at an intermediate world: the
hypothesis world `w` with `α` added on the left and `β₁` on the right,
and `β₂` reserved.  In it `β₁` is the newest store name (the new right
name is `take`n from the reservation, which the clause allows), and the
re-run of `W β₁` takes the reserved `β₂` for its `γ`, arriving at the
program's `W′` by determinism.  This works for the second call too
(`f[𝔹][ℕ]`, goal world `[α₁, α₁′, α₂] / [β₁, β₂]`): the intermediate
world skips `α₁` and `α₁′` on the left (left embeddings may skip
names) and is `[β₁] + β₂ reserved` on the right, a prefix of the goal's
scope.  In the intermediate world `α` is paired with `β₁`, while in
the goal's world it is left-only; carrying the result over is what
replay's transfer lemmas already do (`ℰ-replay≻ᵛ`, `ℰ-replay≺ᵛ`,
`proof/LR/CaseBV6.agda`).  **[hand, sketch]**

For the O1 programs and c26's Examples 20 and 21 (a `ν̅` meeting a
`να` value) the re-run allocates nothing, so the intermediate world
needs no reservation.  **[hand]**

### R4. F2's failing case with a name in place of a semantic leaf

F2's probe: in `≻`, the mp `(ΛX. λx:X. x)` instantiated at `ℕ` (the
`•⊑` case: only the left instantiates) against an lp of type `★`, then
applied to `3` against `3 ⟨ℕ!⟩`.  The target is `ℕ ⇒ ℕ ⊑ ★`, read by
`G n₁` as `funStar ≻ (n₁ − 1)`.

* The left binder allocates `α := ℕ` (an uncounted left step in `≻`);
  the proof picks α's entry `E = seals α [] [] (ι⊑★)`: left `ℕ`
  values sealed by `α` against right `★` values.
* The guarded clause at the values' stage `n₁ = k + 1`, at `n′ = n₁`,
  gives the body `X ⇒ X ⊑ ★` by `Gᵇ (k + 1)`, which is
  `funStar ≻ k` with `X ↦ E`: the same budget the target needs
  (probe B needed `funStar 2` at stage 3, and gets it).
* An argument pair at stage `m ≤ k`, `3` against `3 ⟨ℕ!⟩` at `ι⊑★`:
  the left's reveal seals it to `3 ⟨ α♯ ⟩`; at `X⊑★` the leaf is `E`,
  which peels `α♯` and reads its contents by `G m (ι⊑★)` (guarded, no
  right wrapper), which is `baseInj` again.  The result comes back at
  `X⊑★`, is unsealed by the left's `α♭`, and is read by the same
  `G m′ (ι⊑★)` the target asks for.

So the entry, read at the same stage after peeling the left seal, does
what F2's bound `n′ − 1` on the semantic leaf did, with no bound.
**[hand]**  (The conversion lemma's seal rows must hold at a body into
`★` in `≻` with no slack; that is checked when the lemma is ported.)

### R5. Instantiations that reach a `ν̅`

* Under a `∀X` cross (the counterexample, R3): replay, kept.
* At the head of a `να` body: excluded by `GenSafe` (R1).
* Inside a function coercion: runs at application, not at
  instantiation (paper check, attempt 5).  **[hand]**

### c26 Examples 8 and 19

* Example 8 (instantiate `id` at `★` and at `ι`): both sides compile
  to binders, `να:=★. id α ⟨ α♯ → α♭ ⟩` against `να:=ι. …`; the
  `•⊑•` case pairs the two new names with the entry `ι⊑★` (the type
  arguments' precision).  Runs as in c26.  **[hand]**
* Example 19 (rebinding, `β := α`): the inner binder
  `νβ:=X. (ΛY. λy:Y. y) β ⟨ β♯ → β♭ ⟩` is typed with `X` a `Λ`-bound
  variable (no store entry; the binding `β := X` is any type).  At run
  time `X` is `α`, so `β := α`: β's entry's contents are described
  through α's entry, as store names bound to names are now.  **[hand,
  sketch]**


## Local choices

* Agda names: the binder `ν:= A ∙ L ⟨ c ⟩` (`:=` is accepted inside a
  mixfix name; checked with Agda 2.8.0), the run-time application
  `V •` (GTSF's), the coercions `ν_` and `ν̅_`, the `ν̅` body's modes
  `ν̅ᵐ μ = X♯ ∷ μ`.  Rule names `β-Λ•`, `β-∀•`, `β-ν•`, `β-ν̅`,
  `ν-step`, `ξ-ν`, `blame-ν`.
* `V • : Term (suc Δ)` for `V : Term Δ`, rather than GTSF's
  `_• : Term → Term` at the same scope: the shift is in the
  constructor, so no instantiation rule substitutes (see "Why no
  substitution").  Renaming `V •` along an embedding that keeps the
  newest variable renames `V`; along one that skips it (never needed
  for a `RuntimeOK` term) it renames `V` into the scope below and
  applies it to the new newest variable.
* The typing judgment's context is an index (for `⊢•`).
* `Σ ⊢♯ c` is structural and carries `GenSafe` at `ν`.


## Findings

None yet.
