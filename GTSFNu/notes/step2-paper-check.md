# Step 2 paper check: do the `∀` clauses still need replay?

Status: done on paper (2026-12-14).  Nothing here is machine-checked;
each claim is marked **[hand]** (checked by hand against the cited
rules) or **[not checked]**.

Notation is c26's, as in the plan's Notation section.  Precision
diagrams follow GTSFImp: the more precise program (mp) on the left,
the less precise one (lp) on the right; reduction is vertical.

The hypothesis (`GTSFNu/notes/plan.md`, Step 2): under Step 2's rules,
re-running an instantiation allocates nothing, so the `∀` clauses can
quantify over names already in the world, and then the reserved right
scope, replay and the semantic leaves go.


## Verdict

**The hypothesis holds for the O1 programs but fails in general.**
Re-running an instantiation allocates whenever the instantiated value
carries a coercion `∀X.s̅` whose body is a widening that starts with
`ν̅`.  c26's widening grammar allows exactly that (`g̅ ::= … | ∀X.s̅`,
`i̅ ::= g̅ | ν̅α.i̅`, lines 3198-3200), and the source programs that
need it are ordinary: an lp whose type keeps an outer `∀` but
dynamizes an inner one.  For such programs the cast lemma needs
replay exactly as GTSFImp does (Section 6).

Two further findings:

* **GTSF's `•` is not enough** (Section 4).  The relation needs `V α`
  at a name that is not the newest, so Step 2 should take c26's own
  form `V α` with the side condition that `α` is newer than every name
  in `V`, which c26's typing rule (2667-2669) and weakening (2677)
  already give.  This is also c26's notation.
* **If allocation at instantiation is ruled out, the payoff is as
  hoped** (Sections 1 and 5): the bound variable of a `∀` clause is a
  name with a world entry, so the semantic leaves and the codes of the
  `∀` clauses go, as well as the reserved scope and replay.

The smallest fix found (Section 6, fix A): a `ν̅` under a `∀X` cross
allocates once, when the cast meets a value, instead of at every
instantiation.  It is a departure from c26 and needs one new coercion
form; it is **[not checked]** beyond the example.


## The counterexample

    U   =  ΛX. ΛY. λx. λy. x                 : ∀X.∀Y. X→Y→X

    mp  =  (λf:∀X.∀Y.X→Y→X. (λn:ℕ. f[𝔹][ℕ] true 4) (f[ℕ][𝔹] 3 false))
             ((λg:∀X.∀Y.X→Y→X. g) U)
    lp  =  (λf:★→★→★.       (λn:★. f true 4)       (f 3 false))
             ((λg:∀X.X→★→X.   g) U)

The two differ only in types, so `mp ⊑ lp` **[hand]**:
`∀X.∀Y.X→Y→X ⊑ ∀X.X→★→X` by `∀⊑∀` over `∀⊑` (Y compared with `★`),
and `∀X.∀Y.X→Y→X ⊑ ★→★→★` by `∀⊑` twice.

**The lp's run [hand].**  Passing `U` to `g` casts it to
`∀X.X→★→X`, by the widening

    d̅  =  ∀X. ν̅γ. (id_X → γ♯ → id_X)     : ∀X.∀Y.X→Y→X  ⇒  ∀X.X→★→X

which is a value: `W = U⟨d̅⟩`.  Passing `W` to `f` casts it by
`ν̅β. (β♯ → id_★ → β♭)`, which runs at once:

    W ⟨ν̅β. β♯→id_★→β♭⟩
    —→           νβ:=★. W β ⟨β♯→id_★→β♭⟩
    —→_{β₁:=★}   W β₁ ⟨β₁♯→id_★→β₁♭⟩
    —→           (U β₁ ⟨ν̅γ. id_{β₁}→γ♯→id_{β₁}⟩) ⟨…⟩      (V⟨∀X.c⟩) α
    —→           ((ΛY. λx.λy.x) ⟨ν̅γ. …⟩) ⟨…⟩               (ΛX.V) α
    —→           (νγ:=★. (ΛY. λx.λy.x) γ ⟨…⟩) ⟨…⟩          V⟨ν̅α.c⟩
    —→_{β₂:=★}   ((ΛY. λx.λy.x) β₂ ⟨id→β₂♯→id⟩) ⟨…⟩
    —→           W′ = (λx.λy.x) ⟨id_{β₁}→β₂♯→id_{β₁}⟩ ⟨β₁♯→id_★→β₁♭⟩

Two names, `β₁` and `β₂`, both before `f` is called; both calls of `f`
use `W′`.  This is GTSFImp's O1 timing (`β₁:=★`, then `β₂:=β₁`) back
again, with `β₂ := ★`.

**The mp's run [hand].**  `f[ℕ][𝔹]` compiles to two nested binders and
allocates `α₁ := ℕ` and `α₁′ := 𝔹`; `f[𝔹][ℕ]` allocates `α₂ := 𝔹` and
`α₂′ := ℕ`.  Inside `λx.λy.x`, the first call has `x = 3⟨α₁♯⟩` against
the lp's `3⟨ℕ!⟩⟨β₁♯⟩`, and `y = false⟨α₁′♯⟩` against
`false⟨𝔹!⟩⟨β₂♯⟩`.  So the world must give `α₁, α₂` the partner `β₁`
and `α₁′, α₂′` the partner `β₂`.

**Where the proof needs replay [hand, by the overview's argument].**
The lp's cast `ν̅β.…` against the mp's value (no cast) is a cast-lemma
case.  Its hypothesis, from the fundamental lemma, is that `U` and `W`
are related at `∀X.∀Y.X→Y→X ⊑ ∀X.X→★→X` (a `∀⊑∀` clause).  Its goal
is that `U` and `W′` are related at `∀X.∀Y.X→Y→X ⊑ ★→★→★` (a `∀⊑`
clause).  For each mp instantiation the proof uses the hypothesis at
the mp's name and the lp's `β₁`, and the hypothesis speaks about the
run of `W β₁` started from a world the proof picks:

| run of `W β₁` | lp store | allocates | result | `α′`'s partner |
|---|---|---|---|---|
| the program's, at the cast | `[β₁]` | `β₂` | `W′` | — |
| for `f[ℕ][𝔹]`, from `[α₁] / [β₁]` | `[β₁]` | `β₂` | `W′` | `β₂` |
| for `f[𝔹][ℕ]`, from `[α₁,α₁′] / [β₁,β₂]` | `[β₁, β₂]` | `β₃` | `W₃ ≠ W′` | `β₃` |

For the second call the world must contain `β₂`, the partner of
`α₁′`, so the re-run takes the next name `β₃` and relates the mp's
result to `W₃ = (λx.λy.x)⟨id→β₃♯→id⟩⟨…⟩`; the program holds `W′`,
which seals at `β₂`.  This is the overview's table ("Replay: the right
may allocate first") with one row changed.  Without reserved names
there is no world from which the re-run arrives at `W′`.


## 1. The proposed `∀` clauses

Each clause instantiates at names allocated after `w`.  Write `e : w′
⊒ w`, `n′ ≤ n`, `Vl′ = ρL(Vl)`, `Vr′ = ρR(Vr)`, `δ′ = δ↑e`, and "`α`
new in `w′`" for a name of `w′` outside the image of `w`'s store.

    𝒱ᵈₙ⟦ ∀⊑∀ p ⟧ Vl Vr, for p : Φ, X⊑Y ⊢ A ⊑ B,  iff  for all e, n′,
      and α new in w′ (left), β new in w′ (right) with partner(α) = β,
        ℰᵈₙ′⟦ p ⟧ w′ (δ′, X⊑Y ↦ (α, β, syn α))  (Vl′ α)  (Vr′ β)

    𝒱ᵈₙ⟦ ∀⊑ p ⟧ Vl Vr, for p : Φ, X⊑★ ⊢ A ⊑ B,  iff
      if B = ★ then injOf(p, Vr), and for all e, n′,
      and α new in w′ (left) with partner(α) = none,
        ℰᵈₙ′⟦ p ⟧ w′ (δ′, X⊑★ ↦ (α, syn α))  (Vl′ α)  Vr′

    𝒮ᵈₙ⟦ ∀⊑★ p ⟧ Vl Vr, for p : Φ, X dead ⊢ A ⊑ ★,  iff
      Vr = Wr⟨∀★!⟩ and for all e, n′,
      and α new in w′ (left), β new in w′ (right) with partner(α) = β,
        ℰᵈₙ′⟦ p ⟧ w′ (δ′, X dead ↦ α)  (Vl′ α)  (Wr′ β)

against GTSFImp's `allPair`, `allOnly`/`allOnlyG` and `allDead`
(`GTSFImp/proof/LR/Relation.agda` 536-611), which quantify over a code
`S` and give the bound variable the leaf `sem(leafBelowS S)` or
`sem(onlyLeafS S)`.

* **What the world must hold [hand].**  `α`'s tag, as now: its
  partner and its entry, whose core relates `α`'s binding to what the
  lp holds (`β`'s binding, or for a left-only `α` the lp's value at
  `★`).  The code `S` of GTSFImp's clauses becomes this entry; the
  quantification over codes moves into the quantification over
  worlds.  Who allocates: the programs' `να:=A` binders and `ν̅`
  casts; the clause only says "every name new in `w′`".
* **Why the leaf can be the name's entry [hand].**  The only value of
  type `α` is `W⟨α♯⟩` (c26 canonical forms, 2690), so reading `α` peels
  a seal, as GTSFImp's store entries do now.  GTSFImp needed a
  semantic leaf, read below the clause's stage, because its `∀`
  clauses instantiate at any type `T`, whose values carry no seal to
  peel (overview, "Semantic leaves").  Under Step 2 every
  instantiation is at a name.
* **Stages [hand for the reason; the F2 interaction not checked].**
  Entries already read their core one stage down after a seal, or by
  `G` at the same stage in `≻` with no right layer; nothing new is
  needed.  The guarded `∀⊑` clause into `★` (`allOnlyG`) bounded its
  leaf one stage down (F2, `notes/logrel-dgg.md`, Section 7) to stop a
  cycle through a semantic leaf at one stage.  With a `syn` leaf the
  cycle is cut by the left seal, as for store names; whether F2's
  failing case (the `•⊑` case at `B = ★`) then goes through is
  **[not checked]**.
* **What survives:** `𝒱≤`, `G≤`, `Gᵇ`, `Gᵇ≤` (stage quantification and
  the guard), entries, `peelL`, `peelR`, `peelW`, `contents`, `Mode`.
  **What goes:** `sem` leaves, `RelΩ`, `leafBelow`, `descBelow`,
  `leafG`, `descG`, `onlyLeaf`, `laterΩ`, `leafBelowS`, `onlyLeafS`,
  `SDesc`, `WFS`, `OnlyS`, `leftTyS`, `rightTyS`, `peelSL`, `peelSR`,
  `∸1-≤′`, and probably `𝒱<`.  **[hand, from `Relation.agda`; which
  lemmas follow is not checked]**


## 2. Which instantiations allocate

Under Step 2's rules (c26 2737-2762), by the head of the instantiated
value **[hand]**:

| instantiation | step | allocates? |
|---|---|---|
| `(ΛX.V) α` | `V[α]`, a value | no |
| `(V⟨να.c⟩) α` | `V⟨c[α]⟩` | only if `c` starts with `ν̅` |
| `(V⟨∀X.c⟩) α` | `V α ⟨c[α]⟩`: `V α` recursively, then the cast | only if `V α` does, or `c` starts with `ν̅` |
| the binder `να:=A. L α⟨B[α♯]⟩` | allocates `α`, by design | the compiled `B[α♯]` has no `ν̅` |

* `να.c` with `c = ν̅γ.d`: c26's narrowing grammar excludes it (a `να`
  body is `i ::= g | να.i`, 3195).  GTSFImp's GenSafe allows it
  (`V⟨gen (inst c)⟩`, `GTSFImp/Rationale.md` 41-53), and so does GTSF.
  So Step 2 must exclude it, by GenSafe or by the normal form.
* `∀X.c` with `c = ν̅γ.i̅`: a widening (3198-3200), produced by the
  cast in the counterexample.  This is the case that allocates.
* A `ν̅` inside a function coercion (`s→t̅`) runs when the function is
  applied, not at instantiation, so it does not matter here.


## 3. The O1 programs, and the replay example

The O1 programs (comparison, Section 3.1; overview, "Replay"):

    G   =  (λg:∀X.X→X. g) (λy:★. y)
    mp  =  (λf:∀X.X→X. (λn:ℕ. f[𝔹] true) (f[ℕ] 3)) G
    lp  =  (λf:★→★.    (λn:★. f true)     (f 3))     G

Both compute `G` to `V = (λy.y)⟨να.α!→α?⟩`.  **[hand]**

    lp:   V ⟨ν̅β. β♯→β♭⟩
          —→           νβ:=★. V β ⟨β♯→β♭⟩
          —→_{β₁:=★}   V β₁ ⟨β₁♯→β₁♭⟩
          —→           W′ = (λy.y) ⟨β₁!→β₁?⟩ ⟨β₁♯→β₁♭⟩      (V⟨να.c⟩) α

    mp:   f[ℕ] allocates α₁ := ℕ;  f[𝔹] allocates α₂ := 𝔹

Worlds the relation needs:

    after the cast       [] / [β₁]
    after f[ℕ]           [α₁] / [β₁],            α₁ ↦ β₁
    after f[𝔹]           [α₁, α₂] / [β₁],        α₁ ↦ β₁, α₂ ↦ β₁

Inside `λy.y` the mp's `3⟨α₁♯⟩⟨α₁!⟩` meets the lp's
`3⟨ℕ!⟩⟨β₁♯⟩⟨β₁!⟩`, and later `true⟨α₂♯⟩⟨α₂!⟩` meets
`true⟨𝔹!⟩⟨β₁♯⟩⟨β₁!⟩`: both `α₁` and `α₂` have partner `β₁`, the
many-to-one partner map GTSFImp already has.

**Replay is not needed here [hand].**  The cast-lemma case uses the
hypothesis "`V` and `V` related at `∀X.X→X ⊑ ∀X.X→X`" at the mp's name
and `β₁`, as in GTSFImp, but now the re-run of `V β₁` allocates
nothing:

| run of `V β₁` | lp store | allocates | result | partner |
|---|---|---|---|---|
| the program's, at the cast | `[β₁]` | nothing | `(λy.y)⟨β₁!→β₁?⟩` | — |
| for `f[ℕ]`, from `[α₁] / [β₁]` | `[β₁]` | nothing | the same | `α₁ ↦ β₁` |
| for `f[𝔹]`, from `[α₁,α₂] / [β₁]` | `[β₁]` | nothing | the same | `α₂ ↦ β₁` |

By determinism every re-run arrives at the program's own value, from
any world, so the clause's result can be used in the program's world.
The variant where the mp holds `g = f[ℕ]` while `f[𝔹]` runs and the lp
holds `W′` twice changes nothing: both calls of the lp use the one
`W′`, and the world above relates it to both mp results.  In GTSFImp
the lp's run allocated `β₂ := β₁` inside the instantiation, which is
what forced replay; that allocation is gone.


## 4. Applying at the newest name

GTSF's run-time application `V •` means "`V` applied to the newest
name" (de Bruijn index 0), and renaming leaves it alone
(`GTSF/NuTerms.agda` 115: `renameᵗᵐ ρ (M •) = renameᵗᵐ ρ M •`), so a
`•` term changes meaning when the world grows.  GTSF keeps it sound by
allowing a `•` only right after the allocation (`RuntimeOK`,
`⊢•` at a store whose head is the new name).  **[hand]**

The relation needs more:

* **The cast lemma** in Section 3 uses `V β₁` in the world `[α₁, α₂] /
  [β₁]`.  There `β₁` happens to be the lp's newest name, but in the
  counterexample's world `[…] / [β₁, β₂]` it is not, and in general the
  lp may allocate elsewhere between its cast and the mp's
  instantiation.  **[hand]**
* **Monotonicity:** a related pair containing `V α` must stay related
  in every future world, where `α` is no longer newest.  **[hand]**

c26's own form handles both: `Γ ⊢ V : ∀X.B` gives `Γ, α:=A ⊢ V α :
B[α]` (2667-2669), and weakening (2677) keeps it typed as names are
added after `α`.  So `V α` is typed whenever `α` is newer than every
name in `V`.  The `∀` clauses only instantiate at names new in `w′`,
and `Vl′`, `Vr′` live in `w`, so the condition holds there, and
extension preserves it.  The left-only clause needs nothing more: the
lp does not instantiate.  **[hand]**

Recommendation: Step 2 uses `V α`, with `α` a store name and the side
condition "`α` is newer than every name in `V`", in place of `•`.
Whether GTSF's preservation proof carries over with this change is
**[not checked]**; the mode discipline is what makes opening at a
store name safe, and it does not depend on the name being the newest.


## 5. Fundamental lemma and cast lemma

* **`Λ⊑Λ` [hand, sketch].**  For new `α ↦ β` in `w′`,
  `(ΛX.V) α —→ V[α]` and `(ΛX.V′) β —→ V′[β]`, one pure step each;
  the induction hypothesis for the bodies at `δ′, X⊑Y ↦ (α, β, syn α)`
  gives the result after anti-reduction.  The hypothesis must hold for
  every interpretation, including one sending `X` to a name; GTSFImp's
  already does (it holds for all `δ`).
* **`Λ⊑` (left-only) [hand, sketch].**  The same with the lp not
  moving and `α` left-only.
* **`•⊑•` [hand, sketch].**  Both sides compile `L[A]` to binders
  `να:=A. L α ⟨B[α♯]⟩` and `να:=A′. L′ α ⟨B′[α♯]⟩`.  By the bind
  lemma, `L` and `L′` run to related values; both binders then
  allocate, the proof chooses the new names' entry (core: the
  precision between `A` and `A′`) and partner, and the `∀⊑∀` clause
  gives the instantiations.  The coercions `B[α♯]`, `B′[β♯]` are the
  cast lemma's seal rows (Step 1), which replace GTSFImp's conversion
  lemmas.
* **`•⊑` [hand, sketch; F2 not checked].**  Only the mp allocates;
  `α` is left-only and its entry's core is the precision between `A`
  and `★`, as GTSFImp's `OnlyS` codes require now.
* **The cast-lemma rows that needed replay (case 6: lp `ν̅` against mp
  `∀X` or `να`) [hand].**  They go through without replay exactly when
  the re-run of the lp's instantiation allocates nothing (Section 3),
  and fail as in GTSFImp otherwise (the counterexample).


## 6. Attempts to break the hypothesis

1. **A `∀X` cross over a widening that starts with `ν̅`**: breaks it
   (the counterexample above).  **[hand]**
2. **`να` over `ν̅`**, `V⟨να.ν̅γ.d⟩`: instantiating it allocates `γ`.
   Allowed by GTSFImp's GenSafe and by GTSF, excluded by c26's
   narrowing grammar; breaks it unless excluded.  **[hand]**
3. **Nested crosses** `∀X.∀Z.ν̅γ.i̅`: the same as 1, one level down.
   **[hand]**
4. **Two mp names, one lp name** (O1's second half): fine, the partner
   map is many-to-one (Section 3).  **[hand]**
5. **A `ν̅` inside a function coercion**: runs at application, not at
   instantiation; no effect.  **[hand]**

Fixes, smallest first:

* **A. Allocate a `ν̅` under a `∀X` cross once, at the cast.**  When
  `∀X.ν̅γ.i̅` meets a value, allocate `γ := ★` then, and share it across
  all later instantiations of `X`:

      V ⟨∀X. ν̅γ. i̅⟩  —→  νγ:=★. V ⟨∀X. (@γ ; i̅)⟩

  where `@γ : ∀Y.B ⇒ B[γ]` is a new coercion, type application at the
  name `γ`.  In the counterexample the lp then allocates `β₂` when `d̅`
  meets `U` (before the cast to `★→★→★`), and every re-run of `W β₁`
  allocates nothing.  The lp shares one seal across instantiations of
  `X`, which the many-to-one partner map already supports (O1 shares
  `β₁` the same way).  Costs: a departure from c26 and a new coercion
  form; that sharing is unobservable, the coercion typing of `@γ`, and
  the hoisting through nested crosses are **[not checked]**.  Rule 2
  is excluded separately, by GenSafe forbidding `ν̅` at the head of a
  `να` body (c26's grammar already does).
* **B. Keep replay for these cases.**  The reserved scope (`Prefix`,
  `Steps`, `Grows`) and `Replay.agda` stay; only the semantic leaves
  and codes go (Section 1 does not depend on replay).  **[hand]**
* **C. A lemma that merges two lp names**: relate the mp to `W₃` and
  rename `β₃` to `β₂` (both bound to `★`).  This is close to c26's
  `split` rule.  Merging can turn an lp blame (`β₃!` against `β₂?`)
  into success, which is the safe direction for the lp but needs the
  relation to be closed under it.  **[not checked]**

Restricting precision so that `∀X.∀Y.B ⊑ ∀X.A` with `Y` dynamized is
not derivable would also remove the case, but it changes which source
programs are related; not recommended.


## 7. What changes in the plan

* Step 2's main hypothesis is false as stated.  The plan should say:
  "re-running allocates nothing, provided no instantiation reaches a
  `ν̅`", and choose fix A or B before Step 2 starts.
* Independently of replay, Step 2 should still remove the semantic
  leaves and the codes of the `∀` clauses (Section 1): that part of
  the payoff stands.
* Step 2 uses c26's `V α` (with "`α` newer than every name in `V`"),
  not GTSF's `•` (Section 4).  This is also closer to c26's notation.
* GenSafe in Step 1 must forbid `ν̅` at the head of a `να` body.
* Step 1's choice of normal form matters here: with c26's grammar,
  `ν̅` reaches an instantiation only through a `∀X` cross in a
  widening, which is the one case fix A addresses.
