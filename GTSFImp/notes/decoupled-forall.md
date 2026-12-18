# Decoupling the two instantiation moments of the `∀` clauses

A paper probe of one proposed fix for the rows `∀instOnly` and
`genInstPair` into `∀⊑∀` (`notes/logrel-dgg.md`, Section 7, "blocked by
the replay").  Nothing here is mechanized; no definition was changed.

**Verdict: reject.**  The decoupled clause is the notes' option (F)
("right first") made precise, and it fails for the same reason: chains.
The blocked example is itself a chain (left-only outer binder, paired
inner binder), so the decoupled clause does not unblock it.  The rows
look provable *without changing any definition*, by a different proof
route inside design (W): take the target clause's right step first, then
replay only the cast-time run, with an ad hoc value relation
(Section 6).

## 1. The blocked example, as a trace

Casts and derivations (from `logrel-dgg.md`):

    left   ∀ᶜ (inst (id X ↦ W!))      : ∀X.∀W.X→W ∼ ∀X.X→★
    right  inst (gen ((Z!) ↦ (Y!)))   : ∀Y.★→Y   ∼ ∀Z.Z→★
    source ∀⊑ (∀⊑∀ (⇒⊑⇒ X⊑★ W⊑Y))     X left-only, W paired with Y
    target ∀⊑∀ (⇒⊑⇒ X⊑Z ★⊑★)          X paired with Z

For a concrete right value take a `gen` proxy (a `Λ`-bound variable
cannot be projected, so `Λ ƛ y. y⟨？Y⟩` is not a term):

    Vr = (ƛ y. y) ⟨gen (id ★ ↦ ？Y)⟩   : ∀Y.★→Y

Right, at the cast (world w, right store `[]`):

    Vr ⟨inst c′⟩
      —[bind ★]→     α′    (⇑Vr ⦂∀ [＇α′]) ↑〖α′,★〗 ⟨c′[★/0]⟩     = Mr₁
      —[bind ＇α′]→  β′    the `gen` of Vr instantiated at α′
      →* U = P₁ ⟨gen c″⟩   (P₁ a reveal proxy; U a value)

Later the program allocates γ′ := ℕ.  Right store `[α′ β′ γ′]`.

Target pair clause at w′, descriptor `c = sdesc [] [rseal γ′] (ι⊑ι)`,
so T = ℕ, T₀ = ＇γ′:

    right  U ⦂∀ [＇γ′]  —[bind ＇γ′]→ δ′   ⇑P₁ ⟨c″⟩ ↑〖δ′, γ′ ↑ Z→★〗
    left   (Vl ⟨∀ᶜ cl⟩) ⦂∀ [ℕ] → (Vl ⦂∀ [ℕ]) ⟨inst (id ℕ ↦ W!)⟩
           → … allocates α := ★ for W, runs (Q ⦂∀ [＇α]) …

What relates the left's inner function to P₁ is the source hypothesis:
its left-only clause for X, then its pair clause for W against Y at
`(＇α , ＇α′)`.  Two facts fix where that has to be read:

* **The X descriptor names δ′.**  Inside the target, P₁ receives at X's
  positions `(v ↓ seal δ′) ⟨δ′!⟩` (the `gen`'s conceal, then `Z!`).  So
  the source's X descriptor is case 7's
  `c_src = sdesc [] [rtag δ′ , rseal δ′] (ι⊑ι)`, which needs δ′ in the
  world's scope.  δ′ is allocated by the target clause's own `β-gen`.
* **The W/Y clause must run the right from store `[α′]`,** so that
  `Vr ⦂∀ [＇α′]` allocates β′ (the variable P₁ names), not a new one.

## 2. The decoupled clause, precisely

For `allPair` (the dead clause the same way), at world w
and stage n:

    ∀ wr ⊒ w, n′ ≤ n, T₀ : Ty (storeR wr) (and the annotation's preimage B₀):
      d = ≻:  the right `Vr ⦂∀ B₀ [T₀]`, run from wr,
              * runs out within n′, or
              * for every wl ⊒ wr and c, the left blames, or
              * reaches U in k ≤ n′ steps, arriving at a_r (right-only
                arrival), and for every wl ⊒ a_r and well-formed c at wl
                with rightTyS c the image of T₀:
                  ℰᵍ ≻ (n′ − k) wl (body at the relation of c)
                     (Vl ⦂∀ [leftTyS c]) U
      d = ≺:  the same with the right's run uncounted, plus: if the left
              (from some wl ⊒ wr) reaches a value within n′ then the
              right's run reaches a value.

* `wl ⊒ a_r` is forced: if wl were only a future of wr, its right store
  could have allocated γ′ where the early run puts β′, and the two end
  worlds would have no common future without a merge.
* The descriptor is chosen at wl, the right type at wr (Rule 1 holds:
  T₀ is in an older store than anything the run allocates).
* The extra `≺` conjunct is needed.  Example (`Case6Probe`): left
  `Λ ƛ x`, right `$ 0`, at `∀X.X→★ ⊑ ∀X.X→★`.  Without the conjunct the
  clause is vacuous when the right's run is stuck, so the pair is
  related at every stage, and `•⊑•` would relate `(Λ ƛ x) [ℕ]` (a value)
  with `$ 0 [ℕ]` (stuck).  The conjunct quantifies over wl ⊒ wr while the
  comparison needs wl ⊒ a_r; the fundamental lemma can discharge it only
  from typing, which `𝒱` does not carry.

`allOnly` and `allOnlyG` have no right instantiation; decoupling does not
change them.

## 3. Q1: the blocked example under the decoupled clause

It does not go through.

* The source's outer binder is left-only, so the hypothesis's pair clause
  for W/Y is reached only inside its `allOnly` clause, at a world w_x
  whose scope contains δ′ (the descriptor `c_src`, Section 1).  δ′ comes
  after β′ and γ′.
* The decoupled inner clause quantifies over wr ⊒ w_x.  Every such wr
  has β′ and γ′ in its right store.  `Vr ⦂∀ [＇α′]` run from wr
  allocates a new variable β″ (index 4), and P₁ names β′.
* Renaming β″ to β′ merges two variables; `StoreRen` and `_⊒_` are
  order-preserving embeddings and cannot do it.
* A w_x whose left and scope are "now" but whose right store is `[α′]`
  is exactly a replay world.  So decoupling does not remove the replay
  from this example.

## 4. Q2: case 6 without the replay

Only when the right's continuation after the instantiation allocates
nothing.

* **Goes through:** left `∀ᶜ (id X ↦ id ★)`, right `inst (？X ↦ id ★)`,
  `∀X.X→★ ⊑ ∀X.X→★` to `∀X.X→★ ⊑ ★→★`.  Read the hypothesis's decoupled
  clause at wr = w₁ (right store `[α′]`, T₀ = ＇α′) and wl = the target
  clause's world w′ (w′ ⊒ a_r holds: the program's later allocations come
  after the cast's run).  The right's run is the cast-time run, by
  determinism.  The continuation `↑〖α′,★〗 ⟨(？X ↦ id ★)[★]⟩` allocates
  nothing, so its cast-time run, renamed into w′, is still a run (a new
  lemma: renaming preserves non-allocating runs; the notes record that
  world monotonicity of runs is not available).
* **Fails, a chain:** left `∀ᶜ (∀ᶜ (id X ↦ id V ↦ id ★))`, right
  `inst (inst (？Y ↦ ？U ↦ id ★))`, from
  `∀X.∀V.X→V→★ ⊑ ∀Y.∀U.Y→U→★` (both paired) to `… ⊑ ★→★→★` (both
  left-only).  At the cast the right allocates α₁′, then (inner `inst`)
  α₂′.  The left instantiates X at w′ and V at w″ ⊒ w′.  The outer
  decoupled clause at (w₁, w′) gives `Q₁ ~ P₀` at a world after w′.  The
  inner case 6 then needs the inner clause of `Q₁ ~ P₀` with the right at
  α₂′'s cast-time world, which is older than that world.  This is the
  notes' objection to (F).

So `Replay.agda`, `ℰ-stepReplay`, `lowOnly`, `RStage`, `AllocB`,
`rstage-<`, the replay parts of `Case6`, `CaseBAllInst` and `CaseGen`,
and the reserved scope in `LR.World` (`Prefix`, `Step1`, `Steps`, `Coh`,
`Grows`) all stay.  Had they gone, that was roughly 1000 lines.

## 5. Q3: establishing the clause (the crux)

**Bare `Λ` does allocate.**  `β-Λ : (Λ V) ⦂∀ B [A] —→[ bind A ] V ↑
〖0 , ⇑A ↑ B〗` (`Reduction.agda`).  So the early run from wr and a late
run from wl give different names, even for a bare `Λ`.

* **`Λ⊑Λ`.**  The fundamental lemma's body hypothesis holds at every
  world, so it holds with Y ↦ β′ (allocated early, from wr) and X ↦ β
  (allocated late, from wl).  The gap is the conversion lemma:
  `ConvI-newP` takes one base world w for the old relations and the clause
  relation `Lt`, and asks β′ to be new for it (`∀ Y → ρs Y ≢ β′`).  The
  decoupled clause puts `Lt` at wl, where β′ already exists.  A variant
  with two base worlds is needed: old relations at the clause's world (β′ is
  new there), `Lt` at wl (only later conversions, from the oracle).  No
  counterexample found.  Example of a descriptor that names β′, now
  allowed: right type T₀ = ★,
  `c = sdesc [] [rtag β′ , rseal β′] (ι⊑ι)`.  With `Λ ƛ x. x` against
  `Λ ƛ y. y`, the argument `(3 ↓ seal β′ ℕ) ⟨β′!⟩` is concealed at β′
  (representation ★), returned, and unsealed again: the identity, still
  related.  Code under `Λ` cannot cast `★` to Y, so it cannot tell.
* **Right value behind allocating casts.**  Example: both sides
  `∀ᶜ (inst (id X ↦ W!))` on equal values, at `∀⊑∀ (∀⊑∀ …)` to
  `∀⊑∀ …`.  In the decoupled goal the right's whole run (`β-∀`, the inner
  instantiation, the `inst`'s allocation α₂′) happens from wr; the left's
  `inst` allocates α₂ from wl.  `caseAllPair` reads the hypothesis's
  outer decoupled clause at (wr, wl) and gets `Q ~ P` after wl; the inner
  `caseInstInst` then needs the inner clause with the right at α₂′'s
  world, older than that.  This is the chain again: the producer cannot
  re-establish the decoupled clause without a replay.
* **Renaming does not make "ran at wr" equal "ran at wl".**  The early
  run gives store `[… β′ γ′]` (γ′ the program's later allocation), the
  late run `[… γ′ β″]`.  The map β′ ↦ β″, γ′ ↦ γ′ is not
  order-preserving.  `StoreRen`, `_⊒_` and `Grows` (Gap G1, `NoGrowth`)
  admit only order-preserving maps that grow at the new end.  Invariance
  under permutations of the right store would be a new lemma over the
  whole relation, and it conflicts with `Grows`.
* **Observably different early run:** the timing probe's `G` (Section 7,
  O1): `f = G` is instantiated once on the right (β′), twice on the left
  (σ₁, σ₂), and both left tags must name β′.  A late right run per left
  instantiation describes two different right values.  The decoupled
  clause handles this one (both left instantiations compare against the
  same early run).  This is (F)'s success case.

## 6. The proof route that does unblock the example (no definition change)

The notes' route replayed the right up to U and then needed `U ⦂∀ [＇γ′]`
at the replay world, where γ′ is reserved.  Instead:

1. At the target clause's world w′, the right takes its `β-gen` first
   (allocates δ′; counted in `≻`): world W\*.
2. The left takes `β-∀`.
3. Form the replay world `wR = replayW W* (store [α′])`; reserved: β′,
   γ′, δ′.  It is a future of w, and its scope has δ′, so `c_src` is a
   descriptor there.
4. At wR relate the left's `(Vl ⦂∀ [ℕ]) ⟨inst cl[ℕ]⟩` with Mr₁ at an
   *ad hoc* `VRel` (`ℰᵍ` takes any): "the left value is `Q″ ⟨body⟩`, the
   right value is `P₁ ⟨gen c″⟩`, and `𝒱ᵀ` at `X→★ ⊑ ★→★` (X left-only,
   relation `c_src`) relates Q″ and P₁".  Proof: the source's `allOnly` at
   `c_src`; the left's `inst` allocates α; the source's pair clause at
   `sdesc [α] [rseal α′] (★⊑★)` (right type ＇α′, in the store); the pair
   reveal of α and α′ as ★, with α′ made new by the replay world over
   `[]`, as `revealK` does in case 6; the frames `⟨body⟩` and `⟨gen c″⟩`
   give values.
5. `ℰ-replay≻` / `ℰ-replay≺` are already generic in the `VRel` (their
   `mv` argument): they move this to W\* against U, renamed.  `mv` is
   `𝒱-release` on the `𝒱` component.
6. At W\* the right term is `⇑P₁ ⟨c″⟩ ↑〖δ′ …〗`.  Since U and P₁ are
   values, swap the right value (a small `ℰᵍ` lemma), then case 7's
   `Main` core: a bind around the right's reveal of δ′, and the induction
   hypothesis at `id X ↦ id ★` against `Z! ↦ id ★` from
   `X→★ ⊑ ★→★` (`gonly`) to `X→★ ⊑ Z→★`.

`genInstPair` has the same shape, one clause deeper: the replay is formed
where the left finally instantiates W (inside the target's `allOnly`
body), after the right's `β-gen`.

Still to check: the relation bounds in `≻` (the replay is read at stage
`k₀ + n′ − 1`; lower X's left-only relation to the clause's bound as
`lowB`/`lowOnly` do), and an `ℰᵍ` bind at an ad hoc `VRel` (`ℰ-bind₂` is
stated at derivations).

## 7. Q4: monotonicity, steps, other clauses

* Monotone in the world: the clause at w′ ⊒ w quantifies over a subset of
  the futures of w.  Downward closed: n′ ≤ n, as now.
* `≻` steps: the clause pays for the early run (body at n′ − k).  A
  caller pays it the way case 6 pays the replay now (`RStage r≻`:
  hypothesis at `k₀ + n′ ≤ n`).  The pair relation stays R2 (same stage,
  below the clause's n′); the stages in (n′ − k, n′) are never read.
* `≺`: the extra conjunct of Section 2, which needs typing of the right.
* Conversions (`ConvLemma`, `ConvMain`, `ConvRight`) and the oracle
  (`ConvClose`): each `∀` case converts a clause; with the right's
  converted variable older than the clause relation's world, all need the
  two-base-world newness of Section 5.

## 8. Q5: scope

* **Decoupled clause:** `LR/Relation.agda` (`allPair`, `allDead`),
  then every file that reads them: `Monotone`, `InterpProps`,
  `SubstLemma`, `ConvLemma`, `ConvMain`, `ConvRight`, `ConvClose`,
  `ConvLambda`, `IdentityCast`, `IdentityCastR`, `StarAgree`, `CaseAll`,
  `CaseLAll`, `CaseGenGen`, `CaseInstInst`, `Case6`, `Case7`, `CaseBInj`,
  `CaseBInst`, `CaseBProj`, `CaseBRows`, `CastCases3`, `CastCases4`,
  `CaseRTransfer` (24 files).  Nothing from the replay can be deleted
  (chains), and the blocked rows stay blocked.
* **Section 6's route:** no definition changes.  New: one `ℰᵍ` lemma
  (swap a right value), an `ℰᵍ` bind at an ad hoc `VRel`, and the two
  rows assembled from case 6's replay setup and case 7's `Main`, which
  must take its inner hypothesis as a parameter (as `MainO` already
  does).
* **Narrowing the cast lemma** to casts elaboration produces: a second
  agent is checking whether elaboration produces these casts.  If it
  does not, the rows can be dropped.  Otherwise Section 6 is the cheaper
  fix.
* **Out-of-order reservation in worlds:** not needed if Section 6
  holds; it would undo `Grows` (Gap G1).
