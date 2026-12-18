# Closing the right's `inst` first: `∀instOnly` and `genInstPair`

The proof of the two rows that were the open fields of `Rows`
(`proof/LR/CastInduction.agda`); `Rows` is gone and `castLemma` has
no hypotheses.
Examples are compiled programs in `proof/LR/CaseBAllPairProbe.agda`
(p5, p6, p7) and `proof/LR/ReachProbe.agda` (p3, p4).

**Verdict: proved in Agda, without changing any definition**
(`proof/LR/CaseBClose.agda`, `CaseBV6.agda`, `CaseBUnwrap.agda`).  It is simpler than "outer replay at the X-clause": both
rows become one lemma, which closes the right's `inst` at `★`, and then
the induction hypothesis handles the closed right cast.  The replays sit
inside one value-level lemma (V6, below).

## 1. The two lemmas

**V6 (value-level case 6).**  This is the inside of case 6, stated about
values.

* Data:
  * a world w₂ (the right store at the `inst`'s first step);
  * q : Φ ⊢ C ⊑ `∀ C′, with zero ∈ C′ and C′ not a variable;
  * a left value Q and a typed right value V;
  * δ, a good interpretation at w₂, and σ, the right variables' store
    types, with `PreB w₂ (δr δ) σ (`∀ C′)` and `FreshR` for δ's paired
    relations (as `CastHyp.freshRS` gives).
* The right's run:
  * `V ⟨inst c⟩ —[bind ★]→ Ir ⟨…⟩`, where
    `Ir = (⇑V ⦂∀ A₀ [＇0]) ↑ 〖0, ★ ↑ A₀〗`, in w₁ = `worldR w₂ ★`;
  * a run `Ir —→^K₀ P` from w₁'s store, with P a value (P does not
    depend on c);
  * `st` is that run's steps, and a = `arrW w₁ st`.
* Statement:
  * if `𝒱 d N q w₂ δ Q V` (in `≻`: N ≥ 1 + K₀ + m; in `≺`: N ≥ m)
  * then `𝒱 d m (closeQ q) a (δ ↑ arrE) Q P`.
* `closeQ : Φ ⊢ C ⊑ `∀ C′ → Φ ⊢ C ⊑ C′ [★]ᵗ` closes the right binder
  at `★`.  Its paired left partner becomes left-only (`pairStarᵖ`), and
  leading left-only binders are kept:
  * `closeQ (∀⊑∀ q′) = ∀⊑ nv z (pairStarᵖ q′)`, where nv and z follow
    from C′'s;
  * `closeQ (∀⊑ nv z q′) = ∀⊑ nv z (closeQ q′)`;
  * `bot-elim` is impossible, since zero ∈ C′.
* Measure: structural on q.
  * The `∀⊑` case recurses on q′.
  * The `∀⊑∀` case is the base, and it does not recurse.

**rightInstClose (both rows).**

* Data:
  * a left cast L whose application to a value is a value (`∀ᶜ c₁` or
    `gen c`);
  * a right `inst c₁′`;
  * any source q : Φs ⊢ C ⊑ `∀ C₁′ and any target r.
* Statement: from the induction hypothesis at (L, c₁′ [★/0]ᶜ), conclude
  `CaseAt L (inst c₁′) q r`.
* Measure: `castSize L + castSize (c₁′ [★/0]ᶜ) < castSize L +
  castSize (inst c₁′)` (`castSize-close-≤`).  Eagerness is kept by
  `eager-close`.
* Proof:
  1. The right's `bind ★` is counted in `≻` (`antiR₁⁺`, `AllocB`).
  2. Its run `Ir ⟨↑ᶜ c★⟩ —→^K₀ P ⟨G⟩` is lifted through the cast frame
     (`ℰ-anti`).
  3. At a = `arrW w₁ st`, apply the induction hypothesis to the source
     `closeQ q`, whose hypothesis is V6, and the target r.  It is fed
     `CastHyp` h at a, whose right cast is G up to `≅ᶜ`
     (`CastR.castR`).
* Uses:
  * `∀instOnly` is `L = ∀ᶜ c₁` with `q = ∀⊑ Cnv z q₁`.
  * `genInstPair` is `L = gen c` with q = p.

## 2. V6, case by case

**`∀⊑∀ q′` (W paired with Y).**  The clause comes at e : w_W ⊒ a, with
stage n′ ≤ m and an `OnlyS` descriptor c_w.  This is case 6's
`AtReplay.inner`, with V6's data in place of `CastHyp`.

* Replay world: wR over w₁'s store `[… α′]`.
* The hypothesis's pair clause at `cP = c_w + rseal α′`, with T₀ = `＇α′`
  (`clauseP`).
* The reveal of α′ as `★`: `RConvI-newR` at E₁ : wR ⊒ W₀, where W₀ is the
  replay over w₂'s store (`revealK`).
* The step from X paired at `★` to X left-only (`starOnly`).
* `ℰ-replay≻ᵛ`/`≺ᵛ` against `Ir`, which runs to the value P.
* The relation bound is read back by `lowB`.

**`∀⊑ nv z q′` (W left-only, a binder the right lacks).**  The clause
comes at e : w_W ⊒ a, with stage n′ and descriptor c_w.

* Replay world: wW over w₂'s store, before α′.
  * The left-only clause must be read before α′ exists.
  * The relation of its result to V is then at a world whose store has
    no α′.
  * That is what the inner `∀⊑∀` case needs, because it reveals α′ as
    new.
* In wW, relate `Q ⦂∀ [T]` with the replayed term
  `M₀ = (V ↑ ∀↑〖0, ★ ↑ A₀〗) ⦂∀ B [★]`, at the relation `ℰᵘ`: the right
  reaches `P′ ↑ c`, and P′ is related at `closeQ q′`.
  * M₀'s first step (`β-reveal-∀`) allocates α′ := ★ and continues as
    `Ir V A₀`, under one more reveal.  So M₀ runs to `P ↑ c`, whatever
    the real cast is.  The real cast may close to another `inst` (a
    chain), so it cannot be used here.
* Proof in wW (`Only.AtClause`):
  1. Apply the hypothesis's left-only clause at (wW, c_w).
  2. The left runs to Q′ while V waits (`ℰ-thenR`, by cases on the
     clause).  The arrival w₃ has wW's store, so the right term there
     is M₀ itself.
  3. At w₃ the right takes `β-reveal-∀` (`antiR₁⁺ᵘ`) and then the same
     run of `Ir V A₀` (`ℰᵘ-runR`).
  4. The induction hypothesis (V6 at q′, at w₃) gives
     `𝒱 (closeQ q′) Q′ P`.
* Back to the real world:
  * `ReplayU` (`ℰ-replay≻`/`≺` at `ℰᵘ`) brings this to w_W against
    `ρ P`.  Determinism identifies the run, and `mv` is `𝒱-release`.
  * The relation bound is read back by `lowOnly`.

## 3. Runs against the probes (worlds and stages, in `≻`)

**p5** (`CaseBAllPairProbe.Programs`)

* Casts:
  * left `∀ᶜ (∀ᶜ (id X ↦ (id W ↦ id W)))` on `∀X.∀W.X→W→W`;
  * right `inst (gen ((Z!) ↦ (？Y ↦ Y!)))` on `∀Y.★→Y→Y`.
* Derivations: source `∀⊑ (∀⊑∀ …)` (X only, W↔Y); target
  `∀⊑∀ (∀⊑ …)` (X↔Z, W only).
* Cast world w has right store `[]`, at hypothesis stage n.
* Run (`rightInstClose`):
  1. `bind ★` creates α′, giving w₁ (store `[α′]`); 1 step, counted.
  2. `Ir`: `Vr ⦂∀ [＇α′]` is a `gen` proxy and allocates β′ (store
     `[α′ β′]`).  It reaches the value P in K₀ steps, arriving at a
     with stage m = n − 1 − K₀.
  3. The closed right cast is `gen ((Z!) ↦ (id ★ ↦ ★-tag…))` (Y := ★).
     The source becomes `closeQ (∀⊑ …) = ∀⊑ (∀⊑ …)`, with X and W both
     left-only.  The induction hypothesis at (`∀ᶜ c₁`, closed `gen`)
     dispatches to case 7 (`Main`) at a, on the values Vl and P.
* Case 7's X-clause at w′ ⊒ a, when the program has allocated γ′:
  * store `[α′ β′ γ′]`, T₀ = `＇γ′`, stage n′ ≤ m;
  * the right takes `β-gen`, creating δ′, giving W* with store
    `[α′ β′ γ′ δ′]`;
  * the left takes `β-∀`;
  * `clauseH` reads the source's X-only clause at c_src, which names δ′
    (= the obsolete note's steps 1–2).
* That clause comes from V6's `∀⊑` case, which is step 3 of the obsolete
  note:
  * replay world over `[]` at W*, with α′, β′, γ′, δ′ reserved;
  * the hypothesis's X-clause is read at stage 1 + K₀ + s ≤ n;
  * the left `Vl ⦂∀ [T]` runs to Q;
  * the right `M₀` replays `bind ★` (α′), then `Ir` (β′), and reaches
    `P ⟨G₀⟩`;
  * the inner V6 call at q′ = `∀⊑∀` (W↔Y) holds at a store `[]` world.
* W-clauses later (left-only at `∀W.X→W→W ⊑ Z→★→★`, at w_W with store
  `[α′ β′ γ′ δ′ …]`):
  * replay over `[α′]`;
  * the pair clause of Q~Vr at `＇α′` (`Vr ⦂∀ [＇α′]` takes β′, the
    oldest reserved variable);
  * reveal α′ against W₀ over `[]`.
* This is the obligation that failed in the earlier report.  It now
  holds because Q~Vr is established in a world whose store is `[]`.

**p3**

* Same right cast and source as p5; the left body is `inst …`.
* V6 is identical.
* Inside case 7, the induction hypothesis at the bodies dispatches to
  `caseInstOnly`.  That reads the W-only clause, which V6 provides.

**p4** (`genInstPair`)

* Left `gen (∀ᶜ ((X!) ↦ (id W ↦ id W)))`, source `∀⊑∀`.
* V6 is the `∀⊑∀` base case with Q = Vl.
* The induction hypothesis at (`gen c`, closed `gen`) is case 1
  (`caseGenGen`).

**(b) chains, p6**

* Right `inst (inst (gen ((Z!) ↦ (？Y₁ ↦ Y₂!))))`.
* Source `∀⊑ (∀⊑∀ (∀⊑∀ …))`.
* Compiled and checked in Agda; both programs blame at run time, as p1
  does.
* After one `rightInstClose`, the closed right cast is
  `inst (gen …)`, and the source is `∀⊑ (∀⊑ (∀⊑∀ …))`.
* The induction hypothesis lands in `∀instOnly` again (smaller size), at
  arrival a₁ with Vr := P₁.
* So chains need no special handling: the recursion is the cast lemma's.

**(c) extra left-only binders, p7**

* Source `∀⊑ (∀⊑ (∀⊑∀ …))`: X and V left-only, W↔Y.
* Right `inst (gen ((Z!) ↦ (id ★ ↦ Y!)))`; checked in Agda.
* V6 handles these binders by its `∀⊑` case: two replays over the
  pre-`bind` store, then the `∀⊑∀` base case.

**(a) a `∀ᶜ` body under the right's `inst`**

* It is impossible, and rightInstClose needs no new lemma for it.
* After closing, the induction hypothesis meets:
  * left `∀ᶜ` against right `∀ᶜ`, from `∀⊑` to `∀⊑∀` (`crossOP`);
  * or, for `genInstPair`, `gen` against `∀ᶜ` into `∀⊑∀`
    (`genAllPairR`).
* Both are already proved impossible by positions.
* Direct reason: X sits at π in the left source; the target pairs X
  with the `∀ᶜ`'s binder Z, so Z sits at π in the right source (`keep←`);
  and X left-only puts `★` above π there (`only⊑`).

## 4. Where the pieces are

* `closeQ`, `irRun`, the statement `V6`, and `RightInst`:
  `proof/LR/CaseBClose.agda`.
* V6: `proof/LR/CaseBV6.agda`.
  * `Pair` / `pairV6` is the pair case, from case 6's `inner`, generic
    in δ, σ and `FreshR`.
  * `Only` / `onlyClause` is the left-only case.
  * `v6q` does the recursion on q.
* `ℰᵘ` and its lemmas: `proof/LR/CaseBUnwrap.agda`.
* The rows: `∀instOnly` and `genInstPair` in `CastInduction.agda`.
* Case 7's `Main` needed no change; the induction hypothesis reaches it
  through `step∀`.
