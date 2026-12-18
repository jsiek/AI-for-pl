# Step 2: ν and instantiation, as in GTSF (design)

Step 2 of [plan.md](plan.md).  Notation as in the plan (c26's).  When
the step is done, the lasting content moves into
[overview.md](overview.md).


## Status

F3 is closed by option Q of [step2-q-check.md](step2-q-check.md)
(decided 2026-12-18): the cast lemma is proved for every row, and
`dynamic-gradual-guarantee` takes no premise.  The three stages below
record what each added.

Q's first stage: the definitions and every coverage clause.

* Added: `Corr`'s `rvar` and `link`, the memberships `↔-rvar`,
  `↔-link-here`, `↔-link`, `only-rvar`, `only-link`, `orph-rvar`,
  `orph-link` and `_∋_rv`, the rule `∀⊑ᴸ`, the relation clause
  `allLink` (with `NewLink`, `leftW`), and their clauses in
  `InterpProps`, `Monotone`, `PrecisionSubst`, `SubstLemma`.
* `⊑-unique` is proved by positions (no `forget`).
* The link shapes of the left cast alone other than both bodies
  linked (`LinkLL.linkLL`) of the left cast alone are refuted by
  positions (`CaseLAllShapes`: `crossPLL`, `crossLPL`, `crossOLL`,
  `crossLOL`, `instLinkL`, `genLinkL`).
* Relation size (by `metrics_nu.py`): 615 code lines and 172
  definitions (main: 601 and 166; Q's estimate: about 600 and 168);
  unchanged by stages 2 and 3.

Q's second stage (case 6 as lemma L plus a link row) is done:
* `CastHyp` has a field `rvN`: every `rvar` Y reads as a right store
  name that the right's casts seal (mode `X♯`).
* `proof/LR/LemmaL.agda`: `Path`, `linkAt`, and L at `here`
  (`Here.L-here`).  `proof/LR/RightInst.agda`: the row `rightInst`
  (any left cast against a right `ν̅`, source `∀⊑∀`), which is case 6
  now.  `proof/LR/LinkToOnly.agda` (with `VarILink.agda`): the rows
  `linkToOnly↦`, `linkToOnly∀`.
* `Case6Ob` is deleted.

Q's third stage is done: `F3Rows` is deleted and `castLemma :
CastLemma`, `fundamental`, `dgg` and `dynamic-gradual-guarantee` take
no premise (statements and charters as before F3);
`GradualGuaranteeExamples` is not parameterized.
* L is proved for every `Path` (`LemmaL.L`; the prefix cases
  `under-only`, `under-link` read the hypothesis's clause at a replay
  world and recurse).  `RightInst.rightInstRow` is every row against a
  right `ν̅`, whatever the left cast and the source: case 6, the old
  F3 rows `∀instOnly` and `genInstPair`, `∀instOnlyO`, `caseGenInstO`,
  and the link rows against `inst`.
* The link rows are proved (`LinkRows.linkRows`, `LinkLL.linkLL`,
  `linkToLink`, `LinkRowsOnly.onlyToLink`, `LinkPos`), except two.
* Deleted: `Case6`, `CaseBAllInst` (`∀instOnlyO`), `caseGenInstO`,
  `NotAllᶜ`, `notAllInst`, `notAllGen`, `Positions.instAllOP`,
  `genAllOP`, `instAllAll`, and `Case6Var`'s `VarI-ext6`,
  `VarI-ext6F`, `genToNew`, `genFromNew`, `PreB-σ`.
  `Below`, `CaseAt` and `IsLink` moved to `proof/LR/CastRows.agda`.
* `instLink` (left `inst` from a linked source) is proved
  (`proof/LR/LinkInst.agda`, with `LinkInstVar.agda`).  Example:
  left `inst (？X ↦ X!)` on `Λ ƛ x`, right `？Y ↦ Y! : Y→Y ∼ ★→★` on
  `ƛ y` with Y read as the sealed name β, from `∀X.X→X ⊑ Y→Y` (X
  linked to Y) to `★→★ ⊑ ★→★`.  The left runs to
  `(ƛ x)⟨α♯ ↦ α♭⟩`, the right is `(ƛ y)⟨β♯ ↦ β♭⟩`; on arguments
  `3⟨ℕ!⟩` both unseal back to `3⟨ℕ!⟩`, read through the link entry
  `seals α [] [rseal β] (★⊑★)`.
* `genLinkVal` (left `gen` into a linked target, against a right
  value cast) is proved (`proof/LR/LinkGen.agda`, with
  `LinkGenRel.agda`: `toKeptLink`, `fromKeptLink`).  Example: left
  `gen (X! ↦ ？X) : ★→★ ∼ ∀X.X→X` on `ƛ x`, right `Y! ↦ ？Y` on `ƛ y`
  with Y read as β, from `★→★ ⊑ ★→★` to `∀X.X→X ⊑ Y→Y` (X linked to
  Y).
* `F3Rows` is deleted.

Deleted earlier in Step 2: the Step 1a modules `ConvMain`,
`ConvLambda`, `CaseBUnwrap`, `CaseBClose`, `CaseBV6`, and `StarAgree`
(no module reached it from `All.agda`).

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


## Step counts of `Example.agda`'s runs

Rules fired, from `Example.agda`'s trace checks:

    genExample    Step 1a  β-gen β-⇒ β-⇒ β tag-untag seal-unseal    (6)
                  Step 2   ν-step β-ν• β-⇒ β-⇒ β tag-untag
                           seal-unseal                             (7)
    instExample   Step 1a  β-inst β-Λ β-⇒ β-id β-⇒ β-⇒ β
                           seal-unseal seal-unseal β-id tag-untag  (11)
                  Step 2   β-ν̅ ν-step β-Λ• β-⇒ β seal-unseal
                           tag-untag                               (7)
    blameExample  Step 1a  20 steps (β-gen β-∀♯ β-gen …)
                  Step 2   ν-step β-ν• ν-step β-∀• β-ν• … tag-untag-bad
                           blame-⟨⟩ blame-⟨⟩                        (18)

`genExample` takes one step more: its allocation and its
instantiation are now two steps.  `instExample` takes four fewer: the
`ν̅` body seals and unseals at `★` directly (`α♯`, `α♭`), where Step 1a
went through a reveal at the instantiation's type and its identity
casts.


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
  are `νᶜ_` and `ν̅ᶜ_` in the Agda; `∀♯` is deleted.  An inert `ν` is
  `νᵥ`.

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

    Γ ⊢ L ⦂ ∀X.C    c : μ ⊢ C ⇝ D    D ≡ ⇑B    (Σ, α:=A) ⊢♯ c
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
* **No RuntimeOK.**  Typing alone does not exclude
  `(να:=B. L β ⟨ e ⟩) · (V α)`, which is typed (both under the store
  whose newest name is `α`) but whose left allocation shifts the right
  `V α` off the newest name.  Renaming `V •` along an embedding that
  skips the newest name gives `blame`, so that step is
  `… · (V α)  —→[β:=B]  … · blame`: typed, and preservation holds
  without GTSF's `RuntimeOK` invariant.  Compiled terms contain no `•`
  and their runs never form such a term (a `•` is created only at the
  redex), so the junk `blame` is never reached.  If a proof needs
  `RuntimeOK`, it can be added then.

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

(`Elaborate.tyApp`; typed by `proof/CompileTyping.⊢tyApp`)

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
`proof/LR/CaseBV6.agda`).  **[hand, sketch]**  **Refuted in stage 4:
see Finding F2.**  The transfer lemmas move between replay worlds
without changing tags, and the pair world's tag of `α` is not
equivalent to the goal world's.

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
* The typing judgment's context is an index (for `⊢•`), and so is the
  scope of `_—→_` (for `β-∀•`, whose sides are at `suc Δ`).
* `Σ ⊢♯ c` is structural and carries `GenSafe` at `ν`.
* The coercion constructors are `νᶜ_` and `ν̅ᶜ_`, not `ν_` and `ν̅_`:
  a constructor `ν_` makes `ν` an operator token, and then a type such
  as `SealEnv μ ν` no longer parses.
* Every binder is written in parentheses, `(ν:= A ∙ L ⟨ c ⟩)`: the
  closed operator `ν:=_∙_⟨_⟩` and the postfix cast `_⟨_⟩` are
  otherwise ambiguous, e.g. in `(ν:= A ∙ L ⟨ c ⟩) —→ blame`.
* `⊢ν` takes the equation `D ≡ ⇑ᵗ B` as a premise rather than the
  index `⇑ᵗ B`, so renaming and the `ξ-ν` case of preservation can
  supply the equation (`renameᵗ-shift`) instead of matching on a
  shifted type.
* `⌈_⌉` is `⌈_⌉ˢ none`, over a `SealEnv` that records which variables
  are `ν̅`-bound; `none` stands for "no variable is", so that
  `⌈ c ↦ d ⌉ = ⌈ c ⌉ ↦ ⌈ d ⌉` holds by computation outside a `ν̅`.
  Example: `⌈ (id ℕ) ! ⌉ = (id ℕ) !` with no environment to unfold.
* `Compile.agda` is deleted: `Elaborate.compileᴱ` is the only compiler,
  and its typing (`⊢cast`, `⊢tyApp`, `compileᴱ-value`, moved from
  `proof/LR/Elaboration`) is in `proof/CompileTyping`.  An inserted
  cast must be eager to be valid: the non-eager evidence
  `gen X. inst Y. (？Y ↦ ？X)` embeds to `νX. ν̅Y. …`, whose `ν` body
  is not `GenSafe`.  `Example.agda` and the source example suites use
  `⌈ eager c ⌉` and `compileᴱ`.
* The new names of a `∀` clause are records: `NewPair w` holds the
  right binding `Ar`, the right step (`Step1`: a fresh name, or the
  oldest reserved one), the left name's entry `E` and `PairEntry`;
  `NewOnly w` holds `E` and `OnlyEntry`.  The worlds are `pairW w np`
  and `onlyW w no`, built directly; their extension proofs (`⊒`) are
  left to stage 4, since the clauses only need the embeddings
  (`_↑ᴾ_`, `_↑ᴼ_`).  Example: for `Λ⊑Λ` at `ℕ`, the proof picks
  `E = seals α [] [ rseal β ] (desc ι⊑ι [] [])` with `Ar = ℕ`.
* The left name's representation is not recorded: worlds track no left
  store contents, so `PairEntry` constrains only the right
  representation (`repR Ys c` is β's binding).  Example: `E` above says
  nothing about the left binding `α := ℕ`; the reveal `α♭ ℕ` meets
  `E`'s `repL` because the proof chose `E` to match.
* The interpretation's leaf is an `Entry`, so `𝒱` at `X⊑Y` and `X⊑★`
  is `entry` directly.  The dead clause extends the interpretation on
  the left only, with the new pair's entry, which is never read.
* The type application's reveal (`B⟪α↑A⟫`) is proved with a
  substitution target (F1): values related at `p` with `X ↦ E` (the
  binder's new names' entry, whose contents are `q`, the type
  arguments' precision, under the current interpretation) become,
  after the reveal, related at `p[X := q]` under the current
  interpretation.  Example: `X ⇒ X ⊑ ★` with `E = seals α [] [] (ι⊑★)`
  gives `ℕ ⇒ ℕ ⊑ ★`.  The conversion lemma at an interpretation target
  (`ConvLemma`) stays for targets whose leaf is an entry.
* Validity of `⌈ c ⌉` (`proof/Coercion.⌈⌉-valid`) is proved for every
  store: the seals it introduces are at `ν̅`-bound variables, which the
  body's store binds to `★` (`SealOK`).

Stage 4's choices:

* Term renaming and substitution leave `V •` alone, and under a type
  renaming that skips the newest name both sides are `blame`, so the
  `•` cases of `CompatSubst` are `refl`.  Example:
  `renᵗ-rename (skip ρ) r (V •) = refl`.  No `•`-free hypothesis was
  needed anywhere so far.
* The binder's body is an evaluation context, the frame `bodyν A c`:
  `plug (bodyν ℕ c) L = (ν:= ℕ ∙ L ⟨ c ⟩)`.  There is no frame for
  `V •`, which always applies a value.  Runs inside a binder (`ν-↠`,
  `ν-steps`) rename `A` and `c` along the run's embedding: after
  `bind 𝔹`, the binder is `ν:= ⇑A ∙ L′ ⟨ renameᵐ⇝ (keep wk) c ⟩`.
* Equivalent interpretations have equal leaves (`leaf≡` in `_≈ᴵ_`), and
  the `∀` clauses are monotone by `⊒-trans` alone and downward closed by
  `𝒱≤-cast` alone, since a leaf no longer depends on the stage.
  `GoodI` and its kin are gone; `Monotone` went from 1,539 to 1,028
  lines.  Extensions by new names: `pairW⊒ w np`, `onlyW⊒ w no`, with
  `δ ↑ᴵ pairW⊒ w np` equal to `δ ↑ᴾ np` by definition.
* NewPair's field `step` is `stepᴺ` (it clashed with `ConvBase`'s
  constructor `step`).
* In the `∀` clauses' renaming and substitution lemmas the new name's
  entry is the same on both sides, so the bound variable agrees by
  `refl`; `SubI-single` and the type application's semantic leaf go
  (an entry starts with a left seal, so no entry reads as `𝒱` at `q`).
* `⌊_⌋ = ⌊_⌋ˢ none` decodes coercions through the `SealEnv`:
  `⌊ α♭ ★ ⌋ˢ (sealed⁺ ∷ none) = just ((id α) !)`.
* `proof/DGG`: `CastTermImprecision`'s two type-application rules relate
  `tyApp` binders, with the old premises (example:
  `tyApp polyId X⇒X ℕ · 7` against
  `tyApp ((polyId ⟨⌈ν̅α.α♯→α♭⌉⟩) ⟨⌈να.α!→α?⌉⟩) X⇒X ℕ · 7`); `Elab` is
  the eager, store-free relation (a non-eager cast's embedding is not
  valid); `Example12Worlds` and most of `Examples2` (2,955 to about 110
  lines) are deleted: they were checkpoints of Step 1a runs, with
  stores such as `[★, ＇0, ℕ]` that Step 2 runs never produce, and their
  intermediate states contain `V •`, for which cast-term imprecision has
  no rule (`tyApp polyId X⇒X ℕ · 7 —→[α:=ℕ] ((Λ ƛ x. x) • ⟨α♯ → α♭⟩) · 7`).
* `InstValue` stays: `inst-value` runs `V •` to a value;
  `inst-cast-value` needs the cast's validity, since a `ν̅` body
  `νβ. ν̅γ. d` (whose `ν` body is not `GenSafe`) stops at
  `U ⟨ νᶜ (ν̅ᶜ d) ⟩`.  `NonVar A` and `0 ∈ A` stay:
  `(Λ (true ⟨𝔹!⟩)) ⟨∀ᶜ (？ℕ)⟩ : ∀X. ℕ` blames when applied to `•`.
* The conversion lemma's hypotheses are syntactic: another variable's
  leaf is the same on both sides and its left type is `★` or a store
  name other than the converted one, so its cast is `id` and steps by
  `β-id`.  The oracles go, and with them `ConvClose`; `ConvLemma` went
  from 5,102 to 2,372 lines.  `RevealSubst` (F1) needs no stage bound:
  `allOnlyG` reads the same entry as `allOnly`.
* The cast lemma carries seal environments (`eL`, `eR` in `CastHyp`):
  the body of `inst c` embeds as `⌈ c ⌉ˢ (sealed⁺ ∷ˢ s)`, so the
  induction hypothesis at the body takes `eL = sealed⁺ ∷ˢ eL h`.  `VarI`
  stays a hypothesis.  `ConvRight` goes: the cast lemma's runs wrap no
  generated reveals.
* An identity cast at a `∀` clause's new name is one `β-id` step,
  related at the same entry (`selfP-id`); the identity-cast induction
  and `IdentityCastR` go.  `case↦↦` takes the right cast's validity
  (`ValidR`), which `CastHyp` does not record (F2, last remark).

A+'s choices:

* The tag is the clause's second component: `allPair d n p w δ Vl Vr`
  is `∀ e le np → Σ[ t ∈ Tag … ] ℰᵍ d n′ (pairW w′ np t) …`.  The
  interpretations at the new names (`δ ↑ᴾ np`, `δ ↑ᴼ no`) are typed at
  `suc (ΔL w)` and `ΔRᴺ np` (or `ΔR w`), not at `pairW w np`, so they
  need no tag.  Example: `onlyW w no (nothing , entryᴼ no)` is Step 2's
  former `onlyW w no`; `CompatLamOnly` will choose exactly that.
* A lemma that maps a clause (monotonicity, downward closure, the
  interpretation lemmas, the conversion lemma's `∀` rows) keeps the tag:
  `map₂ (ℰᵍ-map …) (f e le np)`.
* A producer that needed its hypothesis clause at every lower stage
  (the conversion lemma's `revBody`/`conBody`, which ran the hypothesis
  at stage k for each k ≤ n′) now reads it once, at n′, and gets the
  lower stages by downward closure, so that one tag serves all of them.
  `ℰ-down` moved from `CastLemma` to `Expression` for this.  Example:
  `PairConv.revV` returns `proj₁ (r e le′ np)` and feeds
  `ℰ-down d k≤ p _ (proj₂ (r e le′ np))` to the body.
* The type application's consumers (`TyAppReveal.bodyP`, `bodyO`)
  return the clause's tag with the body, and `νPair`, `νOnly≺`,
  `νOnly≻` take it for the arrival tags (`newTags w ρ t`).

The port's choices (stage 4, after A+):

* Case 6 copies the hypothesis's tag through the replay world.  At the
  goal's clause with left-only name α (entry `seals 0 Xs Ys c`), the
  pair hypothesis is called at the replay world with α paired to the
  right's allocated name α″ (bound to `★`), at the entry
  `seals 0 Xs (rseal α″ ∷ Ys) c` (`pairEntryOf`; `PairEntry α″ ★` holds
  because a left-only entry's `repR Ys c` is `★`).  Its tag t is the
  goal's.  `pairW R₀ np t` and the goal's replay world differ only in
  how the tags are computed (equal pointwise, by `refl` at each
  variable) and in their prefixes (`Prefix-unique`): `ℰ-world`.
* Case 6's induction hypothesis is at the bodies `c₁` against `c₁′`
  (no closing at `★`), from `pair Φs` to `gonly Φt`; the target is
  `renᵖ toGonly r₁` (`toGonly`: left the identity, right `suc`) and the
  result is read back at `only Φt` by `𝒱-ren`.  Example: `only-here`
  goes to `only-gonly-here`.
* Case 7's producers take the source's clause at the same new names'
  world and return its tag (`MainP`, `MainO`): at `∀ᶜ (id X ↦ id X)`
  on both sides, the target's clause at `pairW w′ np t` reads the
  source's at the same world.  `case7` (to `∀⊑∀`) needs a tag-swap
  lemma: `onlyW wβ no t` and `pairW w′ np t` agree in every field but
  `tags`, which agree pointwise (`TagSwap`).
* `case7o` and case 6 take the right cast's validity (`ValidR`, as
  `case↦↦`): `Vr ⟨ νᶜ … ⟩` is a value by `♯-ν`.
* `compat-Λ⊑Λ` both sides step by `β-Λ•` and read the premise at
  `pairW w′ np (just β , E)`.  `compat-Λ⊑` reads the premise at the
  body once, at w with a placeholder name `no₀ w` (entry
  `seals 0 [] [] (★⊑★)`), to get the right's run (example: right
  `(ƛ x) · (ƛ x)` runs one step to `ƛ x`), then replays it at each
  clause (`ℰ-stepReplay`); into `★` the injection is read off by a case
  split on p (`injOf≺`, `injOf≻`).
* Case 7 into `∀⊑∀` (`Case7Gen.MainG`) reads the source's left-only
  clause in `midW w′ np` (w′ with only β added, the entry tagged at β)
  and moves it to `pairW w′ np t` by `ℰ-swap` (`TagSwap`: worlds equal
  but for pointwise-equal tags).  Example: right `gen` at
  `∀X.X→★ ⊑ ∀Y.Y→Y`, new names α, β.
* The guarded left-only clause reuses the plain one: at a body that is
  not a variable and contains one, `Gᵇ ≻ n p` and `𝒱 ≻ n p` agree at
  every stage (`Gᵇ→𝒱`, `𝒱→Gᵇ`).  Example: at `X → ★`, stage 0 is `⊤`
  on both sides, stage k+1 is `funStar ≻ k` on both.  Step 1a's
  `OnlyCl` (slack 1) goes.
* The dead clause's hypotheses (`hypDead`) extend the left only; the
  right is `CastHyp-↑` along `pairW⊒`.  Example: left `∀ᶜ (id ★)`,
  right `(Λ ($1 ⟨ℕ!⟩)) ⟨∀★!⟩`, at `∀X.★ ⊑ ★`.
* Every induction hypothesis at a `ν̅`/`ν` body is at the body itself
  (no `c [ ★/0 ]ᶜ`): `⌈ inst c ⌉ˢ s = ν̅ᶜ (⌈ c ⌉ˢ (sealed⁺ ∷ s))`, so
  the body's hypotheses take `eL = sealed⁺ ∷ˢ eL h` (`hypInst`).
* A `gen` producer without a source clause sets the tag from its own
  leaf: `(nothing , entryᴼ no)` (`CaseLGen.tG`) or
  `(just β , entryᴺ np)` (`CaseGenGen.tP`).  Example: left
  `(ƛ x)⟨ν(X! ↦ ？X)⟩`: `？α` applied to `W⟨α!⟩` reads
  `tag α = (nothing, E)`, the entry `X⊑★` needs.
* `GenSafe` of a `gen` body comes from `Eager` and `NotInst`, which the
  callers pass (`CastHyp` carries neither).  Example: a `gen` body
  `inst c₀` embeds as `ν̅`, and `V⟨ν(ν̅ …)⟩` is not a value.
* `caseInstInst` allocates a new pair `np₀ w` with β bound to `★` and
  α's entry `seals α [] [rseal β] (★⊑★)` (`PairEntry` by `refl`), and
  copies the source clause's tag at `np₀ w`.  Example: `Λ ƛ x` against
  `Λ ƛ y`, both cast by `inst (？X ↦ X!)`, run to
  `ν:=★. (Λ ƛ x) • ⟨α♯→α♭⟩` against `ν:=★. (Λ ƛ y) • ⟨β♯→β♭⟩`.
* `CompatCast`'s base cases at a variable are generic in the ground
  instance (`tagO*`, `tagP*`, `projO*`, `projP*`), since a cross-mode
  variable's world cast embeds as a plain `_!`, not `tagVar`.  Example:
  for `ν ‼ Z ≡ ★∼X∼★`, `toW sL Z eq to★-cross` is
  `_! ⦃ X∼★ᶜ eq ⦄ (id α)`.  `compat-⟨⟩` takes the cast lemma as an
  argument; `compat-⊑⟨⟩` uses `castLemmaR` (the right cast alone).

* Q's `rvar` has no left variable, so `PrecisionImp`'s embedding is
  defined only for correspondences without `rvar` and `link`: `NoRv Φ`
  computes (`NoRv (pair Φ) = NoRv Φ`, `NoRv (rvar Φ) = ⊥`), and
  `embed` takes it as an irrelevant instance argument.  Example:
  `embed (pair (only []))` needs `NoRv (pair (only []))`, which
  reduces to `⊤` and is filled in; `embed (rvar [])` does not
  type-check.
* The reveal of a type application (`RevealSubst.revS`, `conS`), and
  through it `TyAppReveal`, `CompatTyApp` and `fundamental`, take
  `⦃ NoRv Φ ⦄` rather than a link clause: no term precision rule
  creates an `rvar`.  Example: the guarantee calls `fundamental` at
  `Φ = []`, where `NoRv [] = ⊤`.
* `pair←` (in `Positions` and `GroundAgree`) takes `Sole Φ X Y`: X is
  Y's only partner and Y is not an `rvar`.  Example: under
  `link Y (link Y Φ)` both 0 and 1 are partners of Y, so a right
  occurrence of Y does not say which left variable sits there.  Every
  caller passes `sole-here` at `pair Φ`.
* `⊑-unique` refutes each overlap of the `∀` rules by the binder's
  position.  Example: `∀X.X→X ⊑ ∀Y.Y→Y` by `∀⊑∀` puts Y at the domain;
  by `∀⊑` the domain would hold `★` (`only⊑`), by `∀⊑ᴸ` a free Y′
  (`at-unique`: 0 is not `suc Y′`).
* A linked `∀` is never below `★` (`PrecisionSubst.∀⊑ᴸ★⊥`, from
  `only★` moved there): its variable occurs and would be left-only.
  Example: `∀X.X→X ⊑ ★` is `∀⊑` or `∀⊑★`, never `∀⊑ᴸ`.  So every
  clause into `★` refutes `∀⊑ᴸ` in one line.
* `onlyW w no t` is defined as `leftW w t` (the left-only clause's
  world does not read `NewOnly`).  Example: `allLink` and `allOnly`
  extend w by the same left name, only the entry differs.
* The link rows are one function `linkRow`, called from the
  induction's dispatch whenever the source or target has head `∀⊑ᴸ`.
  Example: `step∀ c c′ … p r` with `p = ∀⊑ᴸ …` calls
  `linkRow (∀ᶜ c) c′ … (inj₁ isLink)`, which is
  `linkRows genLinkVal`; `LinkRows` takes `genLinkVal` as a module
  parameter because `LinkGen` imports `LinkRows` for its type.

* `CastHyp`'s field `rvN`: the link clause's `NewLink` needs the right
  type of the rvar Y to be a name, and the variable rows at a linked
  variable need the right's cast at Y to seal; `CastHyp` recorded
  neither.  Example: in `rightInst`'s hypotheses Y is 0, `σR 0 = ＇ 0`
  (the allocated β₁), `δr 0 = ＇ β₁`, and the coercion environment
  `ν̅ᵐ νC` has `X♯` at 0.  Where no rvar can occur (`CompatCast`'s
  `hypF`), `CompatCast` takes `⦃ NoRv Φ ⦄`.
* The right's cast at an rvar is read by cases on the evidence
  (`VarILink.tagAt`, `projAt`): `VarI` sees only `to-★ sR Y eq`, and
  with `σR Y = ＇ β₀` at mode `X♯` the one possibility is
  `(id (＇ β₀)) !`, embedded as `β₀ ♭ ★`.
* `linkToOnly` reads the source's link clause in the goal's own world
  `leftW w′ t` (no replay: the right does not move), at the entry
  `pairEntryOf β E` for the goal's left-only entry E.  Example (F2's
  P1): target entry `seals α [] [] (ι⊑★)`, link entry
  `seals α [] [rseal β₁] (ι⊑★)`.  It takes `ValueCast c′`; the
  wrappers for `↦` and `∀ᶜ` give it by `fun`, `all`.
* `Path`'s `here` takes `NonVar A` and `zero ∈ᵗ A` (the `∀⊑ᴸ` that
  `linkAt` builds needs them); `rightInst` derives them from the right
  body (`nonVarL`, `pair←`).  Example: `C₀ = ＇ zero` would make q
  `X⊑Y` (C₁′ a variable) or `X⊑★` (C₁′ = ★), against the `ν̅` body.
* `rightInst` builds the body hypotheses at the world right after the
  allocation and uses L inside `ℰ-bind₂ᵀ` (by `ℰ-runR`), as case 6 did,
  rather than running the right first: `run-⟨⟩`'s coercion lives in a
  renamed environment that is not the cast's.  It needs no validity
  premise: `inst-value` runs `Vr •`.
* L's conclusion stays at the world `Run.Gw` right after the right's
  run (as at `here`), and a prefix case moves it to the goal's arrival
  by `𝒱-mono` along a release extension, rather than stating L over
  any future.  Example (path `under-only here`): the goal's left-only
  α is read from the hypothesis's `allOnly` at the replay world R₀,
  the left `K α` runs there, and L at `here` is called at that
  arrival with β₁ taken from the reservation.
* `rightInstRow` is one clause for every right `inst`, before
  checking the source's shape: it computes the path (`RightInst.path`)
  from any source `p : Φs ⊢ C ⊑ ∀C₁′`.  Example: left `∀ᶜ c` from `∀⊑`
  (X left-only) to `∀⊑∀`, the old F3 row `∀instOnly`, takes path
  `under-only here`; left `gen c` (old `genInstPair`) takes the path of
  its source p, which is not a `∀` on the left.
* The link-row dispatch (`LinkRows`) copies the induction's dispatch
  (`instRow`, `bangRow`, `projRow`, `genRow`, …) rather than importing
  it, since `CastInduction` imports `LinkRows`.  Example: a left `？ c`
  against a right `？ c′` with target `∀⊑ᴸ` goes to `case？？` through
  `LinkRows.projRow`.
* `onlyToLink` (a left-only source to a linked target) takes `C′ ≢ ★`
  and reads the source at the unsealed entry; `linkToLink` and `linkLL`
  read the source at the target's `NewLink` once `Y ≡ Y′`.  Example:
  left `∀ᶜ (id X ↦ id X)`, right `id Y ↦ id Y`, from `∀X.X→X ⊑ Y→Y`
  (X linked to Y) to the same: both clauses are read at
  `seals α [] [rseal β] (★⊑★)` with β Y's name.

* `instLink` reads the source's link clause in the cast's own world
  (`⊒-refl w`), β being the store name Y reads as (`rvN`), and the
  target's new leaf is `no₀ w`'s `seals zero [] [] (★⊑★)`.  Example:
  the result `(ƛ x)⟨α♯ ↦ α♭⟩` is read at `★→★ ⊑ ★→★`, so α never
  reaches the target's leaf.
* In `genLinkVal` the left's new name α is tagged `(nothing, E_T)`,
  where E_T is the link entry E_L without its outer `rseal β`, not
  E_L.  `LinkGen` gets E_T by matching the clause's `PairEntry`
  (as `onlyToLink` does), so E_L is `pairEntryOf β` of E_T, and it
  reuses `LinkRowsOnly`'s interpretations (`δBO`, `srcOL≈`), which
  are generic in the tag.  Example: with
  E_L = `seals α [] [rseal β] (ι⊑★)`, the left `3⟨α♯⟩` steps to
  `3⟨α♯⟩⟨α!⟩⟨？α⟩ —→ 3⟨α♯⟩` against the right's `3⟨ℕ!⟩⟨β♯⟩`.  The
  flipped `toP` row relates `3⟨α♯⟩⟨α!⟩` to the right after its unseal,
  `3⟨ℕ!⟩`; read through E_L that would need `3⟨ℕ!⟩` sealed by β
  again.  A tag `(just β, …)` fails too: the right has no `β!`
  injection.
* `gonly` is kept, not merged into `only (rvar Φ)`.  Measured: the
  relation's definition files are 615 code lines and 172 definitions
  (main: 601 and 166; Q's estimate: about 600 and 168).  `gonly` and
  what exists only for it (`↔-gonly`, `only-gonly-here`, `only-gonly`,
  `rv-gonly`, the `orphan` membership with its 7 constructors, two
  `NoRv` clauses, and `Desc`'s orphan condition) are 26 of those code
  lines, so the merge would give about 589.  It is not a renaming:
  `gonly`'s right variable reads as `★` (`Desc`: an orphan Y has
  `lookup envR Y ≡ ★`), an `rvar` as a sealed store name (`rvN`).
  Example: in case 7 (left `∀ᶜ`, right `gen`), the right body's
  variable is bound by the right's `gen` with mode `★∼X`, which
  `rvN`'s `νCR ‼ β₀ ≡ X♯` does not hold for; merging would mean
  re-proving `Case7Gen`'s variable rows against a different
  invariant, a redesign that the size gain does not pay for.
* `caseInstInst` is dropped: `inst` against `inst` from `∀⊑∀` is
  `rightInstRow` with the left `inst` as the left cast (path `here`).
  The relation's size does not change (615 and 172); the proof loses
  318 lines of `CaseInstInst` (`np₀`, `hypII`, `allocII`, `MainII`,
  `caseInstInst`).  Example: both sides `inst (？X ↦ X!)` on `Λ ƛ x`,
  from `∀X.X→X ⊑ ∀X.X→X` to `★→★ ⊑ ★→★`: the right's `ν̅` runs first
  (lemma L reads the left value against the right's body at the link
  of X to the new β), then the hypothesis relates the whole left
  `inst` against the right's body `？X ↦ X!`.  `toNewP` and
  `fromNewP` stay (the link rows use them).

## Findings

### F1. The reveal of a type application cannot land at an interpretation

Example: `(ΛX. λx:X. x) [ℕ]` against `(ΛX. λx:X. x) ⟨…⟩` of type `★`
(R4's `•⊑` case, in `≻`).  The left binder allocates `α := ℕ`, and
`(Λ…) α` is related at the body `X ⇒ X ⊑ ★` with `X ↦ E`,
`E = seals α [] [] (ι⊑★)`.  The reveal `α♯ → α♭` then takes the
argument `3 ⟨α♯⟩` back to `3`, and the result to `3`.  The conversion
lemma (`proof/LR/ConvLemma`, as in Step 1a) concludes at the same
derivation under a target interpretation, so here it would need
`entry (leaf δt X) 3 (3 ⟨ℕ!⟩)`; but every entry starts with a left seal
(`entry … (seals …) ($ 3) _ = ⊥`), so no target interpretation works.
Step 1a avoided this with a semantic leaf that read `𝒱` at the type
argument's precision (`SubI-single`); Step 2 has no semantic leaves.

The statement that fails is the proof's own lemma, not the design: the
values are related at the substituted derivation
`(X ⇒ X ⊑ ★)[X := ι⊑★] = ℕ ⇒ ℕ ⊑ ★`, as R4 computes.  So the type
application's reveal is proved with a substitution target (see Local
choices); the relation and the rules are unchanged.

### F2. Case 6 is false: the left-only clause fixes the new name's tag

**Status: decided 2026-12-16, fix A+** (`notes/step2-f2-options.md`):
in every `∀` clause (`allPair`, `allOnly`, `allOnlyG`, `allDead`) the
producer chooses the new left name's tag; the consumer still supplies
the new names and the leaf.  F2 is not only the left-only clause's
problem: the options note's C1 (F2's pair cast once more through
`∀X.X→★`, the lp then allocating `β₂ := ℕ`) breaks case 7 at the pair
clause, whose `pairW` fixes `α`'s tag to `(just β₂, …)` where `★⊑★`
needs `(just β₁, …)`.  With A+, case 7 needs no tag-irrelevance lemma
(the last observation below is then moot).

The programs (source):

    mp   (ΛX. λx:X. (x : ★)) [ℕ] 3
    lp   ((ΛY. λy:Y. (y : ★)) : ★ → ★) 3

Both reach a value: the mp `3 ⟨α♯⟩ ⟨α!⟩` (allocating `α := ℕ`), the lp
`3 ⟨ℕ!⟩ ⟨β₁♯⟩ ⟨β₁!⟩` (allocating `β₁ := ★`).  So the guarantee holds
for this pair.  The relation does not relate them.

In the cast calculus, case 6 of the cast lemma (left `∀X. c`, right
`ν̅`, from `∀⊑∀` to `∀⊑`) at the values

    Vl = ΛX. λx. x ⟨X!⟩          Vr = ΛY. λy. y ⟨Y!⟩

related at `∀⊑∀ (X⊑Y ⇒⊑⇒ ★⊑★)` (for each new pair `α`, `β` with a
pair entry, the results `a ⟨α!⟩` and `b ⟨β!⟩` are related, because
`pairW` tags `α` by `(just β, E′)`), with the casts

    left   ∀X. (id_X → id_★)
    right  ⌈ inst Y. (？Y ↦ id ★) ⌉ = ν̅β. (β♯ → id_★)

and target `∀⊑ (X⊑★ ⇒⊑⇒ ★⊑★)`.  The right runs:

    Vr ⟨ν̅β. …⟩ —→ νβ:=★. Vr β ⟨…⟩ —→[β₁:=★] (Vr β₁) ⟨β₁♯ → id_★⟩
      —→ U = (λy. y ⟨β₁!⟩) ⟨β₁♯ → id_★⟩

The goal is `allOnly` of `Vl ⟨∀X. …⟩` against `U`, for every new left
name `α` and every `OnlyEntry` `E`.  Take R4's
`E = seals α [] [] (desc ι⊑★ [] [])`: left `ℕ` values sealed by `α`
against right `ℕ` injections.  The arguments `3 ⟨α♯⟩` and `3 ⟨ℕ!⟩` are
related at `X⊑★` by `E`.  Then

    left   (Vl ⟨∀X. …⟩) α · 3 ⟨α♯⟩  —↠  3 ⟨α♯⟩ ⟨α!⟩
    right  U · 3 ⟨ℕ!⟩               —↠  3 ⟨ℕ!⟩ ⟨β₁♯⟩ ⟨β₁!⟩

At `★⊑★` the left is tagged by `α`, whose tag in `onlyW` is
`(nothing, E)`, so `star` asks `entry E (3 ⟨α♯⟩) (3 ⟨ℕ!⟩ ⟨β₁♯⟩ ⟨β₁!⟩)`,
that is `baseInj ℕ 3 (… ⟨β₁!⟩)`, which is `⊥` (`β₁!` is not `ℕ!`).
This holds at every positive stage, so in `≺` (the left terminates) the
conclusion fails.  The failing statement:
`𝒱 ≺ n (∀⊑ (X⊑★ ⇒⊑⇒ ★⊑★)) w′ δ (Vl ⟨∀X. …⟩) U` for `n ≥ 3`, where `w′`
is the arrival world of the right's run.

Why Step 1a did not hit it: there the left's `α` was allocated inside
the clause's run, so the proof chose its tag (`Arrive`'s `tags`) after
the right's `β₁` existed, and could pair `α` with `β₁`.  In Step 2 the
clause allocates `α` itself, with the tag `(nothing, E)` for every `E`;
the entry that would work, `seals α [] [rtag β₁ , rseal β₁] (ι⊑★)`, is
only one of them.  R3's sketch (carry the result from the intermediate
world, where `α` is paired with `β₁`, by replay's transfer lemmas) does
not go through: those lemmas keep tags, and `(just β₁, rseal β₁ ∷ E)`
and `(nothing, E)` are not equivalent tags.

What depends on it: case 6 (`proof/LR/Case6`) and the value-level case
6 (`CaseBClose`, `CaseBV6`, `CaseBUnwrap`, the `CastInduction` cases
`∀instOnly`, `genInstPair`), so the cast lemma, the fundamental lemma
and the guarantee.  Every case that proves or uses the left-only clause
(`Case7`, `CaseLGen`, `CaseGen`, `CaseLInst`, `CaseAll`, `CaseLAll`,
`CompatLamOnly`) has a shape that depends on how the clause is changed.
Not affected: the relation's definitions, type safety, and the modules
listed as checking in Status.

Related observations (no decision needed):

* Case 7 (left `∀X. c`, right `ν`, from `∀⊑` to `∀⊑∀`) needs a
  tag-irrelevance lemma, which is true: the source's left-only clause,
  used at `onlyW w″ no` with
  `entryᴼ = seals α Xs (rtag β ∷ rseal β ∷ Ys) c` (where
  `entryᴺ np = seals α Xs (rseal β ∷ Ys) c`), gives the same relation as
  the target's `pairW w‴ np`: `tagRel` at `(nothing, rtag β ∷ rseal β ∷
  Ys …)` holds exactly when it does at `(just β, rseal β ∷ Ys …)`.  The
  lemma (a world-swap relation and an induction mirroring `Monotone`,
  about 400 lines) is not written.
* In `≺` a right `ν̅` cast must reach a value (`inst-cast-value`), which
  needs the cast's validity in the right store; `CastHyp` records
  neither that `eR`'s sealed variables are bound to `★` (`SealOK`) nor
  that the substituted cast is valid.  A `validR` field in `CastHyp`
  would do (local; `case↦↦` already takes a `ValidR` premise).

### F3. The value-level case 6 has no Step 2 route

**Status: closed by option Q (2026-12-18): both rows are
`RightInst.rightInstRow` (lemma L, then the hypothesis at the left
cast against the right's body), so the empty-shape lemmas below are
deleted.  What follows is the history.**  Two rows of the cast induction
were proved in Step 1a by closing the right's instantiation at `★`
first, and Step 2's reduction has no such closing:

* `∀instOnly`: left `∀X. c₁` against right `ν̅β. c₁′`, from source
  `∀⊑ p₁` (X left-only) to target `∀⊑∀ r₁`;
* `genInstPair`: left `νX. c₁` against right `ν̅β. c₁′`, into `∀⊑∀`.

The right's run in Step 2, for any value `Vr`:

    Vr ⟨ν̅β. c₁′⟩  —→  νβ:=★. Vr β ⟨c₁′⟩  —→[β₁:=★]  (Vr β₁) ⟨c₁′⟩
                  —↠  U

The goal is the target's pair clause of the left value against U: for
new names (α, β₂), `(Vl ⟨∀X. c₁⟩) α` against `U β₂`.  Step 1a's route
(`CaseBClose.RightInst`, `CaseBV6.v6`, `CaseBUnwrap`) related
`Vl ⟨∀X. c₁⟩` to `Vr ⟨c₁′[★/0]⟩`, a right term reached from `Vr` by
a frame, and used the hypothesis at the whole left cast against
`c₁′[★/0]`.  In Step 2 that term does not occur: the right's value is
`(Vr β₁) ⟨c₁′⟩` after an allocation, and `Vr β₁` is created only by
`ν-step`, so no frame takes `Vr` to it; `c₁′[★/0]` is not formed by
any rule.  The alternative, the induction hypothesis at `c₁` against
the whole `ν̅β. c₁′` (as `∀instOnlyO` does, source and target `∀⊑`),
gives a left-only conclusion where the goal is a pair clause.

So the plan's design cannot be followed for these two rows; it is not
known whether a lemma fails or only the route.  No small program pair
exhibiting a false statement was constructed.  Case 6 itself (source
`∀⊑∀`, target `∀⊑`) is not affected: it is ported, with copied tags
through the replay world.  What depends on F3: the two rows in
`CastInduction`, hence `castLemma`, `CompatCast`, `Fundamental`,
`Guarantee`.  `CaseBUnwrap`, `CaseBClose`, `CaseBV6` are kept, as
Step 1a text, until the decision.

#### The empty shape

Option P's one unchecked emptiness claim holds and is proved.  Example
(`∀instOnly`): left `∀ᶜ c₁` on `∀X.∀Z.X→Z`, right `inst (∀ᶜ d)` on
`∀Y.∀W.★→Y`.  If the target pairs X with W, then W sits at the
domain, where X does; `∀ᶜ d` keeps W there; but the source has `★`
there, X being left-only.  `Positions.instAllOP` (and `genAllOP` for
`genInstPair`, where the left's new X sits where its source has `★`)
turn this into a contradiction from `at★`; `F3Rows.notAllInst`,
`notAllGen` discharge the shape in `CastInduction`.

#### The rows' other shapes

The proof sketches in [step2-f3-check.md](step2-f3-check.md) (steps
1-9 with N1-N3) cover one level on each side: left `inst c₂` or
`∀ᶜ c₂`, right `inst (gen d)`, source `∀⊑ (∀⊑∀ q′)`.  The rows'
statements also cover unboundedly many levels, and these shapes are
inhabited by eager casts:

* a chain of right `ν̅`s, pair 8 of the check: right
  `ν̅Y. ν̅W. νY′. (Y′! → Y♯ → W♯ → ？Y′)` against left
  `∀X. ν̅Z. ν̅V. (id_X → Z♯ → V♯ → id_X)`, source
  `∀⊑ (∀⊑∀ (∀⊑∀ …))`;
* left-only binders between X and the first paired one: left
  `∀X.∀U.∀Z. X→U→Z→X` instantiating U and Z against right
  `∀Y. ★→★→Y→★`, source `∀⊑ (∀⊑ (∀⊑∀ …))`;
* a left `gen` inside: `c₁ = gen …`, the left adding a `∀W` that the
  target pairs with a `ν` inside the right's body.

Each level adds one replayed hypothesis reading (step 5 at the next
reserved name, or case 4's instantiation of a left-only binder), and
the levels interleave in any order.  So the rows need an inner
induction over the two binder spines, and its invariant is not a
`𝒱` fact: between the levels the right has variables bound to
reserved names that no `Corr` can express (the obstruction of "The
step of Step 1a that has no Step 2 analogue" in the check).  The
check states N1 for any renaming, but neither the invariant nor the
induction's statement; writing them is design, not a local choice, so
the work stopped before the main shape's proof (about the size of
case 6 plus case 7, which the general lemma would subsume).

### F4. Links in the target are inhabited (Q's table lists sources only)

Q's table of new rows has a linked source only.  With a right cast,
the target can be linked too, through a function's domain (`flipHyp`
swaps source and target):

    Φs = Φt = rvar [],  left ∀ᶜ (id X ↦ id X),  right id Y ↦ id Y
    source = target = ∀⊑ᴸ rv-here (X⊑Y ↔-link-here ⇒ X⊑Y ↔-link-here)

and, the flip of `linkToOnly`, source `∀⊑ (X⊑★ ⇒ X⊑★)` against
target `∀⊑ᴸ (X⊑Y ⇒ X⊑Y)` with right `Y! ↦ ？Y`.  These rows are
by analogy (`caseAllOnly`, and `linkToOnly` read backwards); the
second needs the link entry `seals α Xs (rseal β ∷ Ys) c` without its
seal to be a left-only entry, which holds: `repR Ys c ≡ ★` gives
`RightStar Ys c` (an `rseal` first is absurd; with no wrapper the core
derivation into a variable has a paired left variable, which `WFDesc`
seals on the right, so the core's right type is `★`).  Not a
counterexample; recorded because the note's coverage is by sources.
