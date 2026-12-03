module proof.LR.Case7Probe where

-- File Charter:
--   * A probe of the cast lemma's case 7 (left `∀ᶜ`, right `gen`, from
--     `∀⊑` to `∀⊑∀`; notes/logrel-dgg.md, Section 7, "Case 7 probe").
--   * The example: left `∀ᶜ (id X ↦ id X) : ∀X.X→X ∼ ∀X.X→X`, right
--     `gen ((Y!) ↦ (？Y)) : ★→★ ∼ ∀Y.Y→Y`, both eager, at
--     `∀X.X→X ⊑ ★→★` (X left-only) to `∀X.X→X ⊑ ∀Y.Y→Y` (X paired).
--     Values `Λ ƛ x` and `ƛ y`.  Run at `[ℕ] · 3`, both return 3; the
--     right's `gen` allocates α′ := ℕ and passes `($3 ↓ seal α′ ℕ) ⟨α′!⟩`
--     to `ƛ y` (`rightArg`), while the left's function receives
--     `$3 ↓ seal β ℕ` from its own `Λ` (`leftArg`).
--   * The body's induction hypothesis: its source `X→X ⊑ ★→★` needs X
--     left-only, its target `X→X ⊑ Y→Y` X paired.  The cast lemma is
--     stated over a source and a target correspondence on the same
--     contexts; the source is `gonly []` (X left-only, Y paired with
--     nothing), the target `pair []` (`bodyP`, `bodyR`).
--   * Gap D2, closed by the right wrappers (`LR.Desc`, `Wrap`): the
--     hypothesis's left-only clause, read at the goal's descriptor
--     behind a right tag and seal at α′ (`cH`), relates the example's
--     argument pair `($3 , ($3 ↓ seal α′ ℕ) ⟨α′!⟩)` (`leafH-ex`).
--     Before the wrappers no left-only leaf related it.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_; _≤′_; ≤′-refl; ≤′-step; _≤?_)
  renaming (zero to zeroℕ; suc to sucℕ)
open import Data.Nat.Properties using (≤⇒≤′)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Vec using (Vec; lookup) renaming ([] to []ᵛ)
import Data.Vec as Vec
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)

open import Types
open import TyStore using (TyStore; store-empty)
open import Consistency
open import Conversion
open import CastTerms
open import Primitives using (κℕ)
open import Reduction using (applyStore; bind)
open import Eval using (step?; step-result; eval; EvalOutcome; outcomeCtx;
  finalTerm)
open import LR.Precision
open import LR.EagerCast
open import LR.Desc
open import LR.World
open import LR.Steps using (more; none)
open import LR.Relation
open import proof.LR.WorldProps using (⊒-refl)
open import proof.LR.Monotone using (peelW-R; peelSL-W→; peelSL-W←)
open import proof.LR.SubstLemma using (_⇔_; iff)
open import proof.LR.Case6Probe using (app-stuck)

------------------------------------------------------------------------
-- The example
------------------------------------------------------------------------

ℕᵗ : ∀ {Δ} → Ty Δ
ℕᵗ = ‵ `ℕ

-- `X → X`, the body of both `∀` types (X bound, index 0)
XX : Ty 1
XX = ＇ zero ⇒ ＇ zero

cl : []ᵛ ⊢ `∀ XX ∼ `∀ XX
cl = ∀ᶜ (id (＇ zero) ↦ id (＇ zero))

-- the right body cast, at mode `★∼X` for the bound variable: the
-- argument is tagged `Y!`, the result projected `？Y`
dom : flipᵐ (genᵐ []ᵛ) ⊢ ＇ zero ∼ ★
dom = _! ⦃ ＇ zero ⦄ ⦃ X∼★ᵍ refl ⦄ (id (＇ zero)) ⦃ nonstar-X ⦄

cod : genᵐ []ᵛ ⊢ ★ ∼ ＇ zero
cod = ？_ ⦃ ＇ zero ⦄ ⦃ ★∼Xᵍ refl ⦄ (id (＇ zero)) ⦃ nonstar-X ⦄

body′ : genᵐ []ᵛ ⊢ ★ ⇒ ★ ∼ XX
body′ = dom ↦ cod

cr : []ᵛ ⊢ ★ ⇒ ★ ∼ `∀ XX
cr = (gen_ ⦃ nonvar-fun ⦄ ⦃ ∈-fun-left var-∈ ⦄ body′) (λ ())

cl-eager : Eager cl
cl-eager = e-∀ (e-↦ e-id e-id)

cr-eager : Eager cr
cr-eager = e-gen ⦃ nonvar-fun ⦄ ⦃ ∈-fun-left var-∈ ⦄
  (e-↦ (e-! e-id) (e-？ e-id)) tt

Vl Vr : Term 0
Vl = Λ (ƛ (` 0))
Vr = ƛ (` 0)

leftP rightP : Term 0
leftP = ((Vl ⟨ cl ⟩) ⦂∀ XX [ ℕᵗ ]) · $ (κℕ 3)
rightP = ((Vr ⟨ cr ⟩) ⦂∀ XX [ ℕᵗ ]) · $ (κℕ 3)

-- k steps of the executable reduction
stepN : ∀ {Δ} → TyStore Δ → ℕ → Term Δ → Maybe (Σ[ Δ′ ∈ TyCtx ] Term Δ′)
stepN S zeroℕ M = just (_ , M)
stepN S (sucℕ k) M with step? S M
stepN S (sucℕ k) M | nothing = nothing
stepN S (sucℕ k) M | just (step-result χ N _) = stepN (applyStore χ S) k N

right3 : stepN store-empty 3 rightP
  ≡ just (1 , (((ƛ (` 0)) · (($ (κℕ 3) ↓ seal zero ℕᵗ) ⟨ dom ⟩)) ⟨ cod ⟩
                ↑ unseal zero ℕᵗ))
right3 = refl

-- the argument of the innermost `ƛ` application under casts and
-- conversions
argOf : ∀ {Δ} → Term Δ → Maybe (Term Δ)
argOf (M ⟨ c ⟩) = argOf M
argOf (M ↑ c) = argOf M
argOf ((ƛ N) · W) = just W
argOf M = nothing

argAfter : ℕ → Term 0 → Maybe (Σ[ Δ′ ∈ TyCtx ] Term Δ′)
argAfter k M with stepN store-empty k M
argAfter k M | just (Δ′ , N) with argOf N
argAfter k M | just (Δ′ , N) | just W = just (Δ′ , W)
argAfter k M | just (Δ′ , N) | nothing = nothing
argAfter k M | nothing = nothing

leftArg : argAfter 5 leftP ≡ just (1 , ($ (κℕ 3) ↓ seal zero ℕᵗ))
leftArg = refl

rightArg : argAfter 3 rightP ≡ just (1 , (($ (κℕ 3) ↓ seal zero ℕᵗ) ⟨ dom ⟩))
rightArg = refl

final : ∀ {M : Term 0} → Maybe (EvalOutcome M)
  → Maybe (Σ[ Δ′ ∈ TyCtx ] Term Δ′)
final (just r) = just (outcomeCtx r , finalTerm r)
final nothing = nothing

leftRuns : final (eval 20 leftP) ≡ just (1 , $ (κℕ 3))
leftRuns = refl

rightRuns : final (eval 20 rightP) ≡ just (1 , $ (κℕ 3))
rightRuns = refl

------------------------------------------------------------------------
-- The precisions, and the body's induction hypothesis
------------------------------------------------------------------------

-- the casts' sources: `∀X.X→X ⊑ ★→★`, X left-only
p : [] ⊢ `∀ XX ⊑ ★ ⇒ ★
p = ∀⊑ nonvar-fun (∈-fun-left var-∈) p₁
  where
  p₁ : only [] ⊢ XX ⊑ ★ ⇒ ★
  p₁ = ⇒⊑⇒ (X⊑★ only-here) (X⊑★ only-here)

-- the casts' targets: `∀X.X→X ⊑ ∀Y.Y→Y`, X paired with Y
r : [] ⊢ `∀ XX ⊑ `∀ XX
r = ∀⊑∀ r₁
  where
  r₁ : pair [] ⊢ XX ⊑ XX
  r₁ = ⇒⊑⇒ (X⊑Y ↔-here) (X⊑Y ↔-here)

-- (1) The body's induction hypothesis.  The body casts are
-- `id ↦ id : X→X ∼ X→X` (left, X bound by the left's `∀`) and
-- `body′ : ★→★ ∼ Y→Y` (right, Y bound by `gen`).  The cast lemma is
-- stated over a source and a target correspondence on the same
-- contexts (`proof.LR.CastLemma`, `CastCase`): the source `gonly []` (X
-- left-only, Y bound by nothing), the target `pair []`.  With one
-- correspondence for both, no Ψ derived the source (X left-only and
-- paired at once).
bodyP : gonly [] ⊢ XX ⊑ ★ ⇒ ★
bodyP = ⇒⊑⇒ (X⊑★ only-gonly-here) (X⊑★ only-gonly-here)

bodyR : pair [] ⊢ XX ⊑ XX
bodyR = ⇒⊑⇒ (X⊑Y ↔-here) (X⊑Y ↔-here)

-- (2) Gap D2: the hypothesis's clause is read at the goal's
-- descriptor behind the right's tag and seal at α′.

-- the example after the right's allocation: right store [α′ := ℕ]
w₁ : World
w₁ = mkWorld 0 1 (λ ()) 1 pid (applyStore (bind ℕᵗ) store-empty)

-- the goal's descriptor: constants at ℕ, no seals
ιD : Desc 0 1
ιD = desc (ι⊑ι {Φ = []} {ι = `ℕ}) []ᵛ []ᵛ

-- the hypothesis's descriptor
cH : SDesc 0 1
cH = sdesc [] (rtag zero ∷ rseal zero ∷ []) ιD

cH-ok : OnlyS cH
cH-ok = ((λ ()) , (λ ())) , tt

𝒱<-in : ∀ d {m n} (lt : sucℕ m ≤′ n) {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    (q : Φ ⊢ A ⊑ A′) w δ {V V′}
  → 𝒱 d m q w δ V V′ → 𝒱< d lt q w δ V V′
𝒱<-in d ≤′-refl q w δ h = h
𝒱<-in d (≤′-step lt) q w δ h = 𝒱<-in d lt q w δ h

-- in `≺`, the hypothesis's leaf relates the example's argument pair,
-- at every stage below the clause's
leafH-ex : ∀ {n′ N} (le : n′ ≤′ N) m → sucℕ m ≤ n′
  → onlyLeafS ≺ le cH m w₁ empty id↪ᵗ
      ($ (κℕ 3)) (($ (κℕ 3) ↓ seal zero ℕᵗ) ⟨ dom ⟩)
leafH-ex {n′} le m lt with sucℕ m ≤? n′
leafH-ex {n′} le m lt | yes lt′ =
  refl , (refl , refl) ,
    𝒱<-in ≺ (≤′-trans (≤⇒≤′ lt′) le) ι⊑ι w₁ _ (κℕ 3 , refl , refl)
leafH-ex {n′} le m lt | no ¬lt = ⊥-elim (¬lt lt)

-- (3) The source leaf of the planned statement at a gen-bound variable:
-- the target's leaf behind a right tag at α′, one stage down in `≻`
-- (R1; the right's counted `tag-untag` pays for it).
tagLeaf : Dir → ∀ {ΘL ΘR} → TyVar ΘR → RelΩ ΘL ΘR → RelΩ ΘL ΘR
tagLeaf ≺ α R k w τL τR V =
  peelW (ιʷ w) (rtag (renameVar τR α)) ★ (R k w τL τR V)
tagLeaf ≻ α R zeroℕ w τL τR V V′ = ⊤
tagLeaf ≻ α R (sucℕ k) w τL τR V =
  peelW (ιʷ w) (rtag (renameVar τR α)) ★ (R k w τL τR V)

-- the hypothesis's clause leaf at the goal's descriptor behind the tag
-- and seal at α′ is that source leaf around the target's pair leaf, at
-- positive stages, in both directions (D-1 makes the `≻` stages agree)
clauseIsTag : ∀ d {n′ N} (le : n′ ≤′ N) {ΘL ΘR} (Xs : List (TyVar ΘL))
    (α : TyVar ΘR) (Ys : List (Wrap ΘR)) (c : Desc ΘL ΘR) k w τL τR
    {V V′}
  → onlyLeafS d le (sdesc Xs (rtag α ∷ rseal α ∷ Ys) c) (sucℕ k) w τL τR
      V V′
    ⇔ tagLeaf d α (leafBelowS d le (sdesc Xs (rseal α ∷ Ys) c)) (sucℕ k)
        w τL τR V V′
clauseIsTag ≺ le Xs α Ys c k w τL τR =
  iff (λ r → peelW-R (ιʷ w) (renameVar τR α)
               (peelSL-W→ (ιʷ w) (rtag (renameVar τR α)) R₀ Xs′ c′ r))
      (λ r → peelSL-W← (ιʷ w) (rtag (renameVar τR α)) R₀ Xs′ c′
               (peelW-R (ιʷ w) (renameVar τR α) r))
  where
  c′ = renameDesc τL τR c
  Xs′ = map (renameVar τL) Xs
  R₀ = repR (map (renameWrap τR) (rseal α ∷ Ys)) c′
clauseIsTag ≻ le Xs α Ys c k w τL τR =
  iff (λ r → peelW-R (ιʷ w) (renameVar τR α)
               (peelSL-W→ (ιʷ w) (rtag (renameVar τR α)) R₀ Xs′ c′ r))
      (λ r → peelSL-W← (ιʷ w) (rtag (renameVar τR α)) R₀ Xs′ c′
               (peelW-R (ιʷ w) (renameVar τR α) r))
  where
  c′ = renameDesc τL τR c
  Xs′ = map (renameVar τL) Xs
  R₀ = repR (map (renameWrap τR) (rseal α ∷ Ys)) c′
