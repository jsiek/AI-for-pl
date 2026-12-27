module experimental.RuntimeImprecision.Extrinsic.Case6Var where

-- File Charter:
--   * `proof.LR.Case6Var` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Fin using (suc)
open import Data.Nat using (suc)
open import Data.Product using (_,_; _×_; Σ-syntax)
open import Data.Vec as Vec using (Vec; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym;
  trans)
open import Types
open import Consistency
import Coercion as C
open import Coercion using (SealEnv; Sealed; kept; projVar; sealed⁺; sealed⁻;
  tagVar)
open import CastTerms using (Term; Value; _⟨_⟩)
open import Reduction using (β-id; _—→_)
open import proof.TypeInTermSubst using (toRename-wk-eq)
open import proof.LR.Precision
open import proof.LR.ConvBase using (sealedL-inv; stay; step)
open import proof.LR.SubstLemma using (to)
open import proof.LR.CaseLInst using (inner; seal-value; unseal-at)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  entry-≡)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-steps?)
open import experimental.RuntimeImprecision.Extrinsic.SubstLemma using (𝒱-XY;
  𝒱-X★)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  pre≡)
open import experimental.RuntimeImprecision.Extrinsic.TyAppReveal using (
  entrySealL; sealᴿ-inv)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

------------------------------------------------------------------------
-- An entry sealed on the right at a linked name
------------------------------------------------------------------------

linkE : ∀ {ΘL ΘR} → TyVar ΘR → Entry ΘL ΘR → Entry ΘL ΘR
linkE β (sealᴸ α A D) = sealᴸ α A (sealᴿ D β ★)

-- the right's unseal, in one step
unsealE : ∀ d k w E {β Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {Vl : Term (ΔL w)} {Vr} → Value Vr → ℰnt d k w (linkE β E) Vl Vr
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯ → ∀ {Ans}
  → Σ[ W ∈ Term (storeR w) ] (Value W
      × (Vr ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩ —→ W)
      × ℰnt d k w E Vl W)
unsealE d k w (sealᴸ α A D) eY vr a s x eq νY vX
    with sealedL-inv (entrySealL {d} {k} {w} a)
unsealE d k w (sealᴸ α A D) eY vr a s x eq νY vX
    | V , (μ₀ , m , refl) , q
    with sealᴿ-inv d k w {D} eY refl vr q
unsealE d k w (sealᴸ α A D) eY vr a s x eq νY vX
    | V , (μ₀ , m , refl) , q | W , (μ₁ , m′ , refl) , r =
  W , inner vr , unseal-at s x eq νY vX ⦃ m′ ⦄ (inner vr) ,
  (refl , refl) , r

-- the right's seal
sealE : ∀ d k w E {β Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νY : ν ‼ Y ≡ v) → v ≡ X♯ → ∀ {Bns}
  → ∀ {Vl : Term (ΔL w)} {Vr} → ℰnt d k w E Vl Vr
  → ℰnt d k w (linkE β E) Vl (Vr ⟨ projVar s x eq νY (id (＇ Y)) Bns ⟩)
sealE d k w E eY s kept refl νY ()
sealE d k w E eY s sealed⁺ () νY vX
sealE d k w (sealᴸ α A D) eY s sealed⁻ refl νY refl a
    with sealedL-inv (entrySealL {d} {k} {w} a)
sealE d k w (sealᴸ α A D) eY s sealed⁻ refl νY refl a
    | V , (μ₀ , m , refl) , r = (refl , refl) , (eY , refl) , r

-- `genTo` at the new variable
unsealRel : ∀ d k w {Δ Δ′} {Ψ : Corr Δ Δ′} {Z} (o : Ψ ∋ Z only)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} E {β} → leaf δ Z ≡ E
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Ans} {μL : Env∼ (ΔL w)} {Z′} {Vl Vr} → Value Vl → Value Vr
  → ℰnt d k w (linkE β E) Vl Vr
  → ℰ d k (X⊑★ o) w δ (Vl ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (Vr ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩)
unsealRel d k w o E lt eY s x eq νY vX vl vr a
    with unsealE d k w E eY vr a s x eq νY vX
unsealRel d k w o E lt eY s x eq νY vX vl vr a | W , vW , st , r =
  ℰ-steps? d k (X⊑★ o) w (step (β-id vl)) (step st) vl vW
    (to (𝒱-X★ d k o w) (entry-≡ d k w (sym lt) r))

-- `genFrom` at the new variable
sealRel : ∀ d k w {Δ Δ′} {Ψ : Corr Δ Δ′} {Z Y₀} (x₀ : Ψ ∋ Z ↔ Y₀)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} E {β} → leaf δ Z ≡ linkE β E
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Bns} {μL : Env∼ (ΔL w)} {Z′} {Vl Vr} → Value Vl → Value Vr
  → ℰnt d k w E Vl Vr
  → ℰ d k (X⊑Y x₀) w δ (Vl ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (Vr ⟨ projVar s x eq νY (id (＇ Y)) Bns ⟩)
sealRel d k w x₀ E lt eY s x eq νY vX vl vr a =
  ℰ-steps? d k (X⊑Y x₀) w (step (β-id vl)) stay vl
    (seal-value s x eq νY vX vr)
    (to (𝒱-XY d k x₀ w) (entry-≡ d k w (sym lt)
      (sealE d k w E eY s x eq νY vX a)))

------------------------------------------------------------------------
-- Preimages of the bodies' right types
------------------------------------------------------------------------

-- a type that does not mention the new right name
PreB-⇑ : ∀ {w : World} (np : NewPair w) (t : Entry (suc (ΔL w)) (ΔRᴺ np))
    {Δ′} {Bs : Vec (Ty (ΔR w)) Δ′} {σ : Δ′ ⇒ˢ storeR w} {B}
  → PreB w Bs σ B
  → PreB (pairW w np t)
      ((＇ βᴺ np) ∷ Vec.map (renameᵗ (toRenameᵗ (ρᴺ np))) Bs)
      (extsᵗ σ) (⇑ᵗ B)
pre≡ (PreB-⇑ {w} np t {Bs = Bs} {σ} {B} pb) =
  trans (substᵗ-rename _ suc B)
    (trans (sym (ren-rights (ρᴺ np) Bs B))
      (trans (cong (renameᵗ (toRenameᵗ (ρᴺ np))) (pre≡ pb))
        (trans (renameᵗ-comp (toRenameᵗ (ιʷ w)) (toRenameᵗ (ρᴺ np))
                 (substᵗ σ B))
          (trans (renameᵗ-cong (substᵗ σ B) eι)
            (trans (sym (renameᵗ-comp suc ι₀ (substᵗ σ B)))
              (cong (renameᵗ ι₀) (sym (substᵗ-shift σ B))))))))
  where
  ι₀ = toRenameᵗ (ιʷ (pairW w np t))

  eι : ∀ Y → toRenameᵗ (ρᴺ np) (toRenameᵗ (ιʷ w) Y) ≡ ι₀ (suc Y)
  eι Y = trans (coh (pairW⊒ w np t) Y) (cong ι₀ (toRename-wk-eq Y))
