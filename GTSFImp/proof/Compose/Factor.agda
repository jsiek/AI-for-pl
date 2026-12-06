{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Compose.Factor (res : Resizing) where

-- File Charter:
--   * The composite with the middle environment built from the left one
--     (notes/merged-relation.md, Section 12): σM is σL's values, closed
--     by the middle's names instead of the left's.
--   * Graduality relates σL to this copy by the fundamental theorem over
--     runtime typing (`fundamentalRT`, `proof.LR.FundamentalRT`) and
--     value inversion (`valInv∀`, `proof.Compose.ValInv`), with the
--     right copy typed (`closeTypedΣ`);
--     so the only premise left is parametricity's, between the copy and
--     the right environment σN: the left and right environments are
--     related directly (`forward₂`, `backward₂`).
--   * Environments: each variable's value is a value with eager casts,
--     typed in a runtime store Σ (`LeftEnv`; conversions, seals of
--     names Σ binds, and inert casts included; notes/merged-relation.md,
--     Sections 17.4 and 18), whose names the world binds as Σ does
--     (`BoundI`; for a store of lifts this is `FundI`, `BoundI-lifts`),
--     the type variables paired with themselves (`diag`) and the term
--     context reflexive (`reflCtx`).

open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import TyStore using (TyStore)
open import Consistency using (_↪ᵗ_)
open import TermCtx using (TermCtx; Z; S)
import TermCtx as TC
open import CastTerms using (Term; Subst; Value; blame; `_; ⟨_,_,_⟩;
  _⊢_⦂_)
open import Reduction using (StoreChanges; _—↠[_]_)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.Precision using (_⊢_⊑_; diag; reflᵖ)
open import proof.LR.CastPrecision using (PrecCtx; ⟪_,_,_⟫; _∋ᵖ_⦂_; Zᵖ;
  Sᵖ; _∣_⊢_⊑_⦂_⊑_∶_)
open import proof.LR.World using (World; ΔL; ΔR; storeR)
open import proof.LR.Relation using (≺; ≻; Interp; 𝒱ᵀ)
open import proof.LR.Semantic using (FundI; close; rightCtx; reflCtx)
import proof.LR.Semantic as LS
open import proof.LR.CompatBase using (goodF; closeTypedΣ)
open import proof.LR.ConvRT using (BoundI; ΣB)
open import proof.LR.FundamentalRT using (Eagerᵗ; fundamentalRT; runRT)
open import Resizing hiding (Resizing)
import ParamWorld as PW
open import proof.Param.Compat res using (Paired; ρᴺ)
import proof.Param.Compat res as PC
open import proof.Compose.Adequacy res using (ArrivesG)
open import proof.Compose.Open res using (open-forward; open-backward)
open import proof.Compose.ValInv using (valInv∀)

------------------------------------------------------------------------
-- Reflexive contexts
------------------------------------------------------------------------

refl∋⁻ : ∀ {Δ} {Γ : TermCtx Δ} {x A B p}
  → reflCtx Γ ∋ᵖ x ⦂ ⟪ A , B , p ⟫
  → Γ TC.∋ x ⦂ A × ⟪ A , B , p ⟫ ≡ ⟪ A , A , reflᵖ A ⟫
refl∋⁻ {Γ = A ∷ Γ} Zᵖ = Z , refl
refl∋⁻ {Γ = A ∷ Γ} (Sᵖ x∈) with refl∋⁻ x∈
... | y∈ , eq = S y∈ , eq

------------------------------------------------------------------------
-- The left environment and its copy
------------------------------------------------------------------------

-- each variable's value: a value with eager casts, typed in Σ
LeftEnv : ∀ {Δ} → TyStore Δ → TermCtx Δ → (ℕ → Term Δ) → Set
LeftEnv {Δ} Σ Γ V = ∀ {x B} → Γ TC.∋ x ⦂ B
  → Value (V x) × Eagerᵗ (V x) × (⟨ Δ , Σ , [] ⟩ ⊢ V x ⦂ B)

module _ {Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ} {V : ℕ → Term Δ}
    (env : LeftEnv Σ Γ V)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ ↪ᵗ storeR w)
    (δ : Interp Δ Δ (ΔL w) (ΔR w)) (fi : FundI (diag Δ) w ηL ηM δ)
    (bi : BoundI Σ w ηL ηM δ) where

  -- graduality relates the left environment to its copy
  copy𝒢 : ∀ d n
    → LS.𝒢 d n (reflCtx Γ) w δ (λ x → close ηL `_ (V x))
        (λ x → close ηM `_ (V x))
  copy𝒢 d n {x} x∈ with refl∋⁻ x∈
  ... | y∈ , refl with env y∈
  ... | s , ea , t =
    vc ηL , vc ηM ,
    closeTypedΣ d n {γ = []} {σL = `_} {σR = `_} t (ΣB bi) fi (λ ()) ,
    valInv∀ (reflᵖ _) w (goodF fi) d (vc ηL) (vc ηM)
      (λ m → runRT (fundamentalRT ea t) d m w ηL ηM δ fi bi `_ `_ (λ ()))
      n
    where
    vc : ∀ {Θ} (η : Δ ↪ᵗ Θ) → Value (close η `_ (V x))
    vc η = subst-preserves-Value `_
      (renameᵗᵐ-preserves-Value η s)

------------------------------------------------------------------------
-- The composite with the middle copied from the left
------------------------------------------------------------------------

module _ {Δ} {Γ : TermCtx Δ} {M M′ : Term Δ} {A B : Ty Δ}
    {p : diag Δ ⊢ A ⊑ B}
    (d : diag Δ ∣ reflCtx Γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    {Σ : TyStore Δ} {V : ℕ → Term Δ} (env : LeftEnv Σ Γ V)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ ↪ᵗ storeR w)
    (δ : Interp Δ Δ (ΔL w) (ΔR w)) (fi : FundI (diag Δ) w ηL ηM δ)
    (bi : BoundI Σ w ηL ηM δ)
    {n₀ : ℕ} (ηN : Δ ↪ᵗ n₀) (σN : Subst n₀) where

  private
    σL σM : _
    σL = λ x → close ηL `_ (V x)
    σM = λ x → close ηM `_ (V x)

  -- the left returns: the middle (M′ closed by the left's values) and
  -- the right (M′ closed by σN) return related values
  forward₂ : (wP : ∀ k → PW.World k (storeR w) n₀)
    → (∀ k → Paired (wP k) ηM ηN)
    → (∀ k → PC.𝒢 k (wP k) (ρᴺ ηM ηN) (rightCtx (reflCtx Γ)) σM σN)
    → ∀ {Θ} {χs : StoreChanges (ΔL w) Θ} {W : Term Θ}
    → close ηL σL M —↠[ χs ] W → Value W
    → ∃ₚ[ Θ′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges (storeR w) Θ′ ]
        ∃ₚ[ V′ ∈ Term Θ′ ]
          (∥ close ηM σM M′ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ (∀ k → ArrivesG k (ρᴺ ηM ηN) B V′ (close ηN σN M′)))
  forward₂ wP pr gP =
    open-forward d w ηL ηM δ fi σL σM wP ηN σN
      (copy𝒢 env w ηL ηM δ fi bi ≺) pr gP

  -- the right returns: the middle returns a related value, and the left
  -- returns or blames
  backward₂ : (wQ : ∀ k → PW.World k n₀ (storeR w))
    → (∀ k → Paired (wQ k) ηN ηM)
    → (∀ k → PC.𝒢 k (wQ k) (ρᴺ ηN ηM) (rightCtx (reflCtx Γ)) σN σM)
    → ∀ {Θ} {χs : StoreChanges n₀ Θ} {W : Term Θ}
    → close ηN σN M′ —↠[ χs ] W → Value W
    → (∀ k → ArrivesG k (ρᴺ ηN ηM) B W (close ηM σM M′))
      ∧ ∥ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ U ]
             ((close ηL σL M —↠[ χsᴸ ] U) × Value U))
          ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ]
               (close ηL σL M —↠[ χsᴸ ] blame)) ∥
  backward₂ wQ pr gP =
    open-backward d w ηL ηM δ fi σL σM
      (λ k → PW.world [] PW.wf-[] PW.bnd-[]) ηN σN
      (copy𝒢 env w ηL ηM δ fi bi ≻) wQ pr gP
