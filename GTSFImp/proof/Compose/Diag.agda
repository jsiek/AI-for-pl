{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Compose.Diag (res : Resizing) where

-- File Charter:
--   * Discharging the parametricity side of the open composite
--     (`proof.Compose.Open`; notes/merged-relation.md, Section 9).
--   * `Paired` can always be met: the diagonal world `diagW r Θ`
--     (`proof.Param.DiagWorld`) pairs every name of a store Θ with
--     itself, name ℓ with the relation r ℓ (any relations, chosen per
--     name and per stage).
--   * With no term variables (γ = []) both `𝒢`s are vacuous, so every
--     graduality instance composes with the diagonal parametricity
--     instance, at any relations (`forward₀`, `backward₀`).  Term
--     variables are what remains: their values must be related by the
--     parametricity relation, which is the parametricity theorem's own
--     premise (Section 9 of the note).
--   * An environment of typed values (`ValEnv`; any value, inert casts
--     and conversion values included, Section 18) is related to itself
--     (`refl𝒢`, by `fundamental𝒱`), so every graduality instance whose
--     middle environment is one composes with the diagonal instance
--     (`forward₁`, `backward₁`).

open import Data.List using ([])
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import CastTerms using (Term; Subst; Value; blame; `_; ⟨_,_,_⟩;
  _⊢_⦂_)
open import TermCtx using (TermCtx; _∋_⦂_)
open import Reduction using (StoreChanges; _—↠[_]_)
open import proof.LR.Precision using (Corr; _⊢_⊑_)
open import proof.LR.CastPrecision using (PrecCtx; _∣_⊢_⊑_⦂_⊑_∶_)
open import proof.LR.World using (World; ΔL; ΔR; storeR)
open import proof.LR.Relation using (≺; ≻; Interp)
open import proof.LR.Semantic using (FundI; close; liftsᵗ; rightCtx)
import proof.LR.Semantic as LS
open import Resizing hiding (Resizing)
open import ParamWorld using (Rel)
import ParamWorld as PW
open import proof.Param.Compat res using (Paired; paired; ρᴺ)
import proof.Param.Compat res as PC
open import proof.Param.Bound res using (Bound-lifts)
open import proof.Param.Fundamental res using (fundamental𝒱; cv)
import ParamRelation res as PR
open import proof.Param.Mono res using (substₚ)
open import proof.Compose.Adequacy res using (ArrivesG)
open import proof.Compose.Open res using (open-forward; open-backward)
open import proof.Param.DiagWorld res using (diagW; diag-paired)

------------------------------------------------------------------------
-- No term variables: the composite without hypotheses
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {M : Term Δ} {M′ : Term Δ′}
    {A : Ty Δ} {B : Ty Δ′} {p : Φ ⊢ A ⊑ B}
    (d : Φ ∣ [] ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ′ ↪ᵗ storeR w)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (fi : FundI Φ w ηL ηM δ)
    (σL : Subst (ΔL w)) (σM : Subst (storeR w))
    -- any relations at the names, per stage
    (r : ∀ k → ℕ → Rel k) where

  -- the left returns: the middle returns, and so does the middle again,
  -- related to itself with the relations r at its names
  forward₀ : ∀ {Θ} {χs : StoreChanges (ΔL w) Θ} {V : Term Θ}
    → close ηL σL M —↠[ χs ] V → Value V
    → ∃ₚ[ Θ′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges (storeR w) Θ′ ]
        ∃ₚ[ V′ ∈ Term Θ′ ]
          (∥ close ηM σM M′ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ (∀ k → ArrivesG k (ρᴺ ηM ηM) B V′ (close ηM σM M′)))
  forward₀ =
    open-forward d w ηL ηM δ fi σL σM (λ k → diagW (r k) (storeR w)) ηM
      σM (λ n ()) (λ k → diag-paired (r k) ηM) (λ k ())

  -- the middle returns: so does the middle again, related, and the
  -- left returns or blames
  backward₀ : ∀ {Θ} {χs : StoreChanges (storeR w) Θ} {W : Term Θ}
    → close ηM σM M′ —↠[ χs ] W → Value W
    → (∀ k → ArrivesG k (ρᴺ ηM ηM) B W (close ηM σM M′))
      ∧ ∥ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ V ]
             ((close ηL σL M —↠[ χsᴸ ] V) × Value V))
          ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ]
               (close ηL σL M —↠[ χsᴸ ] blame)) ∥
  backward₀ =
    open-backward d w ηL ηM δ fi σL σM (λ k → diagW (r k) (storeR w)) ηM
      σM (λ n ()) (λ k → diagW (r k) (storeR w))
      (λ k → diag-paired (r k) ηM) (λ k ())

------------------------------------------------------------------------
-- Term variables bound to syntactic values: reflexivity
------------------------------------------------------------------------

-- the environment's values are closings of typed values (any value: a
-- λ, a Λ, a constant, an inert cast or a conversion value)
ValEnv : ∀ {Δ Θ} → TermCtx Δ → Δ ↪ᵗ Θ → Subst Θ → Set
ValEnv {Δ} Γ η σ = ∀ {x B} → Γ ∋ x ⦂ B
  → Σ[ V ∈ Term Δ ]
      (Value V × (⟨ Δ , liftsᵗ Δ , [] ⟩ ⊢ V ⦂ B) × σ x ≡ close η `_ V)

-- such an environment is related to itself, in every world that pairs
-- its names (`fundamental𝒱`, the value form of the fundamental theorem)
refl𝒢 : ∀ {Δ Θ} {Γ : TermCtx Δ} {η : Δ ↪ᵗ Θ} {σ : Subst Θ}
  → ValEnv Γ η σ
  → ∀ k (w : PW.World k Θ Θ) → Paired w η η
  → PC.𝒢 k w (ρᴺ η η) Γ σ σ
refl𝒢 {η = η} {σ} vals k w pr x∈ with vals x∈
... | V , v , d , eq =
  substₚ (λ U → (∥ Value U ∥ ∧ ∥ Value U ∥)
                ∧ PR.𝒱 k w (ρᴺ η η) _ U U)
    (sym eq)
    ((∣ cv η `_ v ∣ , ∣ cv η `_ v ∣)
     , fundamental𝒱 v d k w η η `_ `_ pr Bound-lifts (λ ()))

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {M : Term Δ}
    {M′ : Term Δ′} {A : Ty Δ} {B : Ty Δ′} {p : Φ ⊢ A ⊑ B}
    (d : Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ′ ↪ᵗ storeR w)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (fi : FundI Φ w ηL ηM δ)
    (σL : Subst (ΔL w)) (σM : Subst (storeR w))
    (vals : ValEnv (rightCtx γ) ηM σM)
    (r : ∀ k → ℕ → Rel k) where

  -- the left returns: the middle returns, related to itself with the
  -- relations r at its names
  forward₁ : (∀ n → LS.𝒢 ≺ n γ w δ σL σM)
    → ∀ {Θ} {χs : StoreChanges (ΔL w) Θ} {V : Term Θ}
    → close ηL σL M —↠[ χs ] V → Value V
    → ∃ₚ[ Θ′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges (storeR w) Θ′ ]
        ∃ₚ[ V′ ∈ Term Θ′ ]
          (∥ close ηM σM M′ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ (∀ k → ArrivesG k (ρᴺ ηM ηM) B V′ (close ηM σM M′)))
  forward₁ g =
    open-forward d w ηL ηM δ fi σL σM (λ k → diagW (r k) (storeR w)) ηM
      σM g (λ k → diag-paired (r k) ηM)
      (λ k → refl𝒢 vals k _ (diag-paired (r k) ηM))

  -- the middle returns: related to itself, and the left returns or
  -- blames
  backward₁ : (∀ n → LS.𝒢 ≻ n γ w δ σL σM)
    → ∀ {Θ} {χs : StoreChanges (storeR w) Θ} {W : Term Θ}
    → close ηM σM M′ —↠[ χs ] W → Value W
    → (∀ k → ArrivesG k (ρᴺ ηM ηM) B W (close ηM σM M′))
      ∧ ∥ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ V ]
             ((close ηL σL M —↠[ χsᴸ ] V) × Value V))
          ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ]
               (close ηL σL M —↠[ χsᴸ ] blame)) ∥
  backward₁ g =
    open-backward d w ηL ηM δ fi σL σM (λ k → diagW (r k) (storeR w)) ηM
      σM g (λ k → diagW (r k) (storeR w))
      (λ k → diag-paired (r k) ηM)
      (λ k → refl𝒢 vals k _ (diag-paired (r k) ηM))
