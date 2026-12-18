{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastBind (res : Resizing) where

-- File Charter:
--   * The binder `ν:= T ∙ V ⟨ c ⟩` at related values
--     (notes/parametricity.md, Sections 4 and 5; `binderV`), and from
--     it the `ν̅ᶜ` case of the parametricity cast lemma (`caseν̅`).
--   * `binderV`: the left allocates (`ν-step`); the right allocates by
--     anti-reduction, and the two new names are paired with `𝒱⟦T⟧ρ`
--     (`storeA`).  The value's `∀` clause at that pair, then the lemma
--     for c at the bound store (`Reads-bind`), then weakening from
--     `⇑ B` to B (`ℰ-ren`).
--   * `caseν̅`: `β-ν̅` on each side, then `binderV` at T = ★.

open import Data.Fin as Fin using ()
open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; sym; trans)

open import Types
open import TyStore using (TyStore; store-bind)
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (ℰ-bind)
open import proof.Param.Ren res using (mkPt; ℰ-ren)
open import proof.Param.Pairs res using (storeA)
open import proof.Param.CastVar res
open import proof.Param.CastFun res using (castFrameᴾ; Cont-≡)
open import proof.LR.Frame using (cast)
open import proof.TermRename using (_≈ᶜ_; renameᵗᵐ-id; subst-right-≈)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

-- the new pair, after the left allocated
newPair-⊒L : ∀ {w : World k m n} r → newPair w r ⊒ allocL w
newPair-⊒L {m = m} {n = n} r =
  mkExt ≼-refl (≼-step ≼-refl) (⟪ m , n , r ⟫ ∷ []) refl

-- the interpretation after both allocations
ρ-new : ∀ {w : World k m n} {r} {T : Ty m} (ρ : Interp Δ m n)
  → stepᴵ (bind T) ρ ↑ᴵ newPair-⊒L {w = w} r
    ≡ wkᴵ (≼-step ≼-refl) (≼-step ≼-refl) ρ
ρ-new ρ =
  trans (wkᴵ-trans (≼-step ≼-refl) ≼-refl ≼-refl (≼-step ≼-refl) ρ)
    (wkᴵ-≡ (≼-trans (≼-step ≼-refl) ≼-refl) (≼-step ≼-refl)
      (≼-trans ≼-refl (≼-step ≼-refl)) (≼-step ≼-refl) ρ)

module _ {μ : Env∼ (suc Δ)} {S : TyStore Δ} (T : Ty Δ) {C : Ty (suc Δ)}
    {B : Ty Δ} {c : μ ⊢ C ⇝ ⇑ᵗ B} (ih : CastLemma (store-bind S T) c)
    where

  binderV : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} → Reads w ρ S
    → ∀ {μL : Env∼ (suc m)} {μR : Env∼ (suc n)}
      (eL : EnvAt (σL (extᴵ ρ)) μL μ) (eR : EnvAt (σR (extᴵ ρ)) μR μ)
    → ∀ {CL BL CR BR} {cL : μL ⊢ CL ⇝ BL} {cR : μR ⊢ CR ⇝ BR}
    → cL ≈ᶜ ren⇝ eL c → cR ≈ᶜ ren⇝ eR c
    → ∀ {TL TR V V′} → Value V → Value V′ → 𝒱 k w ρ (`∀ C) V V′
    → ℰ k w ρ B (ν:= TL ∙ V ⟨ cL ⟩) (ν:= TR ∙ V′ ⟨ cR ⟩)
  binderV zero rd eL eR qL qR v v′ h = tt
  binderV (suc k) {w = w} {ρ} rd eL eR qL qR {TL} {TR} {V} {V′} v v′
      (h₀ , hf) =
    ℰ-antiL k (ν-step v)
      (ℰ-antiR k (newPair-⊒L {w = ⌊ w ⌋} (storeA ρ T k))
        (↠-step (ν-step v′) ↠-refl)
        (ℰ-cong (sym (ρ-new {w = ⌊ w ⌋} {storeA ρ T k} {TL} ρ)) refl refl
          (snd (ℰ-ren k Fin.suc (mkPt (λ X → refl)) B)
            (ℰ-bind k (cast _) (cast _) inner
              (Cont-≡ (castFrameᴾ qL) (castFrameᴾ qR)
                (castCont c ih k (Reads-bind (Reads-⌊⌋ rd) T) eL eR))))))
    where
    inner : ℰ k (newPair ⌊ w ⌋ (storeA ρ T k)) (extᴵ ρ) C (V •) (V′ •)
    inner = ℰ-cong (cong extᴵ (wkᴵ-refl ρ))
      (cong _• (renameᵗᵐ-id V)) (cong _• (renameᵗᵐ-id V′))
      (ℰ-down k (down hf w ⊒-refl (storeA ρ T (suc k))))

-- the modes of a store read along π, under a `ν̅` binder
ν̅At : ∀ {π : Δ ⇒ʳ m} {μ₀ : Env∼ m} {μ : Env∼ Δ}
  → EnvAt π μ₀ μ → EnvAt (extᵗ π) (ν̅ᵐ μ₀) (ν̅ᵐ μ)
ν̅At {π = π} {μ₀} {μ} e = envAt (ν̅ᵐ-rename {μ = μ} {μ′ = μ₀} π (at‼ e))

module _ {μ : Env∼ Δ} {S : TyStore Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    ⦃ Anv : NonVar A ⦄ ⦃ z∈A : Fin.zero ∈ᵗ A ⦄
    {c : ν̅ᵐ μ ⊢ A ⇝ ⇑ᵗ B} {B≢★ : B ≢ ★}
    (ih : CastLemma (store-bind S ★) c) where

  caseν̅ : CastLemma S ((ν̅ᶜ c) B≢★)
  caseν̅ zero w ρ rd eL eR v v′ h = tt
  caseν̅ (suc k) w ρ rd eL eR v v′ h =
    stepBoth k (β-ν̅ ⦃ Anv = _ ⦄ ⦃ z∈A = _ ⦄ v _)
      (β-ν̅ ⦃ Anv = _ ⦄ ⦃ z∈A = _ ⦄ v′ _)
      (binderV ★ ih k (Reads-⌊⌋ rd)
        (envCong (extσL ρ) (ν̅At eL)) (envCong (extσR ρ) (ν̅At eR))
        (trans (subst-right-≈ _ _) (castCong (extσL ρ) (ν̅At eL) c))
        (trans (subst-right-≈ _ _) (castCong (extσR ρ) (ν̅At eR) c))
        v v′ (𝒱-down (`∀ A) h))
