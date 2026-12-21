{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastAll (res : Resizing) where

-- File Charter:
--   * The `∀ᶜ` and `νᶜ` cases of the parametricity cast lemma
--     (notes/parametricity.md, Section 7).  Both casts are inert, and
--     their bodies are read with variable 0 as the `∀` clause's new
--     name pair (`extᴵ`), at a lifted store (`Reads-lift`).
--   * `∀ᶜ c`: at the clause's pair, `β-∀•` on each side, then the
--     value's own clause at that pair and the lemma for c (`ℰ-bind`).
--   * `νᶜ c`: at the clause's pair, `β-ν•` on each side; the shifted
--     value is related at `⇑ A` by monotonicity and weakening (`Ren`),
--     and the lemma for c finishes.  `GenSafe c` makes the cast a
--     value.

open import Data.Fin as Fin using (zero)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (proj₁)
open import Data.Vec using (lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; sym)

open import Types
open import TyStore using (TyStore; store-lift)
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
open import proof.Param.Ren res using (mkPt; 𝒱-ren)
open import proof.Param.CastVar res
open import proof.Param.CastFun res using (castFrame; Cont-≡)
open import proof.LR.Frame using (cast)
open import proof.Consistency using (renameGenSafe; subst-left-gen-safe)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

-- the modes of a store read along π, under a binder
extAt : ∀ {π : Δ ⇒ʳ m} {μ₀ : Env∼ m} {μ : Env∼ Δ}
  → EnvAt π μ₀ μ → EnvAt (extᵗ π) (extᵐ μ₀) (extᵐ μ)
extAt {π = π} {μ₀} {μ} e =
  envAt (extᵐ-rename {μ = μ} {μ′ = μ₀} π (at‼ e))

genAt : ∀ {π : Δ ⇒ʳ m} {μ₀ : Env∼ m} {μ : Env∼ Δ}
  → EnvAt π μ₀ μ → EnvAt (extᵗ π) (genᵐ μ₀) (genᵐ μ)
genAt {π = π} {μ₀} {μ} e =
  envAt (genᵐ-rename {μ = μ} {μ′ = μ₀} π (at‼ e))

-- shifting a weakened term is weakening one step further
⇑-wk : (p : m ≼ n) (M : Term m) → ⇑ᵗᵐ (wkTm p M) ≡ wkTm (≼-step p) M
⇑-wk p M = wkTm-∘ p (≼-step ≼-refl) (≼-step p) M

-- related values, moved to a future world and shifted under a new pair
𝒱-shift : ∀ k {m′ n′} {w : World (suc k) m n} {w′ : World (suc k) m′ n′}
  (e : w′ ⊒ w) (r : Rel k) (ρ : Interp Δ m n) A {V V′}
  → 𝒱 (suc k) w ρ A V V′
  → 𝒱 k (newPair ⌊ w′ ⌋ r) (extᴵ (ρ ↑ᴵ e)) (⇑ᵗ A)
      (⇑ᵗᵐ (wkTm (leL e) V)) (⇑ᵗᵐ (wkTm (leR e) V′))
𝒱-shift k e r ρ A {V} {V′} h =
  𝒱-cong refl (sym (⇑-wk (leL e) V)) (sym (⇑-wk (leR e) V′))
    (fst (𝒱-ren k Fin.suc
      (mkPt (λ X → cong (λ ρ₀ → lookup ρ₀ X)
        (sym (extᴵ-wk (leL e) (leR e) ρ))))
      A)
      (mono𝒱 k (newPair-⊒ ⌊ e ⌋ᵉ r) ρ A (𝒱-down A h)))

------------------------------------------------------------------------
-- ∀ᶜ
------------------------------------------------------------------------

module _ {μ : Env∼ Δ} {S : TyStore Δ} {A B : Ty (suc Δ)}
    {c : extᵐ μ ⊢ A ⇝ B} (ih : CastLemma (store-lift S) c) where

  all𝒱 : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} → Reads w ρ S
    → ∀ {μL : Env∼ m} {μR : Env∼ n}
      (eL : EnvAt (σL ρ) μL μ) (eR : EnvAt (σR ρ) μR μ)
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ (`∀ A) V V′
    → 𝒱 k w ρ (`∀ B) (V ⟨ ren⇝ eL (∀ᶜ c) ⟩) (V′ ⟨ ren⇝ eR (∀ᶜ c) ⟩)
  all𝒱 zero rd eL eR v v′ h = tt
  all𝒱 (suc k) {w = w} {ρ} rd {μL} {μR} eL eR {V} {V′} v v′ (h₀ , hf) =
    all𝒱 k (Reads-⌊⌋ rd) eL eR v v′ h₀
    , up (λ {m′} {n′} w′ e r → clause w′ e r)
    where
    clause : ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w) r
      → ℰ (suc k) (newPair w′ r) (extᴵ (ρ ↑ᴵ e)) B
          (wkTm (leL e) (V ⟨ ren⇝ eL (∀ᶜ c) ⟩) •)
          (wkTm (leR e) (V′ ⟨ ren⇝ eR (∀ᶜ c) ⟩) •)
    clause w′ e r =
      stepBoth k (β-∀• (renameᵗᵐ-preserves-Value (emb p) v))
        (β-∀• (renameᵗᵐ-preserves-Value (emb q) v′))
        (ℰ-bind k (cast _) (cast _) (ℰ-down k (down hf w′ e r))
          (Cont-≡
            (castFrame (castComp {π₂ = extᵗ (wkFin p)} {ν = extᵐ νL}
              hL eL₂ (extAt eL) blame c))
            (castFrame (castComp {π₂ = extᵗ (wkFin q)} {ν = extᵐ νR}
              hR eR₂ (extAt eR) blame c))
            (castCont c ih k
              (Reads-lift (Reads-⌊⌋ (Reads-wk e rd)) (proj₁ r))
              (envComp {π₂ = extᵗ (wkFin p)} {ν = extᵐ νL}
                hL eL₂ (extAt eL))
              (envComp {π₂ = extᵗ (wkFin q)} {ν = extᵐ νR}
                hR eR₂ (extAt eR)))))
      where
      p = leL e
      q = leR e
      νL = renameEnv∼ (emb p) μL
      νR = renameEnv∼ (emb q) μR
      hL = extL p q ρ
      hR = extR p q ρ
      eL₂ = extᵐ-rename {μ = μL} {μ′ = νL} (wkFin p)
        (renameEnv∼-preserves (emb p) μL)
      eR₂ = extᵐ-rename {μ = μR} {μ′ = νR} (wkFin q)
        (renameEnv∼-preserves (emb q) μR)

  case∀ : CastLemma S (∀ᶜ c)
  case∀ k w ρ rd eL eR v v′ h =
    ℰ-val k (v 《 all 》) (v′ 《 all 》) (all𝒱 k rd eL eR v v′ h)

------------------------------------------------------------------------
-- νᶜ
------------------------------------------------------------------------

module _ {μ : Env∼ Δ} {S : TyStore Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ z∈B : zero ∈ᵗ B ⦄
    {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ B} {A≢★ : A ≢ ★} (safe : GenSafe c)
    (ih : CastLemma (store-lift S) c) where

  -- the renamed body is still safe
  safeAt : ∀ {π : Δ ⇒ʳ m} {μ₀ : Env∼ m} (e : EnvAt π μ₀ μ)
    → GenSafe (subst-left-⇝ (renameᵗ-shift π A) (ren⇝ (genAt e) c))
  safeAt {π = π} e = subst-left-gen-safe (renameᵗ-shift π A)
    (renameGenSafe (extᵗ π) (at‼ (genAt e)) safe)

  ν𝒱 : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} → Reads w ρ S
    → ∀ {μL : Env∼ m} {μR : Env∼ n}
      (eL : EnvAt (σL ρ) μL μ) (eR : EnvAt (σR ρ) μR μ)
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
    → 𝒱 k w ρ (`∀ B)
        (V ⟨ ren⇝ eL ((νᶜ c) A≢★) ⟩) (V′ ⟨ ren⇝ eR ((νᶜ c) A≢★) ⟩)
  ν𝒱 zero rd eL eR v v′ h = tt
  ν𝒱 (suc k) {w = w} {ρ} rd {μL} {μR} eL eR {V} {V′} v v′ h =
    ν𝒱 k (Reads-⌊⌋ rd) eL eR v v′ (𝒱-down A h)
    , up (λ {m′} {n′} w′ e r → clause w′ e r)
    where
    clause : ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w) r
      → ℰ (suc k) (newPair w′ r) (extᴵ (ρ ↑ᴵ e)) B
          (wkTm (leL e) (V ⟨ ren⇝ eL ((νᶜ c) A≢★) ⟩) •)
          (wkTm (leR e) (V′ ⟨ ren⇝ eR ((νᶜ c) A≢★) ⟩) •)
    clause w′ e r =
      stepBoth k (β-ν• ⦃ Bnv = _ ⦄ ⦃ z∈B = _ ⦄ wv _)
        (β-ν• ⦃ Bnv = _ ⦄ ⦃ z∈B = _ ⦄ wv′ _)
        (ℰ-cong refl
          (sym (castCompˡ {π₂ = extᵗ (wkFin p)} {ν = genᵐ νL}
            hL eL₂ (genAt eL) (⇑ᵗᵐ (wkTm p V)) c (renameᵗ-shift (σL ρ) A)
            (renameᵗ-shift (wkFin p) (renameᵗ (σL ρ) A))))
          (sym (castCompˡ {π₂ = extᵗ (wkFin q)} {ν = genᵐ νR}
            hR eR₂ (genAt eR) (⇑ᵗᵐ (wkTm q V′)) c (renameᵗ-shift (σR ρ) A)
            (renameᵗ-shift (wkFin q) (renameᵗ (σR ρ) A))))
          (ih k _ (extᴵ (ρ ↑ᴵ e))
            (Reads-lift (Reads-⌊⌋ (Reads-wk e rd)) (proj₁ r))
            (envComp {π₂ = extᵗ (wkFin p)} {ν = genᵐ νL} hL eL₂ (genAt eL))
            (envComp {π₂ = extᵗ (wkFin q)} {ν = genᵐ νR} hR eR₂ (genAt eR))
            (renameᵗᵐ-preserves-Value wk↪ᵗ wv)
            (renameᵗᵐ-preserves-Value wk↪ᵗ wv′)
            (𝒱-shift k e (proj₁ r) ρ A h)))
      where
      p = leL e
      q = leR e
      νL = renameEnv∼ (emb p) μL
      νR = renameEnv∼ (emb q) μR
      wv = renameᵗᵐ-preserves-Value (emb p) v
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      hL = extL p q ρ
      hR = extR p q ρ
      eL₂ = genᵐ-rename {μ = μL} {μ′ = νL} (wkFin p)
        (renameEnv∼-preserves (emb p) μL)
      eR₂ = genᵐ-rename {μ = μR} {μ′ = νR} (wkFin q)
        (renameEnv∼-preserves (emb q) μR)

  caseν : CastLemma S ((νᶜ c) A≢★)
  caseν k w ρ rd eL eR v v′ h =
    ℰ-val k (v 《 νᵥ ⦃ _ ⦄ ⦃ _ ⦄ _ (safeAt eL) 》)
      (v′ 《 νᵥ ⦃ _ ⦄ ⦃ _ ⦄ _ (safeAt eR) 》)
      (ν𝒱 k rd eL eR v v′ h)
