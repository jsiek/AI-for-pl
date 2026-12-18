{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastFun (res : Resizing) where

-- File Charter:
--   * The function case of the parametricity cast lemma
--     (notes/parametricity.md, Section 7): from the lemma at the domain
--     cast c (at the flipped modes) and at the codomain cast d, the
--     lemma at `c ↦ d`.
--   * The cast value is inert; applying it is one `β-⇒` step on each
--     side, then the domain cast on the argument, the application, and
--     the codomain cast on the result (`ℰ-bind` twice).  In a future
--     world the casts are renamed again (`castComp`).

open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym)

open import Types
open import TyStore using (TyStore)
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
open import proof.Param.Bind res using (Cont; ℰ-bind)
open import proof.Param.Compat res using (Cont-app₂)
open import proof.Param.CastVar res
open import proof.LR.Frame using (Frame; cast; app₂)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermRename using (_≈ᶜ_)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

-- the frames of two casts that agree on one term
castFrame : ∀ {μ₁ μ₂ : Env∼ m} {A₁ B₁ A₂ B₂ : Ty m} {M : Term m}
  {c₁ : μ₁ ⊢ A₁ ⇝ B₁} {c₂ : μ₂ ⊢ A₂ ⇝ B₂}
  → M ⟨ c₁ ⟩ ≡ M ⟨ c₂ ⟩ → cast c₁ ≡ cast c₂
castFrame refl = refl

castFrameᴾ : ∀ {μ : Env∼ m} {A₁ B₁ A₂ B₂ : Ty m}
  {c₁ : μ ⊢ A₁ ⇝ B₁} {c₂ : μ ⊢ A₂ ⇝ B₂} → c₁ ≈ᶜ c₂ → cast c₁ ≡ cast c₂
castFrameᴾ refl = refl

Cont-≡ : ∀ {w : World k m n} {ρ : Interp Δ m n} {A B}
  {F₁ F₂ : Frame m} {F₁′ F₂′ : Frame n}
  → F₁ ≡ F₂ → F₁′ ≡ F₂′ → Cont k w ρ A B F₂ F₂′ → Cont k w ρ A B F₁ F₁′
Cont-≡ refl refl h = h

-- the modes of a store read along π, flipped
flipAt : ∀ {π : Δ ⇒ʳ m} {μ₀ : Env∼ m} {μ : Env∼ Δ}
  → EnvAt π μ₀ μ → EnvAt π (flipᵐ μ₀) (flipᵐ μ)
flipAt {π = π} {μ₀} {μ} e =
  envAt (flip-rename-env {μ = μ} {μ′ = μ₀} π (at‼ e))

module _ {μ : Env∼ Δ} {S : TyStore Δ} {A A′ B B′ : Ty Δ}
    {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
    (ihc : CastLemma S c) (ihd : CastLemma S d) where

  fun𝒱 : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} → Reads w ρ S
    → ∀ {μL : Env∼ m} {μR : Env∼ n}
      (eL : EnvAt (σL ρ) μL μ) (eR : EnvAt (σR ρ) μR μ)
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ (A ⇒ B) V V′
    → 𝒱 k w ρ (A′ ⇒ B′) (V ⟨ ren⇝ eL (c ↦ d) ⟩) (V′ ⟨ ren⇝ eR (c ↦ d) ⟩)
  fun𝒱 zero rd eL eR v v′ h = tt
  fun𝒱 (suc k) {w = w} {ρ} rd {μL} {μR} eL eR {V} {V′} v v′ (h₀ , hf) =
    fun𝒱 k (Reads-⌊⌋ rd) eL eR v v′ h₀
    , up (λ {m′} {n′} w′ e W W′ u u′ hW → app w′ e u u′ hW)
    where
    app : ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
      {W : Term m′} {W′ : Term n′} → Value W → Value W′
      → 𝒱 (suc k) w′ (ρ ↑ᴵ e) A′ W W′
      → ℰ (suc k) w′ (ρ ↑ᴵ e) B′
          (wkTm (leL e) (V ⟨ ren⇝ eL (c ↦ d) ⟩) · W)
          (wkTm (leR e) (V′ ⟨ ren⇝ eR (c ↦ d) ⟩) · W′)
    app w′ e {W} {W′} u u′ hW =
      stepBoth k (β-⇒ wv u) (β-⇒ wv′ u′)
        (ℰ-bind k (cast _) (cast _)
          (ℰ-bind k (app₂ _ wv) (app₂ _ wv′) arg
            (Cont-app₂ k ⌊ w′ ⌋ (ρ ↑ᴵ e) wv wv′
              (𝒱-down (A ⇒ B) (mono𝒱 (suc k) e ρ (A ⇒ B) (h₀ , hf)))))
          out)
      where
      p = leL e
      q = leR e
      wv = renameᵗᵐ-preserves-Value (emb p) v
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      hL = wkL p q ρ
      hR = wkR p q ρ
      νL = renameEnv∼ (emb p) μL
      νR = renameEnv∼ (emb q) μR
      pL = renameEnv∼-preserves (emb p) μL
      pR = renameEnv∼-preserves (emb q) μR
      fL = flip-rename-env {μ = μL} {μ′ = νL} (wkFin p) pL
      fR = flip-rename-env {μ = μR} {μ′ = νR} (wkFin q) pR
      rd′ = Reads-⌊⌋ (Reads-wk e rd)
      arg : ℰ k ⌊ w′ ⌋ (ρ ↑ᴵ e) A
        (W ⟨ rename⇝ {μ′ = flipᵐ νL} (wkFin p) fL (ren⇝ (flipAt eL) c) ⟩)
        (W′ ⟨ rename⇝ {μ′ = flipᵐ νR} (wkFin q) fR (ren⇝ (flipAt eR) c) ⟩)
      arg = ℰ-cong refl
        (sym (castComp {π₂ = wkFin p} {ν = flipᵐ νL} hL fL (flipAt eL) W c))
        (sym (castComp {π₂ = wkFin q} {ν = flipᵐ νR} hR fR (flipAt eR) W′ c))
        (ihc k ⌊ w′ ⌋ (ρ ↑ᴵ e) rd′
          (envComp {π₂ = wkFin p} {ν = flipᵐ νL} hL fL (flipAt eL))
          (envComp {π₂ = wkFin q} {ν = flipᵐ νR} hR fR (flipAt eR)) u u′
          (𝒱-down A′ hW))
      out : Cont k ⌊ w′ ⌋ (ρ ↑ᴵ e) B B′
        (cast (rename⇝ {μ′ = νL} (wkFin p) pL (ren⇝ eL d)))
        (cast (rename⇝ {μ′ = νR} (wkFin q) pR (ren⇝ eR d)))
      out = Cont-≡
        (castFrame (castComp {π₂ = wkFin p} {ν = νL} hL pL eL blame d))
        (castFrame (castComp {π₂ = wkFin q} {ν = νR} hR pR eR blame d))
        (castCont d ihd k rd′ (envComp {π₂ = wkFin p} {ν = νL} hL pL eL)
          (envComp {π₂ = wkFin q} {ν = νR} hR pR eR))

  caseFun : CastLemma S (c ↦ d)
  caseFun k w ρ rd eL eR v v′ h =
    ℰ-val k (v 《 fun 》) (v′ 《 fun 》) (fun𝒱 k rd eL eR v v′ h)
