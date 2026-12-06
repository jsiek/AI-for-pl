{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastFun (res : Resizing) where

-- File Charter:
--   * The function case of the parametricity cast lemma
--     (notes/parametricity.md, Section 8, step 5): from the lemma at
--     the domain cast c (at the flipped environments) and at the
--     codomain cast d, the lemma at `c ↦ d`.
--   * The cast value is inert; applying it is one `β-⇒` step on each
--     side, then the domain cast on the argument, the application, and
--     the codomain cast on the result (`ℰ-bind` twice).  The casts in a
--     future world are renamings of the closings (`rns`), read by
--     `Reads-wk`.

open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym)

open import Types
open import Consistency
open import CastTerms hiding (subst)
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
open import proof.LR.Frame using (cast; app₂)
open import proof.LR.CastSubst using (_≅ᶜ_; hrefl; ≅ᶜ-⟨⟩; rns;
  ren-after; renAfter)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

-- continuations at casts equal across their indices
Cont-≅ : ∀ {w : World k m n} {ρ : Interp Δ m n} {A B}
  {μ₁ μ₂ : Env∼ m} {μ₁′ μ₂′ : Env∼ n} {A₁ B₁ A₂ B₂ : Ty m}
  {A₁′ B₁′ A₂′ B₂′ : Ty n}
  {c₁ : μ₁ ⊢ A₁ ∼ B₁} {c₂ : μ₂ ⊢ A₂ ∼ B₂}
  {c₁′ : μ₁′ ⊢ A₁′ ∼ B₁′} {c₂′ : μ₂′ ⊢ A₂′ ∼ B₂′}
  → c₁ ≅ᶜ c₂ → c₁′ ≅ᶜ c₂′
  → Cont k w ρ A B (cast c₂) (cast c₂′) → Cont k w ρ A B (cast c₁) (cast c₁′)
Cont-≅ hrefl hrefl h = h

module _ {μ : Env∼ Δ} {A A′ B B′ : Ty Δ}
    {c : flipᵐ μ ⊢ A′ ∼ A} {d : μ ⊢ B ∼ B′}
    (ihc : CastLemma c) (ihd : CastLemma d) where

  fun𝒱 : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
    → Reads w ρ sL sR → ∀ {V V′} → Value V → Value V′
    → 𝒱 k w ρ (A ⇒ B) V V′
    → 𝒱 k w ρ (A′ ⇒ B′) (V ⟨ subst∼ sL (c ↦ d) ⟩) (V′ ⟨ subst∼ sR (c ↦ d) ⟩)
  fun𝒱 zero r v v′ h = tt
  fun𝒱 (suc k) {w = w} {ρ} {νL} {νR} {sL = sL} {sR} r {V} {V′} v v′
      (h₀ , hf) =
    fun𝒱 k (Reads-⌊⌋ r) v v′ h₀
    , up (λ {m′} {n′} w′ e W W′ u u′ hW → app w′ e u u′ hW)
    where
    app : ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
      {W : Term m′} {W′ : Term n′} → Value W → Value W′
      → 𝒱 (suc k) w′ (ρ ↑ᴵ e) A′ W W′
      → ℰ (suc k) w′ (ρ ↑ᴵ e) B′
          (wkTm (leL e) (V ⟨ subst∼ sL (c ↦ d) ⟩) · W)
          (wkTm (leR e) (V′ ⟨ subst∼ sR (c ↦ d) ⟩) · W′)
    app w′ e {W} {W′} u u′ hW =
      ℰ-antiL k (pure-step (β-⇒ wv u))
        (ℰ-antiR k ⊒-refl (↠-step (pure-step (β-⇒ wv′ u′)) ↠-refl)
          (ℰ-cong (sym (wkᴵ-refl _)) refl refl
            (ℰ-bind k (cast _) (cast _)
              (ℰ-bind k (app₂ _ wv) (app₂ _ wv′) arg
                (Cont-app₂ k ⌊ w′ ⌋ (ρ ↑ᴵ e) wv wv′
                  (𝒱-down (A ⇒ B) (mono𝒱 (suc k) e ρ (A ⇒ B) (h₀ , hf)))))
              out)))
      where
      p = leL e
      q = leR e
      wv = renameᵗᵐ-preserves-Value (emb p) v
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      fL = flip-rename-env {μ = νL} {μ′ = renameEnv∼ (emb p) νL} (wkFin p)
        (envL p νL)
      fR = flip-rename-env {μ = νR} {μ′ = renameEnv∼ (emb q) νR} (wkFin q)
        (envL q νR)
      arg : ℰ k ⌊ w′ ⌋ (ρ ↑ᴵ e) A
        (W ⟨ rename∼ (wkFin p) fL (subst∼ (flip-SubstEnv∼ sL) c) ⟩)
        (W′ ⟨ rename∼ (wkFin q) fR (subst∼ (flip-SubstEnv∼ sR) c) ⟩)
      arg = ℰ-cong refl
        (sym (≅ᶜ-⟨⟩ W (rns (wkFin p) fL
          (ren-after _ fL (flip-SubstEnv∼ sL)) c)))
        (sym (≅ᶜ-⟨⟩ W′ (rns (wkFin q) fR
          (ren-after _ fR (flip-SubstEnv∼ sR)) c)))
        (ihc k ⌊ w′ ⌋ (ρ ↑ᴵ e) _ _
          (Reads-⌊⌋ (Reads-wk e fL fR (Reads-flip r))) u u′
          (𝒱-down A′ hW))
      out : Cont k ⌊ w′ ⌋ (ρ ↑ᴵ e) B B′
        (cast (rename∼ (wkFin p) (envL p νL) (subst∼ sL d)))
        (cast (rename∼ (wkFin q) (envL q νR) (subst∼ sR d)))
      out = Cont-≅
        (rns (wkFin p) (envL p νL) (ren-after _ (envL p νL) sL) d)
        (rns (wkFin q) (envL q νR) (ren-after _ (envL q νR) sR) d)
        (castCont d ihd k
          (Reads-⌊⌋ (Reads-wk e (envL p νL) (envL q νR) r)))

  caseFun : CastLemma (c ↦ d)
  caseFun k w ρ sL sR r v v′ h =
    ℰ-val k (v 《 fun 》) (v′ 《 fun 》) (fun𝒱 k r v v′ h)
