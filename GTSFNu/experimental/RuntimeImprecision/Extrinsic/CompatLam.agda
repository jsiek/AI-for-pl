module experimental.RuntimeImprecision.Extrinsic.CompatLam where

-- File Charter:
--   * `proof.LR.CompatLam` over runtime imprecision: the compatibility
--     lemma for `Λ⊑Λ`.  The pair clause gives the new names α, β and the
--     entry; both sides step by `β-Λ•`, and the bodies are related by the
--     premise's judgment in `pairW w′ np t`.  The producer's tag t of α is
--     the entry behind a right tag at β, which `FundI.tagP` asks of a
--     paired variable.

open import Data.Fin using (suc)
open import Data.Nat using (_≤_) renaming (suc to sucℕ)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Types
open import TyStore using (store-lift)
open import Consistency using (keep; _∘↪_)
open import CastTerms using (Value; Λ_; renameᵗᵐ; liftˢ; ⟨_,_,_⟩; ⊢Λ; _⊢_⦂_)
import CastTerms as CT
open import Reduction using (β-Λ•)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.PrecisionSubst using (wk-pairᴿ; renᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.SubstLemma using (to; from)
open import proof.LR.Semantic using (liftsᵗ)
open import proof.LR.CompatSubst using (close-Λ)
open import proof.LR.CompatLam using (wk-var; rightCtx-pair; liftPair-∋)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import experimental.RuntimeImprecision.Extrinsic.Clauses using (Pair;
  pair⇔)
open import experimental.RuntimeImprecision.Extrinsic.Semantic
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (ℰᵍ-≡;
  Typedᴿ-≡)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.SubstLemma using (𝒱-ren;
  RenI)
open import experimental.RuntimeImprecision.Extrinsic.Reveal using (ℰ-⤳; pure)
open import experimental.RuntimeImprecision.Extrinsic.CompatBase

private
  variable
    Δ Δ′ : TyCtx

compat-Λ⊑Λ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (pair Φ)}
    {V V′ A B p}
  → LiftPair γ γ′ → Value V → Value V′
  → pair Φ ∣ γ′ ⊨ V ⊑ V′ ⦂ A ⊑ B ∶ p
  → Φ ∣ γ ⊨ Λ V ⊑ Λ V′ ⦂ `∀ A ⊑ `∀ B ∶ ∀⊑∀ p
typedR (compat-Λ⊑Λ {Δ′ = Δ′} {V′ = V′} {B = B} lp v v′ h) =
  ⊢Λ v′ (subst (λ Γ → ⟨ sucℕ Δ′ , store-lift (liftsᵗ Δ′) , Γ ⟩ ⊢ V′ ⦂ B)
    (rightCtx-pair lp) (typedR h))
run (compat-Λ⊑Λ {Φ = Φ} {γ} {γ′} {V} {V′} {A} {B} {p} lp v v′ h)
    d n w ηL ηR δ f σL σR G =
  ℰ-value d n (∀⊑∀ p) w (Λ vL) (Λ vR) (from (pair⇔ d n p w) clause)
  where
  bodyL = CT.subst (liftˢ σL) (renameᵗᵐ (keep ηL) V)
  bodyR = CT.subst (liftˢ σR) (renameᵗᵐ (keep ηR) V′)

  vL : Value bodyL
  vL = subst-preserves-Value (liftˢ σL)
    (renameᵗᵐ-preserves-Value (keep ηL) v)

  vR : Value bodyR
  vR = subst-preserves-Value (liftˢ σR)
    (renameᵗᵐ-preserves-Value (keep ηR) v′)

  clause : Pair d n p w δ (Λ bodyL) (Λ bodyR)
  clause {w′} e {n′} le np =
    tg , ℰ-⤳ d n′ p w₁ (pure β-Λ•) (pure β-Λ•) inner
    where
    tg : Entry (sucℕ (ΔL w′)) (ΔRᴺ np)
    tg = tagE (entryᴺ np) (βᴺ np)

    w₁ = pairW w′ np tg
    e₁ = pairW⊒ w′ np tg
    ηL′ = ρL e ∘↪ ηL
    ηR′ = ρS e ∘↪ ηR
    δ′ = (δ ↑ᴵ e) ↑ᴾ np
    δ₁ = extPairI (entryᴺ np) (＇ βᴺ np) δ′

    -- the body's interpretation: the new pair, tagged by tg
    f₁ : FundI (pair Φ) w₁ (keep ηL′) (keep ηR′) δ₁
    f₁ = FundI-pair (FundI-↑ (FundI-↑ f e) e₁) (keep ηL′) (keep ηR′)
      (wk-var ηL′) (wk-var ηR′) (entryᴺ np) refl refl refl
      (⊢sealᴸ (⊢sealᴿ (Dᴺ-ok np)))

    σL₁ = λ x → CT.⇑ᵗᵐ (renameᵗᵐ (ρL e) (σL x))
    σR₁ = λ x → CT.⇑ᵗᵐ (renameᵗᵐ (ρS e) (σR x))

    renV : RenI (wk-pairᴿ {Ψ = Φ}) δ′ δ₁
    renV = record { rr≡ = λ Y → refl ; rleaf = λ X → refl }

    -- the closing substitutions, in the new world
    G₁ : 𝒢 d n′ γ′ w₁ δ₁ σL₁ σR₁
    G₁ {p = q′} x∈′ with liftPair-∋ lp x∈′
    G₁ {p = q′} x∈′ | A₀ , B₀ , q , x∈ , refl , refl
        with 𝒢-down d le (𝒢-mono d n e₁ (𝒢-mono d n e G)) x∈
    G₁ {p = q′} x∈′ | A₀ , B₀ , q , x∈ , refl , refl | vl , vr , t , a =
      vl , vr , Typedᴿ-≡ (sym (substᵗ-rename (δr δ₁) suc B₀)) t ,
      subst (λ q₁ → 𝒱 d n′ q₁ w₁ δ₁ _ _) (⊑-unique (renᵖ wk-pairᴿ q) q′)
        (to (𝒱-ren d n′ (wk-pairᴿ {Ψ = Φ}) q w₁ renV)
          a)

    -- the bodies, by the premise
    inner : ℰ d n′ p w₁ δ₁ (renameᵗᵐ (keep (ρL e)) bodyL)
      (renameᵗᵐ (keep (ρS e)) bodyR)
    inner =
      ℰᵍ-≡ (sym (close-Λ (ρL e) ηL σL V)) (sym (close-Λ (ρS e) ηR σR V′))
        (run h d n′ w₁ (keep ηL′) (keep ηR′) δ₁ f₁ σL₁ σR₁ G₁)
