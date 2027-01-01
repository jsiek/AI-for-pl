module proof.LR.CompatLam where

-- File Charter:
--   * The compatibility lemma for the rule `Λ⊑Λ` of
--     `proof.LR.CastPrecision`.  The left-only `Λ⊑` is in
--     `proof.LR.CompatLamOnly`.
--   * The pair clause gives the new names α, β and the entry; both sides
--     step by `β-Λ•`, `(Λ V) • —→ V`, allocating nothing, and the bodies
--     are related by the premise's judgment in `pairW w′ np t`, with the
--     bound variable read as α against β.  The producer's tag t of α is
--     the entry behind a right tag at β, which `FundI.tagP` asks of a
--     paired variable.
--   * The closing substitutions move to the new world (`𝒢-mono`), their
--     precisions weakened past the bound variable (`𝒱-ren` at
--     `wk-pairᴿ`).

open import Data.Fin using (suc)
open import Data.Nat using (_≤_; ℕ; _≤′_) renaming (suc to sucℕ; zero to zeroℕ)
open import Data.Product using (_,_; Σ-syntax; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst;
  trans; cong)
open import Types
open import TyStore using (store-lift)
open import Consistency using (keep; _∘↪_; _↪ᵗ_; toRenameᵗ; wk↪ᵗ; toRenameᵗ-∘)
open import CastTerms using (Value; Λ_; renameᵗᵐ; liftˢ; ⟨_,_,_⟩; ⊢Λ; _⊢_⦂_)
import CastTerms as CT
open import Reduction using (β-Λ•)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-wk-eq)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import Data.List using (_∷_)
open import TermCtx using (renameCtx)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.PrecisionSubst using (wk-pairᴿ; renᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.Iff using (to; from)
open import proof.LR.Semantic
open import proof.LR.CompatSubst using (close-Λ)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Clauses using (Pair; pair⇔)
open import proof.LR.InterpProps using (ℰᵍ-≡; Typedᴿ-≡)
open import proof.LR.Expression using (ℰ-value)
open import proof.LR.SubstLemma using (𝒱-ren; RenI; rr≡; rleaf)
open import proof.LR.Reveal using (ℰ-⤳; pure)
open import proof.LR.CompatBase

private
  variable
    Δ Δ′ : TyCtx

-- a store variable read under a weakening, past a new variable 0
wk-var : ∀ {Θ Θ′} (η : Θ ↪ᵗ Θ′) X
  → toRenameᵗ (keep η) (suc X) ≡ toRenameᵗ (wk↪ᵗ ∘↪ η) X
wk-var η X = sym (trans (toRenameᵗ-∘ wk↪ᵗ η X) (toRename-wk-eq _))

------------------------------------------------------------------------
-- Contexts under a `Λ` on both sides
------------------------------------------------------------------------

rightCtx-pair : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (pair Φ)}
  → LiftPair γ γ′ → rightCtx γ′ ≡ renameCtx suc (rightCtx γ)
rightCtx-pair lp-[] = refl
rightCtx-pair (lp-∷ lp) = cong (_ ∷_) (rightCtx-pair lp)

-- a variable of the context under the `Λ`, read before it
liftPair-∋ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (pair Φ)}
  → LiftPair γ γ′ → ∀ {x A′ B′ q′} → γ′ ∋ᵖ x ⦂ ⟪ A′ , B′ , q′ ⟫
  → Σ[ A ∈ Ty Δ ] Σ[ B ∈ Ty Δ′ ] Σ[ q ∈ Φ ⊢ A ⊑ B ]
      (γ ∋ᵖ x ⦂ ⟪ A , B , q ⟫ × A′ ≡ ⇑ᵗ A × B′ ≡ ⇑ᵗ B)
liftPair-∋ (lp-∷ {A = A} {B} {p} lp) Zᵖ = A , B , p , Zᵖ , refl , refl
liftPair-∋ (lp-∷ lp) (Sᵖ x∈) with liftPair-∋ lp x∈
liftPair-∋ (lp-∷ lp) (Sᵖ x∈) | A , B , q , y∈ , eA , eB =
  A , B , q , Sᵖ y∈ , eA , eB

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
