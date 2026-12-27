module experimental.RuntimeImprecision.Extrinsic.Semantic where

-- File Charter:
--   * `proof.LR.Semantic` over runtime imprecision: the semantic
--     judgment of the fundamental lemma, open terms related at every
--     direction, stage, world, interpretation of the fundamental lemma's
--     kind, and pair of related closing substitutions.
--   * The fundamental lemma's interpretations (`FundI`): X's leaf is the
--     entry of the left store name `ηL X`, Y is read as the right store
--     name `ηR Y`, and the name's tag in the world is X's leaf, behind a
--     right tag if X is paired.  So `★` reads a value injected at X's
--     store name through X's own leaf.  The leaves are typed (`δ ⊨ Φ`).
--     Example: at `X ⊑ Y` with leaf `sealᴸ α A (sealᴿ D β B)`, the tag
--     of α is `sealᴸ α A (tagᴿ (sealᴿ D β B) β)`.

open import Data.Nat using (ℕ)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import CastTerms using (Term; Subst; Value; _⊢_⦂_; ⟨_,_,_⟩)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Relation using (Dir)
open import proof.LR.Semantic using (close; liftsᵗ; rightCtx)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- The fundamental lemma's interpretations
------------------------------------------------------------------------

record FundI (Φ : Corr Δ Δ′) (w : World) (ηL : Δ ↪ᵗ ΔL w)
    (ηR : Δ′ ↪ᵗ storeR w) (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) : Set₁ where
  field
    δl≡ : ∀ X → δl δ X ≡ ＇ toRenameᵗ ηL X
    δr≡ : ∀ Y → δr δ Y ≡ ＇ toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y)
    tagP : ∀ {X Y} → Φ ∋ X ↔ Y
      → tag w (toRenameᵗ ηL X)
        ≡ tagE (leaf δ X) (toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y))
    tagO : ∀ {X} → Φ ∋ X only → tag w (toRenameᵗ ηL X) ≡ leaf δ X
    ok : δ ⊨ Φ

open FundI public

------------------------------------------------------------------------
-- Related closing substitutions
------------------------------------------------------------------------

𝒢 : Dir → ℕ → {Φ : Corr Δ Δ′} → PrecCtx Φ → (w : World)
  → Interp Δ Δ′ (ΔL w) (ΔR w) → Subst (ΔL w) → Subst (storeR w) → Set₁
𝒢 d n γ w δ σL σR = ∀ {x A B p} → γ ∋ᵖ x ⦂ ⟪ A , B , p ⟫
  → Value (σL x) × Value (σR x) × 𝒱ᵀ d n p w δ (σL x) (σR x)

------------------------------------------------------------------------
-- The semantic judgment
------------------------------------------------------------------------

infix 4 _∣_⊨_⊑_⦂_⊑_∶_

record _∣_⊨_⊑_⦂_⊑_∶_ (Φ : Corr Δ Δ′) (γ : PrecCtx Φ) (M : Term Δ)
    (M′ : Term Δ′) (A : Ty Δ) (B : Ty Δ′) (p : Φ ⊢ A ⊑ B) : Set₁ where
  field
    typedR : ⟨ Δ′ , liftsᵗ Δ′ , rightCtx γ ⟩ ⊢ M′ ⦂ B
    run : ∀ d n w (ηL : Δ ↪ᵗ ΔL w) (ηR : Δ′ ↪ᵗ storeR w)
        (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) → FundI Φ w ηL ηR δ
      → ∀ σL σR → 𝒢 d n γ w δ σL σR
      → ℰ d n p w δ (close ηL σL M) (close ηR σR M′)

open _∣_⊨_⊑_⦂_⊑_∶_ public
