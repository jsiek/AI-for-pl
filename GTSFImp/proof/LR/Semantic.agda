module proof.LR.Semantic where

-- File Charter:
--   * The semantic judgment of the fundamental lemma (notes/logrel-dgg.md,
--     Sections 6.8 and 7, "Compatibility lemmas"): open terms related
--     at every direction, stage, world, interpretation of the fundamental
--     lemma's kind, and pair of related closing substitutions.
--   * Closing (`close`): the term's type variables are renamed into the
--     store (left: `ηL` into the left store; right: `ηR` into the right
--     store, the right terms' context), then values are substituted for
--     its term variables.
--   * The fundamental lemma's interpretations (`FundI`, Section 6.4):
--     every type variable is a store variable, `＇ ηL X` on the left and
--     the store variable `ηR Y` read in the right scope; every leaf is a
--     syntactic entry; a paired variable's store variable is tagged by
--     its right partner with that entry, a left-only one by no right
--     variable (`(nothing , entry)`, notes/logrel-dgg.md, "`LamOnly`
--     generalized").  So `★` reads a value injected at X's store
--     variable through X's own leaf.
--   * Related closing substitutions (`𝒢`): at every variable of γ, two
--     values related at its precision, the right one typed.
--   * The judgment also types the right term (`typedR`), in the right
--     context of γ with Δ′'s variables in the store and bound to nothing
--     (`liftsᵗ`): an application's argument needs it, since the function
--     clause takes typed right arguments only (Section 7, "Typing the
--     right"), and typing is not unique (`ƛ` is unannotated).
--   * The reflexive term context (`reflCtx`): each variable at the
--     reflexive precision of its type (`reflᵖ`).

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import Types
open import TyStore using (TyStore; store-empty; store-lift)
open import TermCtx using (TermCtx)
import TermCtx
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import CastTerms using (Term; Subst; Value; subst; renameᵗᵐ; _⊢_⦂_;
  ⟨_,_,_⟩)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Desc using (Entry; entryTy; RSealed)
open import proof.LR.World
open import proof.LR.Relation

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Closing a term
------------------------------------------------------------------------

-- rename the type variables into the store, then substitute values
close : ∀ {Θ} → Δ ↪ᵗ Θ → Subst Θ → Term Δ → Term Θ
close η σ M = subst σ (renameᵗᵐ η M)

------------------------------------------------------------------------
-- The fundamental lemma's interpretations
------------------------------------------------------------------------

record FundI (Φ : Corr Δ Δ′) (w : World) (ηL : Δ ↪ᵗ ΔL w)
    (ηR : Δ′ ↪ᵗ storeR w) (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) : Set₁ where
  field
    ent : TyVar Δ → Entry (ΔL w) (ΔR w)
    δl≡ : ∀ X → δl δ X ≡ ＇ toRenameᵗ ηL X
    δr≡ : ∀ Y → δr δ Y ≡ ＇ toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y)
    leaf≡ : ∀ X → leaf δ X ≡ syn (ent X)
    tagP : ∀ {X Y} → Φ ∋ X ↔ Y
      → tag w (toRenameᵗ ηL X)
        ≡ (just (toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y)) , ent X)
    tagO : ∀ {X} → Φ ∋ X only → tag w (toRenameᵗ ηL X) ≡ (nothing , ent X)
    -- an entry's outermost seal is the variable's store variable, and a
    -- paired variable's is right-sealed by its partner's: an entry is a
    -- well-formed descriptor's (`WFDesc`, for the type applications)
    entL : ∀ X → entryTy (ent X) ≡ ＇ toRenameᵗ ηL X
    rsealP : ∀ {X Y} → Φ ∋ X ↔ Y
      → RSealed (ent X) (＇ toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y))
    -- no right variable is an orphan: the program binds none
    noOrphan : ∀ {Y} → Φ ∋ Y orphan → ⊥

open FundI public

------------------------------------------------------------------------
-- Related closing substitutions
------------------------------------------------------------------------

𝒢 : Dir → ℕ → {Φ : Corr Δ Δ′} → PrecCtx Φ → (w : World)
  → Interp Δ Δ′ (ΔL w) (ΔR w) → Subst (ΔL w) → Subst (storeR w) → Set
𝒢 d n γ w δ σL σR = ∀ {x A B p} → γ ∋ᵖ x ⦂ ⟪ A , B , p ⟫
  → Value (σL x) × Value (σR x) × 𝒱ᵀ d n p w δ (σL x) (σR x)

------------------------------------------------------------------------
-- The right typing context
------------------------------------------------------------------------

-- Δ′'s variables, bound to nothing
liftsᵗ : ∀ Θ → TyStore Θ
liftsᵗ zero = store-empty
liftsᵗ (suc Θ) = store-lift (liftsᵗ Θ)

rightCtx : {Φ : Corr Δ Δ′} → PrecCtx Φ → TermCtx Δ′
rightCtx = map rightTy

------------------------------------------------------------------------
-- Reflexive term contexts
------------------------------------------------------------------------

reflCtx : TermCtx Δ → PrecCtx (diag Δ)
reflCtx = map (λ A → ⟪ A , A , reflᵖ A ⟫)

refl∋ : ∀ {Γ : TermCtx Δ} {x A}
  → Γ TermCtx.∋ x ⦂ A → reflCtx Γ ∋ᵖ x ⦂ ⟪ A , A , reflᵖ A ⟫
refl∋ TermCtx.Z = Zᵖ
refl∋ (TermCtx.S x∈) = Sᵖ (refl∋ x∈)

refl-lift : (Γ : TermCtx Δ) → LiftPair (reflCtx Γ) (reflCtx (TermCtx.⇑ᶜ Γ))
refl-lift [] = lp-[]
refl-lift (A ∷ Γ) = lp-∷ (refl-lift Γ)

rightCtx-refl : (Γ : TermCtx Δ) → rightCtx (reflCtx Γ) ≡ Γ
rightCtx-refl [] = refl
rightCtx-refl (A ∷ Γ) = cong (A ∷_) (rightCtx-refl Γ)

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
