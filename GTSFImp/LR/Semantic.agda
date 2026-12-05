module LR.Semantic where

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

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import TyStore using (TyStore; store-empty; store-lift)
open import TermCtx using (TermCtx)
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import CastTerms using (Term; Subst; Value; subst; renameᵗᵐ; _⊢_⦂_;
  ⟨_,_,_⟩; blame)
open import Reduction using (StoreChanges; _—↠[_]_; applyStores)
open import proof.DGG.DynamicGradualGuaranteeDef using (Divergesᶜ;
  DivergeOrBlameᶜ)
open import LR.Precision
open import LR.CastPrecision
open import LR.Desc using (Entry; entryTy; RSealed; Tag)
open import LR.World
open import LR.Relation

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

------------------------------------------------------------------------
-- The guarantee for closed programs (notes/logrel-dgg.md, Section 1)
------------------------------------------------------------------------

-- at every stage, in a world over the final stores
Related : Dir → ∀ {A B} → [] ⊢ A ⊑ B → ∀ {Δᴸ Δᴿ}
  → StoreChanges zero Δᴿ → Term Δᴸ → Term Δᴿ → Set₁
Related d q {Δᴸ} {Δᴿ} χs′ V V′ = ∀ n →
  Σ[ Δ₁ ∈ TyCtx ] Σ[ tags ∈ (TyVar Δᴸ → Tag Δᴸ Δ₁) ]
  Σ[ pr ∈ Prefix Δᴿ Δ₁ ] Σ[ δ ∈ Interp zero zero Δᴸ Δ₁ ]
    𝒱 d n q (mkWorld Δᴸ Δ₁ tags Δᴿ pr (applyStores χs′ store-empty)) δ
      V V′

-- the guarantee's four parts for two closed cast terms, as in
-- `proof.DGG.DynamicGradualGuaranteeDef.GradualDGG`
Guarantee : ∀ {A B} → [] ⊢ A ⊑ B → Term zero → Term zero → Set₁
Guarantee q L R =
    (∀ {Δᴸ} (V : Term Δᴸ) (χs : StoreChanges zero Δᴸ)
     → L —↠[ χs ] V → Value V
     → ∃[ Δᴿ ] Σ[ χs′ ∈ StoreChanges zero Δᴿ ] ∃[ V′ ]
         ((R —↠[ χs′ ] V′) × Value V′ × Related ≺ q χs′ V V′))
  × (Divergesᶜ L → Divergesᶜ R)
  × (∀ {Δᴿ} (V′ : Term Δᴿ) (χs′ : StoreChanges zero Δᴿ)
     → R —↠[ χs′ ] V′ → Value V′
     → (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] ∃[ V ]
          ((L —↠[ χs ] V) × Value V × Related ≻ q χs′ V V′))
       ⊎ (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] (L —↠[ χs ] blame)))
  × (Divergesᶜ R → DivergeOrBlameᶜ L)

