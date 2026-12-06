{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CompatTyAbs (res : Resizing) where

-- File Charter:
--   * Helpers for type abstraction (notes/parametricity.md, Section 8,
--     step 2), used by `compatΣ-Λ` (`proof.Param.CompatRT`) and the
--     `gen`, `inst` and `∀` conversion cases: the name pairs under a
--     binder (`ρᴺ-keep`), the reveal's target type as the `∀` clause's
--     annotation (`annBody`, `annBodyR`), a variable of a renamed
--     context (`∋-ren`).

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.List as L
open import Data.Vec using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (tabulate-cong)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)

open import Types
open import Consistency using (_↪ᵗ_; keep; skip; id↪ᵗ; toRenameᵗ)
open import CastTerms hiding (subst)
open import Reduction
open import Conversion using (〖_,_↑_〗)
open import TermCtx using (TermCtx; _∋_⦂_; Z; S; renameCtx; ⇑ᶜ)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Pairs res
open import proof.Param.Compat res
open import proof.Param.Ren res
open import proof.Param.RevealSyntax res using (∉-step; σL-wk; σR-wk; wkTy-s)
open import proof.Param.RevealPair res using (rev2ℰ)
open import proof.LR.Semantic using (close)
open import proof.LR.CompatSubst using (close-Λ)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst
  using (renameᵗᵐ-preserves-Value; toRename-id-eq)
open import proof.TermInTermSubst using (subst-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ Δ′ k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- Helpers
------------------------------------------------------------------------

P1 : m ≼ suc m
P1 = ≼-step ≼-refl

-- a variable of a renamed context
∋-ren : (π : Δ ⇒ʳ Δ′) {Γ : TermCtx Δ} {x : ℕ} {A₁ : Ty Δ′}
  → renameCtx π Γ ∋ x ⦂ A₁
  → Σ (Ty Δ) (λ A → (Γ ∋ x ⦂ A) × (A₁ ≡ renameᵗ π A))
∋-ren π {A L.∷ Γ} Z = A , (Z , refl)
∋-ren π {A L.∷ Γ} (S x∈) with ∋-ren π x∈
∋-ren π {A L.∷ Γ} (S x∈) | A₀ , (y , eq) = A₀ , (S y , eq)

-- the name pairs under a binder: the new pair, then the old ones
ρᴺ-keep : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  → ρᴺ (keep ηL) (keep ηR) ≡ nameE zero zero ∷ wkᴵ P1 P1 (ρᴺ ηL ηR)
ρᴺ-keep ηL ηR =
  cong (nameE zero zero ∷_)
    (sym (trans (map-tab (wkEntry P1 P1) _)
      (tabulate-cong (λ X →
        trans (nameE-wk P1 P1 (toRenameᵗ ηL X) (toRenameᵗ ηR X))
          (cong₂ nameE (cong suc (toRename-id-eq (toRenameᵗ ηL X)))
            (cong suc (toRename-id-eq (toRenameᵗ ηR X))))))))

-- the reveal's target type is the ∀ clause's annotation
annBody : (ρ : Interp Δ m n) (B : Ty (suc Δ))
  → substᵗ (σL (nameE zero zero ∷ wkᴵ P1 P1 ρ)) B
    ≡ substᵗ (extsᵗ (σL ρ)) B
annBody ρ B = substᵗ-cong B f
  where
  f : ∀ X → σL (nameE zero zero ∷ wkᴵ P1 P1 ρ) X ≡ extsᵗ (σL ρ) X
  f zero = refl
  f (suc X) = trans (σL-wk P1 P1 ρ X) (wkTy-s (σL ρ X))

annBodyR : (ρ : Interp Δ m n) (B : Ty (suc Δ))
  → substᵗ (σR (nameE zero zero ∷ wkᴵ P1 P1 ρ)) B
    ≡ substᵗ (extsᵗ (σR ρ)) B
annBodyR ρ B = substᵗ-cong B f
  where
  f : ∀ X → σR (nameE zero zero ∷ wkᴵ P1 P1 ρ) X ≡ extsᵗ (σR ρ) X
  f zero = refl
  f (suc X) = trans (σR-wk P1 P1 ρ X) (wkTy-s (σR ρ X))
