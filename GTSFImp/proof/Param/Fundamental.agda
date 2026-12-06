{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Fundamental (res : Resizing) where

-- File Charter:
--   * The fundamental theorem of the parametricity relation
--     (notes/parametricity.md, Section 3; notes/merged-relation.md,
--     Section 17): a cast-calculus term typed in any `⟨ Δ , Σ , Γ ⟩` is
--     semantically typed over Σ (`fundamentalΣ`), by induction on the
--     typing derivation with the compatibility lemmas of
--     `proof.Param.CompatRT`; seals and unseals at the store's bound
--     names are the conversion lemma (`proof.Param.ConvRT`).
--   * `fundamental𝒱` (notes/merged-relation.md, Section 18): the
--     closings of a typed value are related as values in the given
--     world, not only as expressions, by induction on the value with
--     the value forms of the compatibility lemmas (`𝒱Σ-ƛ`, `𝒱Σ-Λ`,
--     `castV𝒱`, `fun↑𝒱`, `all↑𝒱`, `seal𝒱`, `fun↓𝒱`, `all↓𝒱`).
--   * `fundamental`: the source-shaped case, a store of lifts, where
--     `Bound` holds vacuously (`Bound-lifts`).
--   * `closedΣ`: a closed term typed in a runtime store Σ is related to
--     itself in the natural world of Σ (every name paired with itself,
--     payloads related at its binding), at every stage; `closed`: a
--     closed term in the empty store, in the empty world.

open import Data.List using ([])
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym;
  trans)

open import Types
open import TyStore using (TyStore; store-empty)
open import Consistency using (_↪ᵗ_; id↪ᵗ; toRenameᵗ;
  renameEnv∼-preserves)
open import Conversion using (⊢↑-⇒; ⊢↑-∀; ⊢↓-seal; ⊢↓-⇒; ⊢↓-∀)
open import CastTerms
open import TermCtx using (TermCtx)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res using (ℰ-cong; 𝒱-cong)
open import proof.Param.Compat res using (Sem; Paired; paired; ρᴺ; 𝒢;
  𝒱-const)
open import proof.Param.CompatCast res using (readsᴺ)
open import proof.Param.CastValue res using (castV𝒱)
open import proof.Param.Bound res using (Bound; Bound-lifts; natW;
  natW-paired; natW-bound; ρΘ)
open import proof.Param.ConvRT res using (fun↑𝒱; all↑𝒱; seal𝒱; fun↓𝒱;
  all↓𝒱)
open import proof.Param.CompatRT res
open import proof.LR.Semantic using (close; liftsᵗ)
open import proof.LR.Guarantee using (close₀)
open import proof.LR.CompatSubst using (subst-id)
open import proof.LR.CastSubst using (≅-sym; subst-ren; ≅ᶜ-⟨⟩)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

private
  variable
    Δ : ℕ

------------------------------------------------------------------------
-- The fundamental theorem over a store
------------------------------------------------------------------------

fundamentalΣ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A}
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A → SemΣ Σ Γ M A
fundamentalΣ (⊢` x∈) = compatΣ-var x∈
fundamentalΣ (⊢ƛ {M = N} d) = compatΣ-ƛ {N = N} (fundamentalΣ d)
fundamentalΣ (⊢· {L = L} {M} d e) =
  compatΣ-· {L = L} {M = M} (fundamentalΣ d) (fundamentalΣ e)
fundamentalΣ (⊢Λ {M = V} v d) = compatΣ-Λ {V = V} v (fundamentalΣ d)
fundamentalΣ (⊢• {L = L} d) = compatΣ-• {L = L} (fundamentalΣ d)
fundamentalΣ (⊢$ κ) = compatΣ-$ κ
fundamentalΣ (⊢⊕ {L = L} {M} op d e) =
  compatΣ-⊕ {L = L} {M = M} op (fundamentalΣ d) (fundamentalΣ e)
fundamentalΣ (⊢⟨⟩ {M = M} d c) = compatΣ-⟨⟩ {M = M} (fundamentalΣ d) c
fundamentalΣ (⊢reveal {M = M} x d) = compatΣ-↑ {M = M} x (fundamentalΣ d)
fundamentalΣ (⊢conceal {M = M} x d) = compatΣ-↓ {M = M} x (fundamentalΣ d)
fundamentalΣ ⊢blame = compatΣ-blame

------------------------------------------------------------------------
-- Values, in the given world
------------------------------------------------------------------------

-- a closing of a value is a value
cv : ∀ {Θ} (η : Δ ↪ᵗ Θ) (σ : Subst Θ) {V : Term Δ} → Value V
  → Value (close η σ V)
cv η σ v = subst-preserves-Value σ (renameᵗᵐ-preserves-Value η v)

fundamental𝒱 : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {V A} → Value V
  → ⟨ Δ , Σ , Γ ⟩ ⊢ V ⦂ A
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → Bound w ηL ηR Σ → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → 𝒱 k w (ρᴺ ηL ηR) A (close ηL γ V) (close ηR γ′ V)
fundamental𝒱 (ƛ N) (⊢ƛ d) k w ηL ηR γ γ′ pr bd g =
  𝒱Σ-ƛ {N = N} (fundamentalΣ d) k w ηL ηR γ γ′ pr bd g
fundamental𝒱 (Λ v) (⊢Λ {M = V} v′ d) k w ηL ηR γ γ′ pr bd g =
  𝒱Σ-Λ {V = V} v′ (fundamentalΣ d) k w ηL ηR γ γ′ pr bd g
fundamental𝒱 ($ κ) (⊢$ κ) k w ηL ηR γ γ′ pr bd g = 𝒱-const k w _ κ
fundamental𝒱 (v 《 i 》) (⊢⟨⟩ {M = W} {μ = μ} d c) k w ηL ηR γ γ′ pr bd g =
  𝒱-cong refl
    (sym (≅ᶜ-⟨⟩ (close ηL γ W)
      (≅-sym (subst-ren (toRenameᵗ ηL) (renameEnv∼-preserves ηL μ) c))))
    (sym (≅ᶜ-⟨⟩ (close ηR γ′ W)
      (≅-sym (subst-ren (toRenameᵗ ηR) (renameEnv∼-preserves ηR μ) c))))
    (castV𝒱 i k (readsᴺ pr) (cv ηL γ v) (cv ηR γ′ v)
      (fundamental𝒱 v d k w ηL ηR γ γ′ pr bd g))
fundamental𝒱 (v ↑ fun) (⊢reveal (⊢↑-⇒ dc dd) d) k w ηL ηR γ γ′ pr bd g =
  fun↑𝒱 k dc dd bd (cv ηL γ v) (cv ηR γ′ v)
    (fundamental𝒱 v d k w ηL ηR γ γ′ pr bd g)
fundamental𝒱 (v ↑ all) (⊢reveal (⊢↑-∀ dc) d) k w ηL ηR γ γ′ pr bd g =
  all↑𝒱 k dc bd (cv ηL γ v) (cv ηR γ′ v)
    (fundamental𝒱 v d k w ηL ηR γ γ′ pr bd g)
fundamental𝒱 (v ↓ seal) (⊢conceal (⊢↓-seal x) d) k w ηL ηR γ γ′ pr bd g =
  seal𝒱 k x bd (cv ηL γ v) (cv ηR γ′ v)
    (fundamental𝒱 v d k w ηL ηR γ γ′ pr bd g)
fundamental𝒱 (v ↓ fun) (⊢conceal (⊢↓-⇒ dc dd) d) k w ηL ηR γ γ′ pr bd g =
  fun↓𝒱 k dc dd bd (cv ηL γ v) (cv ηR γ′ v)
    (fundamental𝒱 v d k w ηL ηR γ γ′ pr bd g)
fundamental𝒱 (v ↓ all) (⊢conceal (⊢↓-∀ dc) d) k w ηL ηR γ γ′ pr bd g =
  all↓𝒱 k dc bd (cv ηL γ v) (cv ηR γ′ v)
    (fundamental𝒱 v d k w ηL ηR γ γ′ pr bd g)

------------------------------------------------------------------------
-- Source-shaped contexts, closed terms
------------------------------------------------------------------------

fundamental : ∀ {Γ : TermCtx Δ} {M A}
  → ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A → Sem Γ M A
fundamental d k w ηL ηR γ γ′ pr g =
  fundamentalΣ d k w ηL ηR γ γ′ pr Bound-lifts g

closed : ∀ {M A} → ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A
  → ∀ k → ℰ k ∅ʷ ∅ᴵ A M M
closed {M} d k =
  ℰ-cong refl (close₀ M) (close₀ M)
    (fundamental d k ∅ʷ _ _ `_ `_ (paired λ ()) (λ ()))

close-id : (M : Term Δ) → close id↪ᵗ `_ M ≡ M
close-id M = trans (subst-id `_ (λ x → refl) (renameᵗᵐ id↪ᵗ M)) (renameᵗᵐ-id M)

closedΣ : ∀ {Σ : TyStore Δ} {M A} → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → ∀ k → ℰ k (natW Σ k) ρΘ A M M
closedΣ {Σ = Σ} {M} d k =
  ℰ-cong refl (close-id M) (close-id M)
    (fundamentalΣ d k (natW Σ k) id↪ᵗ id↪ᵗ `_ `_ (natW-paired Σ k)
      (natW-bound Σ k) (λ ()))
