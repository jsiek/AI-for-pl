{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CompatConv (res : Resizing) where

-- File Charter:
--   * Compatibility for conversions in source-shaped terms
--     (notes/parametricity.md, Section 8): in a store with no bound
--     name (`liftsᵗ Δ`, every variable bound by a `Λ`), a well-typed
--     conversion has no `seal`/`unseal` leaf (`sealFree↑`,
--     `sealFree↓`), so it is an identity wrapper, and the closure lemma
--     on both sides relates `M ↑ c` to itself (`compat-↑`, `compat-↓`).

open import Data.Nat using (ℕ; zero; suc)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym)

open import Types
open import TyStore
open import Conversion
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import CastTerms
open import TermCtx using (TermCtx)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res
open import proof.Param.BindSide res
open import proof.Param.Compat res
open import proof.Param.Closure res
open import proof.Param.ClosureR res
open import proof.Param.CompatTyApp res using (substᴺL; substᴺR)
open import proof.LR.Frame using (reveal; conceal)
open import proof.LR.Semantic using (close; liftsᵗ)

private
  variable
    Δ : ℕ

-- no name is bound in a store of lifts
lifts∌ : ∀ Θ {X R} → liftsᵗ Θ ∋ X ⦂ R → ⊥
lifts∌ zero ()
lifts∌ (suc Θ) (S-lift∋ x eq) = lifts∌ Θ x

mutual
  sealFree↑ : ∀ Θ {A B} {c : Conv↑ Θ A B} → liftsᵗ Θ ⊢↑ c → SealFree↑ c
  sealFree↑ Θ (⊢↑-unseal x) with lifts∌ Θ x
  sealFree↑ Θ (⊢↑-unseal x) | ()
  sealFree↑ Θ (⊢↑-⇒ c d) = sf-↦↑ (sealFree↓ Θ c) (sealFree↑ Θ d)
  sealFree↑ Θ (⊢↑-∀ c) = sf-∀↑ (sealFree↑ (suc Θ) c)
  sealFree↑ Θ ⊢↑-id = sf-id↑

  sealFree↓ : ∀ Θ {A B} {c : Conv↓ Θ A B} → liftsᵗ Θ ⊢↓ c → SealFree↓ c
  sealFree↓ Θ (⊢↓-seal x) with lifts∌ Θ x
  sealFree↓ Θ (⊢↓-seal x) | ()
  sealFree↓ Θ (⊢↓-⇒ c d) = sf-↦↓ (sealFree↑ Θ c) (sealFree↓ Θ d)
  sealFree↓ Θ (⊢↓-∀ c) = sf-∀↓ (sealFree↓ (suc Θ) c)
  sealFree↓ Θ ⊢↓-id = sf-id↓

compat-↑ : ∀ {Γ : TermCtx Δ} {M A} {c : Conv↑ Δ A A}
  → SealFree↑ c → Sem Γ M A → Sem Γ (M ↑ c) A
compat-↑ {A = A} sf sM k w ηL ηR γ γ′ pr g =
  ℰ-bindL k (reveal _)
    (ℰ-bindR k (reveal _) (sM k w ηL ηR γ γ′ pr g)
      (contWrapR k (ρᴺ ηL ηR) A
        (wf-up (sym (substᴺR ηL ηR A))
          (SealFree↑-ren (toRenameᵗ ηR) sf))))
    (contWrapL k (ρᴺ ηL ηR) A
      (wf-up (sym (substᴺL ηL ηR A)) (SealFree↑-ren (toRenameᵗ ηL) sf)))

compat-↓ : ∀ {Γ : TermCtx Δ} {M A} {c : Conv↓ Δ A A}
  → SealFree↓ c → Sem Γ M A → Sem Γ (M ↓ c) A
compat-↓ {A = A} sf sM k w ηL ηR γ γ′ pr g =
  ℰ-bindL k (conceal _)
    (ℰ-bindR k (conceal _) (sM k w ηL ηR γ γ′ pr g)
      (contWrapR k (ρᴺ ηL ηR) A
        (wf-down (sym (substᴺR ηL ηR A))
          (SealFree↓-ren (toRenameᵗ ηR) sf))))
    (contWrapL k (ρᴺ ηL ηR) A
      (wf-down (sym (substᴺL ηL ηR A)) (SealFree↓-ren (toRenameᵗ ηL) sf)))
