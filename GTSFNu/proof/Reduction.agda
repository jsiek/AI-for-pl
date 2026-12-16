module proof.Reduction where

-- File Charter:
--   * Proof lemmas for the store-changing reduction relation.
--   * Supplies arrow, universal-type, and dynamic-type preservation under
--     store-change transport, application, primitive-operation,
--     type-application and cast-frame congruence over multi-step
--     reduction, and value preservation under transport.
--   * Also supplies store-change append algebra and multi-step trace
--     composition.
--   * Depends on Reduction for the base relations.

import Data.Fin as Fin
import Data.Nat as Nat
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; trans)

open import Types
open import TyStore using (TyStore)
open import Consistency hiding (keep)
open import Coercion using (_⊢_⇝_)
open import Primitives using
  (Prim; addℕ; and𝔹; primArgTy; primResultTy)
open import CastTerms using
  (Term; Value; _·_; _⦂∀_[_]; _⊕[_]_; _⟨_⟩)
open import Reduction
open import proof.TypeInTermSubst using
  (renameᵗᵐ-preserves-Value; rename-openᵗ)

applyBodies : ∀ {Δ Δ′}
  → StoreChanges Δ Δ′
  → Ty (Nat.suc Δ)
  → Ty (Nat.suc Δ′)
applyBodies [] B = B
applyBodies (χ ∷ χs) B = applyBodies χs (applyBody χ B)

applyTy-⇒ : ∀ {Δ Δ′} (χ : StoreChange Δ Δ′) (A B : Ty Δ)
  → applyTy χ (A ⇒ B) ≡ applyTy χ A ⇒ applyTy χ B
applyTy-⇒ keep A B = refl
applyTy-⇒ (bind C) A B = refl

applyTy-∀ : ∀ {Δ Δ′} (χ : StoreChange Δ Δ′)
    (B : Ty (Nat.suc Δ))
  → applyTy χ (`∀ B) ≡ `∀ (applyBody χ B)
applyTy-∀ keep B = refl
applyTy-∀ (bind C) B = refl

applyTys-⇒ : ∀ {Δ Δ′} (χs : StoreChanges Δ Δ′) (A B : Ty Δ)
  → applyTys χs (A ⇒ B) ≡ applyTys χs A ⇒ applyTys χs B
applyTys-⇒ [] A B = refl
applyTys-⇒ (keep ∷ χs) A B = applyTys-⇒ χs A B
applyTys-⇒ ((bind C) ∷ χs) A B =
  applyTys-⇒ χs (⇑ᵗ A) (⇑ᵗ B)

applyTys-∀ : ∀ {Δ Δ′} (χs : StoreChanges Δ Δ′)
    (B : Ty (Nat.suc Δ))
  → applyTys χs (`∀ B) ≡ `∀ (applyBodies χs B)
applyTys-∀ [] B = refl
applyTys-∀ (keep ∷ χs) B = applyTys-∀ χs B
applyTys-∀ ((bind C) ∷ χs) B =
  applyTys-∀ χs (applyBody (bind C) B)

applyTys-★ : ∀ {Δ Δ′} (χs : StoreChanges Δ Δ′)
  → applyTys χs ★ ≡ ★
applyTys-★ [] = refl
applyTys-★ (keep ∷ χs) = applyTys-★ χs
applyTys-★ ((bind C) ∷ χs) = applyTys-★ χs

applyTys-primArgTy : ∀ {Δ Δ′} (χs : StoreChanges Δ Δ′) (op : Prim)
  → applyTys χs (primArgTy op) ≡ primArgTy op
applyTys-primArgTy [] op = refl
applyTys-primArgTy (keep ∷ χs) op = applyTys-primArgTy χs op
applyTys-primArgTy ((bind C) ∷ χs) addℕ =
  applyTys-primArgTy χs addℕ
applyTys-primArgTy ((bind C) ∷ χs) and𝔹 =
  applyTys-primArgTy χs and𝔹

applyTys-primResultTy : ∀ {Δ Δ′} (χs : StoreChanges Δ Δ′) (op : Prim)
  → applyTys χs (primResultTy op) ≡ primResultTy op
applyTys-primResultTy [] op = refl
applyTys-primResultTy (keep ∷ χs) op = applyTys-primResultTy χs op
applyTys-primResultTy ((bind C) ∷ χs) addℕ =
  applyTys-primResultTy χs addℕ
applyTys-primResultTy ((bind C) ∷ χs) and𝔹 =
  applyTys-primResultTy χs and𝔹

applyTys-open : ∀ {Δ Δ′} (χs : StoreChanges Δ Δ′)
    (B : Ty (Nat.suc Δ)) (A : Ty Δ)
  → applyTys χs (B [ A ]ᵗ) ≡
    applyBodies χs B [ applyTys χs A ]ᵗ
applyTys-open [] B A = refl
applyTys-open (keep ∷ χs) B A = applyTys-open χs B A
applyTys-open ((bind C) ∷ χs) B A =
  trans (cong (applyTys χs) (rename-openᵗ Fin.suc B A))
    (applyTys-open χs (applyBody (bind C) B) (applyTy (bind C) A))

applyTerms-preserves-Value : ∀ {Δ Δ′} (χs : StoreChanges Δ Δ′)
    {V : Term Δ}
  → Value V
  → Value (applyTerms χs V)
applyTerms-preserves-Value [] vV = vV
applyTerms-preserves-Value (keep ∷ χs) vV =
  applyTerms-preserves-Value χs vV
applyTerms-preserves-Value ((bind A) ∷ χs) vV =
  applyTerms-preserves-Value χs
    (renameᵗᵐ-preserves-Value wk↪ᵗ vV)

appL-↠ : ∀ {Δ Δ′} {L M : Term Δ} {L′ : Term Δ′}
    {χs : StoreChanges Δ Δ′}
  → L —↠[ χs ] L′
  → L · M —↠[ χs ] L′ · applyTerms χs M
appL-↠ {L = L} {M = M} (_ ∎[]) = (L · M) ∎[]
appL-↠ {L = L} {M = M} {L′ = P} {χs = χ ∷ χs}
    (_ —→[ χ ]⟨ L→N ⟩ N↠P) =
  L · M
    —→[ χ ]⟨ ξ-·₁ L→N refl ⟩
  _
    —↠[ χs ]⟨ appL-↠ N↠P ⟩
  P · applyTerms χs (χ ▷ᵀ M) ∎[]

appR-↠ : ∀ {Δ Δ′} {V M : Term Δ} {M′ : Term Δ′}
    {χs : StoreChanges Δ Δ′}
  → Value V
  → M —↠[ χs ] M′
  → V · M —↠[ χs ] applyTerms χs V · M′
appR-↠ {V = V} {M = M} vV (_ ∎[]) = (V · M) ∎[]
appR-↠ {V = V} {M = M} {M′ = P} {χs = keep ∷ χs} vV
    (_ —→[ keep ]⟨ M→N ⟩ N↠P) =
  V · M
    —→[ keep ]⟨ ξ-·₂ vV M→N refl ⟩
  _
    —↠[ χs ]⟨ appR-↠ vV N↠P ⟩
  applyTerms χs V · P ∎[]
appR-↠ {V = V} {M = M} {M′ = P} {χs = bind A ∷ χs} vV
    (_ —→[ bind A ]⟨ M→N ⟩ N↠P) =
  V · M
    —→[ bind A ]⟨ ξ-·₂ vV M→N refl ⟩
  _
    —↠[ χs ]⟨
      appR-↠ (renameᵗᵐ-preserves-Value wk↪ᵗ vV) N↠P ⟩
  applyTerms χs (bind A ▷ᵀ V) · P ∎[]

primL-↠ : ∀ {Δ Δ′} {L M : Term Δ} {L′ : Term Δ′} {op : Prim}
    {χs : StoreChanges Δ Δ′}
  → L —↠[ χs ] L′
  → L ⊕[ op ] M —↠[ χs ] L′ ⊕[ op ] applyTerms χs M
primL-↠ {L = L} {M = M} (_ ∎[]) = (L ⊕[ _ ] M) ∎[]
primL-↠ {L = L} {M = M} {L′ = P} {op = op} {χs = χ ∷ χs}
    (_ —→[ χ ]⟨ L→N ⟩ N↠P) =
  L ⊕[ op ] M
    —→[ χ ]⟨ ξ-⊕₁ L→N refl ⟩
  _
    —↠[ χs ]⟨ primL-↠ N↠P ⟩
  P ⊕[ op ] applyTerms χs (χ ▷ᵀ M) ∎[]

primR-↠ : ∀ {Δ Δ′} {V M : Term Δ} {M′ : Term Δ′} {op : Prim}
    {χs : StoreChanges Δ Δ′}
  → Value V
  → M —↠[ χs ] M′
  → V ⊕[ op ] M —↠[ χs ] applyTerms χs V ⊕[ op ] M′
primR-↠ {V = V} {M = M} vV (_ ∎[]) = (V ⊕[ _ ] M) ∎[]
primR-↠ {V = V} {M = M} {M′ = P} {op = op}
    {χs = keep ∷ χs} vV (_ —→[ keep ]⟨ M→N ⟩ N↠P) =
  V ⊕[ op ] M
    —→[ keep ]⟨ ξ-⊕₂ vV M→N refl ⟩
  _
    —↠[ χs ]⟨ primR-↠ vV N↠P ⟩
  applyTerms χs V ⊕[ op ] P ∎[]
primR-↠ {V = V} {M = M} {M′ = P} {op = op}
    {χs = bind A ∷ χs} vV (_ —→[ bind A ]⟨ M→N ⟩ N↠P) =
  V ⊕[ op ] M
    —→[ bind A ]⟨ ξ-⊕₂ vV M→N refl ⟩
  _
    —↠[ χs ]⟨
      primR-↠ (renameᵗᵐ-preserves-Value wk↪ᵗ vV) N↠P ⟩
  applyTerms χs (bind A ▷ᵀ V) ⊕[ op ] P ∎[]

typeApp-↠ : ∀ {Δ Δ′} {L : Term Δ} {L′ : Term Δ′}
    {C : Ty (Nat.suc Δ)} {A : Ty Δ}
    {χs : StoreChanges Δ Δ′}
  → L —↠[ χs ] L′
  → L ⦂∀ C [ A ] —↠[ χs ]
      L′ ⦂∀ applyBodies χs C [ applyTys χs A ]
typeApp-↠ {L = L} {C = C} {A = A} (_ ∎[]) =
  (L ⦂∀ C [ A ]) ∎[]
typeApp-↠ {L = L} {L′ = P} {C = C} {A = A}
    {χs = χ ∷ χs} (_ —→[ χ ]⟨ L→N ⟩ N↠P) =
  L ⦂∀ C [ A ]
    —→[ χ ]⟨ ξ-• L→N refl refl ⟩
  _
    —↠[ χs ]⟨ typeApp-↠ N↠P ⟩
  P ⦂∀ applyBodies χs (applyBody χ C)
    [ applyTys χs (applyTy χ A) ] ∎[]

------------------------------------------------------------------------
-- Store-change append algebra
------------------------------------------------------------------------

infixr 5 _++χ_

_++χ_ : ∀ {Δ Δ′ Δ″}
  → StoreChanges Δ Δ′
  → StoreChanges Δ′ Δ″
  → StoreChanges Δ Δ″
[] ++χ ψs = ψs
(χ ∷ χs) ++χ ψs = χ ∷ (χs ++χ ψs)

applyStores-++ : ∀ {Δ₀ Δ₁ Δ₂}
  → (χs : StoreChanges Δ₀ Δ₁)
  → (ψs : StoreChanges Δ₁ Δ₂)
  → ∀ Σ
  → applyStores ψs (applyStores χs Σ) ≡ applyStores (χs ++χ ψs) Σ
applyStores-++ [] ψs Σ = refl
applyStores-++ (χ ∷ χs) ψs Σ =
  applyStores-++ χs ψs (applyStore χ Σ)

applyTys-++ : ∀ {Δ₀ Δ₁ Δ₂}
  → (χs : StoreChanges Δ₀ Δ₁)
  → (ψs : StoreChanges Δ₁ Δ₂)
  → ∀ A
  → applyTys ψs (applyTys χs A) ≡ applyTys (χs ++χ ψs) A
applyTys-++ [] ψs A = refl
applyTys-++ (χ ∷ χs) ψs A = applyTys-++ χs ψs (applyTy χ A)

------------------------------------------------------------------------
-- Store-changing trace composition
------------------------------------------------------------------------

composeReductionᵀ : Set
composeReductionᵀ = ∀ {Δ₀ Δ₁ Δ₂}
    {χs : StoreChanges Δ₀ Δ₁} {ψs : StoreChanges Δ₁ Δ₂}
    {M : Term Δ₀} {N : Term Δ₁} {P : Term Δ₂}
  → M —↠[ χs ] N
  → N —↠[ ψs ] P
  → M —↠[ χs ++χ ψs ] P

composeReduction : composeReductionᵀ
composeReduction ↠-refl N↠P = N↠P
composeReduction (↠-step M→N N↠P) P↠Q =
  ↠-step M→N (composeReduction N↠P P↠Q)

------------------------------------------------------------------------
-- Cast congruence over multi-step reduction
------------------------------------------------------------------------

cast-↠ : ∀ {Δ Δ′} {M : Term Δ} {N : Term Δ′}
    {χs : StoreChanges Δ Δ′} {μ : Env∼ Δ} {A B : Ty Δ}
  → (c : μ ⊢ A ⇝ B)
  → M —↠[ χs ] N
  → M ⟨ c ⟩ —↠[ χs ] N ⟨ χs ▶ᶜ c ⟩
cast-↠ {M = M} c (_ ∎[]) = (M ⟨ c ⟩) ∎[]
cast-↠ {M = M} {N = P} {χs = χ ∷ χs} c
    (_ —→[ χ ]⟨ M→N ⟩ N↠P) =
  (M ⟨ c ⟩)
    —→[ χ ]⟨ ξ-⟨⟩ M→N refl ⟩
  _
    —↠[ χs ]⟨ cast-↠ (χ ▷ᶜ c) N↠P ⟩
  (P ⟨ χs ▶ᶜ (χ ▷ᶜ c) ⟩) ∎[]
