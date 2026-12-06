{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastLemma (res : Resizing) where

-- File Charter:
--   * The induction of the parametricity cast lemma
--     (notes/parametricity.md, Section 8, step 5), on the size of the
--     cast (`castSize`), so that the `inst` case can use the lemma at
--     `c [ ★/0 ]ᶜ`, which is no larger than c (`castSize-close-≤`).
--   * Proved here: `id` (identity wrappers on both sides, `idBoth`; at a
--     variable the closings' casts are reflexive), `bot-intro` (both
--     sides blame) and `bot-elim` (the left is stuck, so the expression
--     relation holds).  From other files: `↦` (`proof.Param.CastFun`),
--     `!` and `？` (`proof.Param.CastInj`).
--   * The cases `∀ᶜ`, `gen` and `inst` are the parameters of the module
--     `Induction`, in the form of an induction step.

open import Data.Empty using (⊥)
import Data.Fin
open import Data.Nat using (ℕ; zero; suc; _≤_; s≤s; _+_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤m+n; m≤n+m)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

open import Types
open import Consistency
open import CastTerms hiding (subst)
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Expr res
open import proof.Param.CastVar res
open import proof.Param.CastFun res using (caseFun)
open import proof.Param.CastInj res using (caseInj; caseProj)
open import proof.Consistency using (castSize)
open import proof.LR.CastSubst using (castSize-close-≤)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

caseId : ∀ {μ : Env∼ Δ} {A : Ty Δ} (a : Atom A) → CastLemma (id {μ = μ} a)
caseId ★ k w ρ sL sR r v v′ h = idBoth k ρ ★ refl refl refl-id refl-id v v′ h
caseId (‵ ι) k w ρ sL sR r v v′ h =
  idBoth k ρ (‵ ι) refl refl refl-id refl-id v v′ h
caseId (＇ X) k w ρ sL sR r v v′ h =
  idBoth k ρ (＇ X) (eqL r X) (eqR r X) (reflL r X) (reflR r X) v v′ h

caseBotIntro : ∀ {μ : Env∼ Δ} → CastLemma (bot-intro {μ = μ})
caseBotIntro zero w ρ sL sR r v v′ h = tt
caseBotIntro (suc k) w ρ sL sR r v v′ h =
  ℰ-antiL k (pure-step (blame-bot-intro v))
    (ℰ-blame k (↠-step (pure-step (blame-bot-intro v′)) ↠-refl))

-- V ⟨ bot-elim ⟩ does not step
botStuck : ∀ {μ : Env∼ m} {V : Term m} {m₁} {χ : StoreChange m m₁}
  {M : Term m₁} → Value V → V ⟨ bot-elim {μ = μ} ⟩ —→[ χ ] M → ⊥
botStuck () (pure-step blame-⟨⟩)
botStuck v (ξ-⟨⟩ s eq) = value-no-step v s

caseBotElim : ∀ {μ : Env∼ Δ} → CastLemma (bot-elim {μ = μ})
caseBotElim zero w ρ sL sR r v v′ h = tt
caseBotElim (suc k) w ρ sL sR r v v′ h =
  (λ { (u 《 () 》) })
  , (λ ())
  , (λ χ M s → absurdₚ (botStuck v s))

module Induction
    (case∀ : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty (suc Δ)}
      {c : extᵐ μ ⊢ A ∼ B} → CastLemma c → CastLemma (∀ᶜ c))
    (caseGen : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
      ⦃ Bnv : NonVar B ⦄ ⦃ z∈B : Data.Fin.zero ∈ᵗ B ⦄
      {c : genᵐ μ ⊢ ⇑ᵗ A ∼ B} {ne : A ≢ ★}
      → CastLemma c → CastLemma (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c ne))
    (caseInst : ∀ {Δ} {μ : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
      ⦃ Anv : NonVar A ⦄ ⦃ z∈A : Data.Fin.zero ∈ᵗ A ⦄
      {c : instᵐ μ ⊢ A ∼ ⇑ᵗ B} {ne : B ≢ ★}
      → CastLemma (c [ ★/0 ]ᶜ) → CastLemma (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c ne))
  where

  go : ∀ s {μ : Env∼ Δ} {A B : Ty Δ} (c : μ ⊢ A ∼ B) → castSize c ≤ s
    → CastLemma c
  go s (id a) le = caseId a
  go s bot-intro le = caseBotIntro
  go s bot-elim le = caseBotElim
  go zero (c ↦ d) ()
  go (suc s) (c ↦ d) (s≤s le) =
    caseFun {c = c} {d = d} (go s c (≤-trans (m≤m+n _ _) le))
      (go s d (≤-trans (m≤n+m _ _) le))
  go zero (∀ᶜ c) ()
  go (suc s) (∀ᶜ c) (s≤s le) = case∀ {c = c} (go s c le)
  go zero (c !) ()
  go (suc s) (c !) (s≤s le) = caseInj {c = c} (go s c le)
  go zero (？ c) ()
  go (suc s) (？ c) (s≤s le) = caseProj {c = c} (go s c le)
  go zero (gen_ c ne) ()
  go (suc s) (gen_ c ne) (s≤s le) = caseGen {c = c} {ne = ne} (go s c le)
  go zero (inst_ c ne) ()
  go (suc s) (inst_ c ne) (s≤s le) =
    caseInst {c = c} {ne = ne}
      (go s (c [ ★/0 ]ᶜ) (≤-trans (castSize-close-≤ c) le))

  cast-lemma : ∀ {μ : Env∼ Δ} {A B : Ty Δ} (c : μ ⊢ A ∼ B) → CastLemma c
  cast-lemma c = go (castSize c) c ≤-refl
