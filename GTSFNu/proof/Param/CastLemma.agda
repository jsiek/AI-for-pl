{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastLemma (res : Resizing) where

-- File Charter:
--   * The parametricity cast lemma (notes/parametricity.md, Section 7),
--     by structural induction on validity (`cast-lemma`).
--   * Proved here: `id` (`β-id` on both sides), `bot-intro` (both sides
--     blame), `bot-elim` (the left is stuck, so the expression relation
--     holds), and the seal rows.  `X ♯ R` makes a value related at X:
--     validity binds X to R, so X's pair carries `𝒱⟦R⟧ρ` (`Reads`).
--     `X ♭ R` opens a value related at X: its recorded type is R, so
--     `seal-unseal` fires on both sides, and the payloads are related at
--     R.  From other files: `↦` (`CastFun`), `!` and `？` (`CastInj`),
--     `∀ᶜ` and `νᶜ` (`CastAll`), `ν̅ᶜ` (`CastBind`).

open import Data.Empty using (⊥)
open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Types
open import TyStore
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Pairs res using (tyL; tyR)
open import proof.Param.CastVar res
open import proof.Param.CastFun res using (caseFun)
open import proof.Param.CastInj res using (caseInj; caseProj)
open import proof.Param.CastAll res using (case∀; caseν)
open import proof.Param.CastBind res using (caseν̅)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

------------------------------------------------------------------------
-- id and bot
------------------------------------------------------------------------

caseId : ∀ {μ : Env∼ Δ} {S : TyStore Δ} {A : Ty Δ} (a : Atom A)
  → CastLemma S (id {μ = μ} a)
caseId a zero w ρ rd eL eR v v′ h = tt
caseId {A = A} ★ (suc k) w ρ rd eL eR v v′ h =
  stepBoth k (β-id v) (β-id v′)
    (ℰ-val k v v′ (𝒱-down {w = w} {ρ = ρ} A h))
caseId {A = A} (‵ ι) (suc k) w ρ rd eL eR v v′ h =
  stepBoth k (β-id v) (β-id v′)
    (ℰ-val k v v′ (𝒱-down {w = w} {ρ = ρ} A h))
caseId {A = A} (＇ X) (suc k) w ρ rd eL eR v v′ h =
  stepBoth k (β-id v) (β-id v′)
    (ℰ-val k v v′ (𝒱-down {w = w} {ρ = ρ} A h))

caseBotIntro : ∀ {μ : Env∼ Δ} {S : TyStore Δ}
  → CastLemma S (bot-intro {μ = μ})
caseBotIntro zero w ρ rd eL eR v v′ h = tt
caseBotIntro (suc k) w ρ rd eL eR v v′ h =
  bothBlame k (blame-bot-intro v) (blame-bot-intro v′)

-- V ⟨ bot-elim ⟩ does not step
botStuck : ∀ {μ : Env∼ m} {V : Term m} {m₁} {χ : StoreChange m m₁}
  {M : Term m₁} → Value V → V ⟨ bot-elim {μ = μ} ⟩ —→[ χ ] M → ⊥
botStuck () (pure-step blame-⟨⟩)
botStuck v (ξ-⟨⟩ s eq) = value-no-step v s

caseBotElim : ∀ {μ : Env∼ Δ} {S : TyStore Δ}
  → CastLemma S (bot-elim {μ = μ})
caseBotElim zero w ρ rd eL eR v v′ h = tt
caseBotElim (suc k) w ρ rd eL eR v v′ h =
  (λ { (u 《 () 》) })
  , (λ ())
  , (λ χ M s → absurdₚ (botStuck v s))

------------------------------------------------------------------------
-- Seals
------------------------------------------------------------------------

module _ {μ : Env∼ Δ} {S : TyStore Δ} {X : TyVar Δ} {R : Ty Δ}
    {md₀ : μ ‼ X ≡ X♯} (x : S ∋ X ⦂ R) where

  seal𝒱 : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} → Reads w ρ S
    → ∀ {μL : Env∼ m} {μR : Env∼ n}
      (eL : EnvAt (σL ρ) μL μ) (eR : EnvAt (σR ρ) μR μ)
    → ∀ {V V′} → 𝒱 k w ρ R V V′
    → 𝒱 k w ρ (＇ X) (V ⟨ ren⇝ eL (_♯_ X R ⦃ md₀ ⦄) ⟩)
        (V′ ⟨ ren⇝ eR (_♯_ X R ⦃ md₀ ⦄) ⟩)
  seal𝒱 zero rd eL eR h = tt
  seal𝒱 (suc k) {w = w} {ρ} rd eL eR {V} {V′} h =
    seal𝒱 k (Reads-⌊⌋ rd) eL eR (𝒱-down R h)
    , up (r , (∣ pin ∣ , (seal-view _ V _ refl , (seal-view _ V′ _ refl ,
        subst₂ₚ (λ T T′ → it (proj₂ r) ⌊ w ⌋ T T′ V V′)
          (wkTy-refl _) (wkTy-refl _)
          (fst (snd (Reads.agree rd x pin) ⌊ w ⌋ ≼-refl ≼-refl)
            (𝒱-cong (sym (wkᴵ-refl ρ)) refl refl (𝒱-down R h)))))))
    where
    r = proj₁ (Reads.pairs rd X)
    pin = proj₂ (Reads.pairs rd X)

  case♯ : CastLemma S (_♯_ {μ = μ} X R ⦃ md₀ ⦄)
  case♯ k w ρ rd eL eR v v′ h =
    ℰ-val k (v 《 seal ⦃ _ ⦄ 》) (v′ 《 seal ⦃ _ ⦄ 》) (seal𝒱 k rd eL eR h)

-- a seal and an unseal at the same representation
sealUnseal : ∀ {μ ν : Env∼ m} {α : Fin m} {T R : Ty m} {U : Term m}
  ⦃ md : μ ‼ α ≡ X♯ ⦄ ⦃ md′ : ν ‼ α ≡ X♯ ⦄ → Value U → T ≡ R
  → U ⟨ _♯_ {μ = μ} α T ⦃ md ⦄ ⟩ ⟨ _♭_ {μ = ν} α R ⦃ md′ ⦄ ⟩ —→ U
sealUnseal u refl = seal-unseal u

module _ {μ : Env∼ Δ} {S : TyStore Δ} {X : TyVar Δ} {R : Ty Δ}
    {md₀ : μ ‼ X ≡ X♯} (x : S ∋ X ⦂ R) where

  unseal : ∀ k {m n} {w : World (suc k) m n} {ρ : Interp Δ m n}
    → Reads w ρ S → ∀ {μL : Env∼ m} {μR : Env∼ n}
      (eL : EnvAt (σL ρ) μL μ) (eR : EnvAt (σR ρ) μR μ)
    → ∀ {V V′} → Value V → Value V′
    → ∃ₚ[ r ∈ Rel (suc k) ] (∥ PairIn w (σL ρ X) (σR ρ X) r ∥
        ∧ ∃ₚ[ s ∈ SealAt (σL ρ X) V ] ∃ₚ[ s′ ∈ SealAt (σR ρ X) V′ ]
            it (proj₂ r) ⌊ w ⌋ (T s) (T s′) (U s) (U s′))
    → ℰ (suc k) w ρ R (V ⟨ ren⇝ eL (_♭_ X R ⦃ md₀ ⦄) ⟩)
        (V′ ⟨ ren⇝ eR (_♭_ X R ⦃ md₀ ⦄) ⟩)
  unseal k {m} {n} {w} {ρ} rd {μL} {μR} eL eR (u 《 i 》) (u′ 《 i′ 》)
      (r , (∣ pin ∣ , (seal-view {μ = ν} T U md refl ,
        (seal-view {μ = ν′} T′ U′ md′ refl , rel)))) =
    open′ {ν = ν} {ν′} md md′ u u′
      (snd (snd (Reads.agree rd x pin) ⌊ w ⌋ ≼-refl ≼-refl) rel)
    where
    open′ : ∀ {ν : Env∼ m} {ν′ : Env∼ n} {T T′ U U′}
      (a : ν ‼ σL ρ X ≡ X♯) (a′ : ν′ ‼ σR ρ X ≡ X♯)
      → Value U → Value U′
      → T ≐ tyL ≼-refl ρ R ∧ T′ ≐ tyR ≼-refl ρ R
        ∧ 𝒱 k ⌊ w ⌋ (wkᴵ ≼-refl ≼-refl ρ) R U U′
      → ℰ (suc k) w ρ R
          (U ⟨ _♯_ {μ = ν} (σL ρ X) T ⦃ a ⦄ ⟩
            ⟨ ren⇝ eL (_♭_ X R ⦃ md₀ ⦄) ⟩)
          (U′ ⟨ _♯_ {μ = ν′} (σR ρ X) T′ ⦃ a′ ⦄ ⟩
            ⟨ ren⇝ eR (_♭_ X R ⦃ md₀ ⦄) ⟩)
    open′ {ν} {ν′} a a′ u u′ (refl , (refl , hU)) =
      stepBoth k
        (sealUnseal {μ = ν} {ν = μL} ⦃ md = a ⦄ ⦃ md′ = _ ⦄ u
          (wkTy-refl _))
        (sealUnseal {μ = ν′} {ν = μR} ⦃ md = a′ ⦄ ⦃ md′ = _ ⦄ u′
          (wkTy-refl _))
        (ℰ-val k u u′ (𝒱-cong (wkᴵ-refl ρ) refl refl hU))

  case♭ : CastLemma S (_♭_ {μ = μ} X R ⦃ md₀ ⦄)
  case♭ zero w ρ rd eL eR v v′ h = tt
  case♭ (suc k) w ρ rd eL eR v v′ (h₀ , s) =
    unseal k rd eL eR v v′ (down s)

------------------------------------------------------------------------
-- The lemma
------------------------------------------------------------------------

cast-lemma : ∀ {μ : Env∼ Δ} {S : TyStore Δ} {A B : Ty Δ}
  {c : μ ⊢ A ⇝ B} → S ⊢♯ c → CastLemma S c
cast-lemma (♯-id {a = a}) = caseId a
cast-lemma (♯-↦ d₁ d₂) = caseFun (cast-lemma d₁) (cast-lemma d₂)
cast-lemma (♯-∀ d) = case∀ (cast-lemma d)
cast-lemma (♯-! d) = caseInj (cast-lemma d)
cast-lemma (♯-？ d) = caseProj (cast-lemma d)
cast-lemma (♯-ν̅ {B≢★ = ne} d) = caseν̅ {B≢★ = ne} (cast-lemma d)
cast-lemma (♯-ν {A≢★ = ne} safe d) = caseν {A≢★ = ne} safe (cast-lemma d)
cast-lemma ♯-bot-elim = caseBotElim
cast-lemma ♯-bot-intro = caseBotIntro
cast-lemma (♯-seal {m = md} x) = case♯ {md₀ = md} x
cast-lemma (♯-unseal {m = md} x) = case♭ {md₀ = md} x
