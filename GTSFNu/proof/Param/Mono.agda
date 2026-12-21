{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Mono (res : Resizing) where

-- File Charter:
--   * Kripke monotonicity of the parametricity value relation
--     (notes/parametricity.md, Section 4): a value pair related in a
--     world is related, weakened, in every extension (`mono𝒱`).
--   * Helpers: interpretations weaken compositionally (`↑ᴵ-trans`);
--     the shapes of values (injections, seals) and sealed pairs are
--     preserved by weakening; transporting `𝒱` and `ℰ` along equations
--     (`𝒱-cong`, `ℰ-cong`); downward closure (`𝒱-down`).

open import Data.Fin using (Fin; zero; suc)
import Data.List as L
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_; lookup; map)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans)

open import Types
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk

open Resizing.Resizing res

private
  variable
    Δ k : ℕ
    x₁ x₂ x₃ y₁ y₂ y₃ m n m′ n′ m″ n″ : ℕ

------------------------------------------------------------------------
-- Transport along equations
------------------------------------------------------------------------

substₚ : ∀ {ℓ ℓ′} {A : Set ℓ} (P : A → Prop ℓ′) {x y : A}
  → x ≡ y → P x → P y
substₚ P refl p = p

subst₂ₚ : ∀ {ℓ ℓ′ ℓ″} {A : Set ℓ} {B : Set ℓ′} (P : A → B → Prop ℓ″)
  {x x′ : A} {y y′ : B} → x ≡ x′ → y ≡ y′ → P x y → P x′ y′
subst₂ₚ P refl refl p = p

≡-≐ : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≡ y → y ≐ z → x ≐ z
≡-≐ refl refl = refl

𝒱-cong : ∀ {w : World k m n} {ρ ρ′ : Interp Δ m n} {A V V′ X X′}
  → ρ ≡ ρ′ → V ≡ X → V′ ≡ X′
  → 𝒱 k w ρ A V V′ → 𝒱 k w ρ′ A X X′
𝒱-cong refl refl refl h = h

ℰ-cong : ∀ {w : World k m n} {ρ ρ′ : Interp Δ m n} {A M M′ N N′}
  → ρ ≡ ρ′ → M ≡ N → M′ ≡ N′
  → ℰ k w ρ A M M′ → ℰ k w ρ′ A N N′
ℰ-cong refl refl refl h = h

------------------------------------------------------------------------
-- Interpretations weaken compositionally
------------------------------------------------------------------------

wkᴵ-trans : (p : x₁ ≼ x₂) (q : x₂ ≼ x₃) (p′ : y₁ ≼ y₂) (q′ : y₂ ≼ y₃)
  (ρ : Interp Δ x₁ y₁)
  → wkᴵ q q′ (wkᴵ p p′ ρ) ≡ wkᴵ (≼-trans p q) (≼-trans p′ q′) ρ
wkᴵ-trans p q p′ q′ [] = refl
wkᴵ-trans p q p′ q′ ((α , α′) ∷ ρ) =
  cong₂ _∷_ (cong₂ _,_ (wkFin-trans p q α) (wkFin-trans p′ q′ α′))
    (wkᴵ-trans p q p′ q′ ρ)

wkᴵ-≡ : (p q : x₁ ≼ x₂) (p′ q′ : y₁ ≼ y₂) (ρ : Interp Δ x₁ y₁)
  → wkᴵ p p′ ρ ≡ wkᴵ q q′ ρ
wkᴵ-≡ p q p′ q′ ρ = cong₂ (λ x y → wkᴵ x y ρ) (≼-unique p q) (≼-unique p′ q′)

↑ᴵ-trans : ∀ {E} {w″ : WorldOf E m″ n″} {w′ : WorldOf E m′ n′}
  {w : WorldOf E m n}
  (e′ : w″ ⊒ w′) (e : w′ ⊒ w) (ρ : Interp Δ m n)
  → (ρ ↑ᴵ e) ↑ᴵ e′ ≡ ρ ↑ᴵ ⊒-trans e′ e
↑ᴵ-trans e′ e ρ =
  trans (wkᴵ-trans (leL e) (leL e′) (leR e) (leR e′) ρ)
    (wkᴵ-≡ (≼-trans (leL e) (leL e′)) (leL (⊒-trans e′ e))
      (≼-trans (leR e) (leR e′)) (leR (⊒-trans e′ e)) ρ)

wkTm-∘ : (p : x₁ ≼ x₂) (q : x₂ ≼ x₃) (r : x₁ ≼ x₃) (M : Term x₁)
  → wkTm q (wkTm p M) ≡ wkTm r M
wkTm-∘ p q r M = trans (wkTm-trans p q M) (wkTm-≡ (≼-trans p q) r M)

-- the names of a weakened interpretation
σL-wk : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (X : Fin Δ)
  → σL (wkᴵ p q ρ) X ≡ wkFin p (σL ρ X)
σL-wk p q ρ X = cong proj₁ (lookup-map X _ ρ)

σR-wk : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (X : Fin Δ)
  → σR (wkᴵ p q ρ) X ≡ wkFin q (σR ρ X)
σR-wk p q ρ X = cong proj₂ (lookup-map X _ ρ)

-- extending, then weakening along the new names, is weakening, then
-- extending
extᴵ-wk : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  → wkᴵ (≼-step ≼-refl) (≼-step ≼-refl) (wkᴵ p q ρ)
    ≡ wkᴵ (≼-step p) (≼-step q) ρ
extᴵ-wk p q ρ =
  trans (wkᴵ-trans p (≼-step ≼-refl) q (≼-step ≼-refl) ρ)
    (wkᴵ-≡ (≼-trans p (≼-step ≼-refl)) (≼-step p)
      (≼-trans q (≼-step ≼-refl)) (≼-step q) ρ)

------------------------------------------------------------------------
-- Shapes are preserved by renaming
------------------------------------------------------------------------

Inj-wk : (p : m ≼ m′) {V : Term m} → Inj V → Inj (wkTm p V)
Inj-wk p (inj-view {μ = μ} (＇ X) g a W refl) =
  inj-view (＇ wkFin p X)
    (rename∼★ {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) g)
    (renameNonStar (wkFin p) a) (wkTm p W) refl
Inj-wk p (inj-view {μ = μ} (‵ ι) g a W refl) =
  inj-view (‵ ι)
    (rename∼★ {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) g)
    (renameNonStar (wkFin p) a) (wkTm p W) refl
Inj-wk p (inj-view {μ = μ} ★⇒★ g a W refl) =
  inj-view ★⇒★
    (rename∼★ {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) g)
    (renameNonStar (wkFin p) a) (wkTm p W) refl
Inj-wk p (inj-view {μ = μ} ∀★ g a W refl) =
  inj-view ∀★
    (rename∼★ {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) g)
    (renameNonStar (wkFin p) a) (wkTm p W) refl

SealAt-wk : (p : m ≼ m′) {α : Fin m} {V : Term m}
  → (s : SealAt α V) → SealAt (wkFin p α) (wkTm p V)
SealAt-wk p {α} (seal-view {μ = μ} T U md refl) =
  seal-view {μ = renameEnv∼ (emb p) μ} (wkTy p T) (wkTm p U)
    (trans (renameEnv∼-preserves (emb p) μ α) md) refl

------------------------------------------------------------------------
-- Seals are preserved by extension
------------------------------------------------------------------------

Sealed-wk : ∀ {w : World (suc k) m n} {w′ : World (suc k) m′ n′}
  (e : w′ ⊒ w) {α α′ V V′}
  → Sealed w α α′ V V′
  → Sealed w′ (wkFin (leL e) α) (wkFin (leR e) α′)
      (wkTm (leL e) V) (wkTm (leR e) V′)
Sealed-wk {k = k} {w = w} {w′} e h = up (go (down h))
  where
  go : ∀ {α α′ V V′}
    → ∃ₚ[ r ∈ Rel (suc k) ] (∥ PairIn w α α′ r ∥
        ∧ ∃ₚ[ s ∈ SealAt α V ] ∃ₚ[ s′ ∈ SealAt α′ V′ ]
            it (proj₂ r) ⌊ w ⌋ (T s) (T s′) (U s) (U s′))
    → ∃ₚ[ r ∈ Rel (suc k) ] (∥ PairIn w′ (wkFin (leL e) α)
          (wkFin (leR e) α′) r ∥
        ∧ ∃ₚ[ s ∈ SealAt (wkFin (leL e) α) (wkTm (leL e) V) ]
          ∃ₚ[ s′ ∈ SealAt (wkFin (leR e) α′) (wkTm (leR e) V′) ]
            it (proj₂ r) ⌊ w′ ⌋ (T s) (T s′) (U s) (U s′))
  go (r , (∣ pin ∣ ,
        (seal-view T₀ U₀ md refl , (seal-view T₀′ U₀′ md′ refl , rel)))) =
    r , (∣ PairIn-wk e pin ∣ ,
      (SealAt-wk (leL e) (seal-view T₀ U₀ md refl) ,
        (SealAt-wk (leR e) (seal-view T₀′ U₀′ md′ refl) ,
          ok (proj₂ r) ⌊ e ⌋ᵉ rel)))

------------------------------------------------------------------------
-- Monotonicity
------------------------------------------------------------------------

-- the world of a `∀` clause, along an extension
newPair-⊒ : ∀ {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w) r
  → newPair w′ r ⊒ w
newPair-⊒ {m′ = m′} {n′ = n′} e r =
  mkExt (≼-step (leL e)) (≼-step (leR e)) (⟪ m′ , n′ , r ⟫ L.∷ new e)
    (cong (⟪ m′ , n′ , r ⟫ L.∷_) (grow e))

mutual
  mono𝒱 : ∀ k {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
    (ρ : Interp Δ m n) (A : Ty Δ) {V V′}
    → 𝒱 k w ρ A V V′
    → 𝒱 k w′ (ρ ↑ᴵ e) A (wkTm (leL e) V) (wkTm (leR e) V′)
  mono𝒱 zero e ρ A h = tt
  mono𝒱 (suc k) e ρ (‵ ι) (h₀ , (κ , (refl , (refl , t)))) =
    lower k e ρ (‵ ι) h₀ , (κ , (refl , (refl , t)))
  mono𝒱 (suc k) e ρ ★ (h₀ , (i , (i′ , pl))) =
    lower k e ρ ★ h₀ ,
      (Inj-wk (leL e) i , (Inj-wk (leR e) i′ , payload-wk k e i i′ pl))
  mono𝒱 (suc k) {w′ = w′} e ρ (＇ X) (h₀ , hv) =
    lower k e ρ (＇ X) h₀ ,
      subst₂ₚ (λ α α′ → Sealed w′ α α′ _ _)
        (sym (σL-wk (leL e) (leR e) ρ X)) (sym (σR-wk (leL e) (leR e) ρ X))
        (Sealed-wk e hv)
  mono𝒱 (suc k) {w′ = w′} e ρ (A ⇒ B) {V} {V′} (h₀ , hf) =
    lower k e ρ (A ⇒ B) h₀ , up (λ {m″} {n″} → fun′ {m″} {n″})
    where
    fun′ : ∀ {m″ n″} (w″ : World (suc k) m″ n″) (e′ : w″ ⊒ w′)
      (W : Term m″) (W′ : Term n″) → Value W → Value W′
      → 𝒱 (suc k) w″ ((ρ ↑ᴵ e) ↑ᴵ e′) A W W′
      → ℰ (suc k) w″ ((ρ ↑ᴵ e) ↑ᴵ e′) B
          (wkTm (leL e′) (wkTm (leL e) V) · W)
          (wkTm (leR e′) (wkTm (leR e) V′) · W′)
    fun′ w″ e′ W W′ v v′ hW =
      ℰ-cong (sym (↑ᴵ-trans e′ e ρ))
        (cong (_· W) (sym (wkTm-∘ (leL e) (leL e′) (leL (⊒-trans e′ e)) V)))
        (cong (_· W′) (sym (wkTm-∘ (leR e) (leR e′) (leR (⊒-trans e′ e)) V′)))
        (down hf w″ (⊒-trans e′ e) W W′ v v′
          (𝒱-cong (↑ᴵ-trans e′ e ρ) refl refl hW))
  mono𝒱 (suc k) {w′ = w′} e ρ (`∀ B) {V} {V′} (h₀ , hf) =
    lower k e ρ (`∀ B) h₀ , up (λ {m″} {n″} → all′ {m″} {n″})
    where
    all′ : ∀ {m″ n″} (w″ : World (suc k) m″ n″) (e′ : w″ ⊒ w′)
      (r : Rel (suc k))
      → ℰ (suc k) (newPair w″ r) (extᴵ ((ρ ↑ᴵ e) ↑ᴵ e′)) B
          (wkTm (leL e′) (wkTm (leL e) V) •)
          (wkTm (leR e′) (wkTm (leR e) V′) •)
    all′ w″ e′ r =
      ℰ-cong (cong extᴵ (sym (↑ᴵ-trans e′ e ρ)))
        (cong _• (sym (wkTm-∘ (leL e) (leL e′) (leL (⊒-trans e′ e)) V)))
        (cong _• (sym (wkTm-∘ (leR e) (leR e′) (leR (⊒-trans e′ e)) V′)))
        (down hf w″ (⊒-trans e′ e) r)

  -- the lower stages, at the truncated worlds
  lower : ∀ k {w : World (suc k) m n} {w′ : World (suc k) m′ n′}
    (e : w′ ⊒ w) (ρ : Interp Δ m n) (A : Ty Δ) {V V′}
    → 𝒱 k ⌊ w ⌋ ρ A V V′
    → 𝒱 k ⌊ w′ ⌋ (ρ ↑ᴵ e) A (wkTm (leL e) V) (wkTm (leR e) V′)
  lower k e ρ A h = mono𝒱 k ⌊ e ⌋ᵉ ρ A h

  payload-wk : ∀ k {w : World (suc k) m n} {w′ : World (suc k) m′ n′}
    (e : w′ ⊒ w) {V : Term m} {V′ : Term n} (i : Inj V) (i′ : Inj V′)
    → payload k w (Gᵍ i) (Gᵍ i′) (W i) (W i′)
    → payload k w′ (Gᵍ (Inj-wk (leL e) i)) (Gᵍ (Inj-wk (leR e) i′))
        (W (Inj-wk (leL e) i)) (W (Inj-wk (leR e) i′))
  payload-wk k e (inj-view (＇ X) g a U refl)
    (inj-view (＇ X′) g′ a′ U′ refl) h = Sealed-wk e h
  payload-wk k e (inj-view (＇ X) g a U refl)
    (inj-view (‵ ι′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view (＇ X) g a U refl)
    (inj-view ★⇒★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view (＇ X) g a U refl)
    (inj-view ∀★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view (‵ ι) g a U refl)
    (inj-view (＇ X′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view (‵ ι) g a U refl)
    (inj-view (‵ ι′) g′ a′ U′ refl) (eq , (κ , (refl , (refl , t)))) =
    eq , (κ , (refl , (refl , t)))
  payload-wk k e (inj-view (‵ ι) g a U refl)
    (inj-view ★⇒★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view (‵ ι) g a U refl)
    (inj-view ∀★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view ★⇒★ g a U refl)
    (inj-view (＇ X′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view ★⇒★ g a U refl)
    (inj-view (‵ ι′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view ★⇒★ g a U refl)
    (inj-view ★⇒★ g′ a′ U′ refl) h = lower k e ∅ᴵ (★ ⇒ ★) h
  payload-wk k e (inj-view ★⇒★ g a U refl)
    (inj-view ∀★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view ∀★ g a U refl)
    (inj-view (＇ X′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view ∀★ g a U refl)
    (inj-view (‵ ι′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view ∀★ g a U refl)
    (inj-view ★⇒★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view ∀★ g a U refl)
    (inj-view ∀★ g′ a′ U′ refl) h = lower k e ∅ᴵ (`∀ ★) h

------------------------------------------------------------------------
-- Downward closure: stage k + 1 includes stage k
------------------------------------------------------------------------

𝒱-down : ∀ {w : World (suc k) m n} {ρ : Interp Δ m n} (A : Ty Δ) {V V′}
  → 𝒱 (suc k) w ρ A V V′ → 𝒱 k ⌊ w ⌋ ρ A V V′
𝒱-down (＇ X) (h₀ , h) = h₀
𝒱-down (‵ ι) (h₀ , h) = h₀
𝒱-down ★ (h₀ , h) = h₀
𝒱-down (A ⇒ B) (h₀ , h) = h₀
𝒱-down (`∀ B) (h₀ , h) = h₀
