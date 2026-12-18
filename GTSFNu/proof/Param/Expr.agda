{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Expr (res : Resizing) where

-- File Charter:
--   * The expression relation's basic closure properties
--     (notes/parametricity.md, Section 6): values are expressions
--     (`ℰ-val`), a blaming right program matches a blaming left one
--     (`ℰ-blame`), steps may be prepended on the right (`ℰ-antiR`,
--     which also forgets right allocations and pairs of the world) and
--     on the left (`ℰ-antiL`).
--   * Store changes weaken as `emb` does (`embedᶜˢ-emb`), so a run's
--     store changes and a world extension's sizes give the same
--     renaming.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; map)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans)

open import Types
open import Consistency using (_↪ᵗ_; id↪ᵗ; skip; toRenameᵗ; _∘↪_)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.LR.Steps using (embedᶜ; embedᶜˢ)
open import proof.Reduction using (_++χ_; composeReduction)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.Reduction.Determinism using (blame-no-step)
open import Determinism using (det)
open import proof.TypeInTermSubst using (toRename-id-eq;
  renameᵗ-pointwise-id)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ m₁ n₁ : ℕ

------------------------------------------------------------------------
-- Runs weaken as emb does
------------------------------------------------------------------------

stepsLe : StoreChanges m n → m ≼ n
stepsLe [] = ≼-refl
stepsLe (χ ∷ χs) = ≼-trans (stepLe χ) (stepsLe χs)

embedᶜ-emb : (χ : StoreChange m n) → embedᶜ χ ≡ emb (stepLe χ)
embedᶜ-emb keep = refl
embedᶜ-emb (bind A) = refl

embedᶜˢ-emb : (χs : StoreChanges m n) → embedᶜˢ χs ≡ emb (stepsLe χs)
embedᶜˢ-emb [] = refl
embedᶜˢ-emb (χ ∷ χs) =
  trans (cong₂ _∘↪_ (embedᶜˢ-emb χs) (embedᶜ-emb χ))
    (emb-trans (stepLe χ) (stepsLe χs))

------------------------------------------------------------------------
-- The identity weakening
------------------------------------------------------------------------

wkTy-refl : (A : Ty m) → wkTy ≼-refl A ≡ A
wkTy-refl A = renameᵗ-pointwise-id _ A toRename-id-eq

wkFin-refl : (α : TyVar m) → wkFin ≼-refl α ≡ α
wkFin-refl α = toRename-id-eq α

wkᴵ-refl : (ρ : Interp Δ m n) → wkᴵ ≼-refl ≼-refl ρ ≡ ρ
wkᴵ-refl [] = refl
wkᴵ-refl ((α , α′) ∷ ρ) =
  cong₂ _∷_ (cong₂ _,_ (wkFin-refl α) (wkFin-refl α′)) (wkᴵ-refl ρ)

------------------------------------------------------------------------
-- Values and blame
------------------------------------------------------------------------

value≢blame : ∀ {V : Term m} → Value V → V ≡ blame → ⊥
value≢blame () refl

ℰ-val : ∀ k {w : World k m n} {ρ : Interp Δ m n} {A V V′}
  → Value V → Value V′ → 𝒱 k w ρ A V V′ → ℰ k w ρ A V V′
ℰ-val zero v v′ h = tt
ℰ-val (suc k) {w = w} {ρ} {A} {V} {V′} v v′ h =
  (λ _ → up (_ , ([] , (V′ , (w , (⊒-refl , (∣ ↠-refl ∣ ,
    (∣ v′ ∣ , 𝒱-cong (sym (wkᴵ-refl ρ)) refl refl h))))))))
  , (λ eq → absurdₚ (value≢blame v eq))
  , (λ χ M₁ s → absurdₚ (value-no-step v s))

ℰ-blame : ∀ k {w : World k m n} {ρ : Interp Δ m n} {A} {M′ : Term n}
  {n′} {χs : StoreChanges n n′}
  → M′ —↠[ χs ] blame → ℰ k w ρ A blame M′
ℰ-blame zero run = tt
ℰ-blame (suc k) {n′ = n′} {χs = χs} run =
  (λ ())
  , (λ _ → n′ , (χs , ∣ run ∣))
  , (λ χ M₁ s → absurdₚ (blame-no-step s))

------------------------------------------------------------------------
-- Downward closure
------------------------------------------------------------------------

mutual
  ℰ-down : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A M M′}
    → ℰ (suc k) w ρ A M M′ → ℰ k ⌊ w ⌋ ρ A M M′
  ℰ-down zero h = tt
  ℰ-down (suc k) {w = w} {ρ} {A} {M} {M′} (val , (bl , st)) =
    (λ v → up (go (down (val v))))
    , bl
    , (λ χ M₁ s → ℰ-downStep k {w = w} χ (st χ M₁ s))
    where
    go : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges _ n′ ] ∃ₚ[ V′ ∈ Term n′ ]
         ∃ₚ[ w′ ∈ World (suc (suc k)) _ n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
          (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ 𝒱 (suc (suc k)) w′ (ρ ↑ᴵ e) A M V′)
      → ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges _ n′ ] ∃ₚ[ V′ ∈ Term n′ ]
         ∃ₚ[ w′ ∈ World (suc k) _ n′ ] ∃ₚ[ e ∈ w′ ⊒ ⌊ w ⌋ ]
          (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e) A M V′)
    go (n′ , (χs , (V′ , (w′ , (e , (r , (v′ , rel))))))) =
      n′ , (χs , (V′ , (⌊ w′ ⌋ , (⌊ e ⌋ᵉ , (r , (v′ , 𝒱-down A rel))))))

  -- one stage down after a left step
  ℰ-downStep : ∀ k {m₁} {w : World (suc (suc k)) m n} {ρ : Interp Δ m n}
    {A} (χ : StoreChange m m₁) {M₁ M′}
    → ℰ (suc k) (stepW χ ⌊ w ⌋) (stepᴵ χ ρ) A M₁ M′
    → ℰ k (stepW χ ⌊ ⌊ w ⌋ ⌋) (stepᴵ χ ρ) A M₁ M′
  ℰ-downStep k keep h = ℰ-down k h
  ℰ-downStep k (bind B) h = ℰ-down k h

------------------------------------------------------------------------
-- Prepending steps
------------------------------------------------------------------------

-- the step of the left world along a right extension
stepExt : ∀ {k} {w : World (suc k) m n} {w₁ : World (suc k) m n₁}
  (χ : StoreChange m m₁) (e : w₁ ⊒ w)
  → stepW χ ⌊ w₁ ⌋ ⊒ stepW χ ⌊ w ⌋
stepExt keep e = ⌊ e ⌋ᵉ
stepExt (bind A) e =
  mkExt ≼-refl (leR e) (new ⌊ e ⌋ᵉ) (grow ⌊ e ⌋ᵉ)

stepExt-ρ : ∀ {k} {w : World (suc k) m n} {w₁ : World (suc k) m n₁}
  (χ : StoreChange m m₁) (e : w₁ ⊒ w) (ρ : Interp Δ m n)
  → stepᴵ χ (ρ ↑ᴵ e) ≡ stepᴵ χ ρ ↑ᴵ stepExt χ e
stepExt-ρ keep e ρ = refl
stepExt-ρ (bind A) e ρ =
  trans (wkᴵ-trans (leL e) (≼-step ≼-refl) (leR e) ≼-refl ρ)
    (trans (wkᴵ-≡ (≼-trans (leL e) (≼-step ≼-refl))
                  (≼-trans (≼-step ≼-refl) ≼-refl)
                  (≼-trans (leR e) ≼-refl) (≼-trans ≼-refl (leR e)) ρ)
      (sym (wkᴵ-trans (≼-step ≼-refl) ≼-refl ≼-refl (leR e) ρ)))

-- right steps, forgetting the right allocations and pairs they made
ℰ-antiR : ∀ k {m n n₁} {w : World k m n} {w₁ : World k m n₁} (e : w₁ ⊒ w)
  {ρ : Interp Δ m n} {A} {M : Term m} {M′ : Term n} {M₁′ : Term n₁}
  {χs : StoreChanges n n₁}
  → M′ —↠[ χs ] M₁′ → ℰ k w₁ (ρ ↑ᴵ e) A M M₁′ → ℰ k w ρ A M M′
ℰ-antiR zero e run h = tt
ℰ-antiR (suc k) {m} {w = w} {w₁} e {ρ} {A} {M} {M′} {M₁′} {χs} run
    (val , (bl , st)) =
  (λ v → up (goV (down (val v))))
  , (λ eq → goB (bl eq))
  , (λ χ M₂ s →
      ℰ-antiR k (stepExt χ e) run
        (ℰ-cong (stepExt-ρ χ e ρ) refl refl (st χ M₂ s)))
  where
  goV : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs₂ ∈ StoreChanges _ n′ ] ∃ₚ[ V′ ∈ Term n′ ]
       ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e′ ∈ w′ ⊒ w₁ ]
        (∥ M₁′ —↠[ χs₂ ] V′ ∥ ∧ ∥ Value V′ ∥
         ∧ 𝒱 (suc k) w′ ((ρ ↑ᴵ e) ↑ᴵ e′) A M V′)
    → ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs₂ ∈ StoreChanges _ n′ ] ∃ₚ[ V′ ∈ Term n′ ]
       ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e′ ∈ w′ ⊒ w ]
        (∥ M′ —↠[ χs₂ ] V′ ∥ ∧ ∥ Value V′ ∥
         ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e′) A M V′)
  goV (n′ , (χs₂ , (V′ , (w′ , (e′ , (∣ r ∣ , (v′ , rel))))))) =
    n′ , (χs ++χ χs₂ , (V′ , (w′ , (⊒-trans e′ e ,
      (∣ composeReduction run r ∣ ,
        (v′ , 𝒱-cong (↑ᴵ-trans e′ e ρ) refl refl rel))))))
  goB : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs₂ ∈ StoreChanges _ n′ ]
          ∥ M₁′ —↠[ χs₂ ] blame ∥
    → ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs₂ ∈ StoreChanges _ n′ ] ∥ M′ —↠[ χs₂ ] blame ∥
  goB (n′ , (χs₂ , ∣ r ∣)) =
    n′ , (χs ++χ χs₂ , ∣ composeReduction run r ∣)

-- a left step
ℰ-antiL : ∀ k {m n m₁} {w : World (suc k) m n} {ρ : Interp Δ m n} {A}
  {M : Term m} {M′ : Term n} {χ : StoreChange m m₁} {M₁ : Term m₁}
  → M —→[ χ ] M₁ → ℰ k (stepW χ ⌊ w ⌋) (stepᴵ χ ρ) A M₁ M′
  → ℰ (suc k) w ρ A M M′
ℰ-antiL k {m} {m₁ = m₁} {w = w} {ρ} {A} {M} {M′} {χ} {M₁} s h =
  (λ v → absurdₚ (value-no-step v s))
  , (λ eq → absurdₚ (blame-step eq s))
  , (λ χ′ M₂ s′ → substₚ P (det s s′) h)
  where
  P : Σ TyCtx (λ Δ′ → StoreChange m Δ′ × Term Δ′) → Prop
  P (Δ′ , (χ″ , N)) = ℰ k (stepW χ″ ⌊ w ⌋) (stepᴵ χ″ ρ) A N M′
  blame-step : ∀ {N : Term m₁} → M ≡ blame → M —→[ χ ] N → ⊥
  blame-step refl s = blame-no-step s
