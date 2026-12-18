{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.FreeTheorems (res : Resizing) where

-- File Charter:
--   * Free theorems of closed terms, read off the fundamental theorem
--     at a chosen relation for the binder's pair
--     (notes/parametricity.md, Section 9).  A type application is the
--     elaborator's binder `tyApp F B A = να:=A. F α ⟨c⟩`.
--   * `ident`: a term of type `∀X. X ⇒ X`, applied at A to a value V,
--     returns V exactly, for every A and every value V.

open import Data.Fin using (zero)
open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ) renaming (_,_ to _,ₛ_)
open import Data.Vec using ([]; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans; subst)

open import Types
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms hiding (subst)
open import Reduction
open import TyStore using (store-empty)
open import Elaborate using (tyApp)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res using (𝒱-cong; ℰ-cong)
open import proof.Param.Expr res using (ℰ-down; wkᴵ-refl; wkFin-refl)
open import proof.Param.Bind res using (wkF)
open import proof.Param.Fundamental res using (closed)
open import proof.Param.FreeKit res
open import proof.LR.Frame using (Frame; plug; app₁; cast)
open import proof.LR.Steps using (_—→^_[_]_)
open import proof.LR.Guarantee using (↠→^)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    m n : ℕ

-- the sealed type of a closed binder, renamed twice
closed⇑² : (A : Ty 0) (π : 1 ⇒ʳ n) (f : n ⇒ʳ m)
  → renameᵗ f (renameᵗ π (⇑ᵗ A)) ≡ wkTy (0≼ m) A
closed⇑² A π f = trans (renameᵗ-comp π f (⇑ᵗ A)) (closed⇑ A _)

wkV : (p : 0 ≼ m) (V : Term 0) → wkTm p V ≡ wkTm (0≼ m) V
wkV {m} p V = cong (λ r → wkTm r V) (≼-unique p (0≼ m))

wkTm-refl : (V : Term m) → wkTm ≼-refl V ≡ V
wkTm-refl V = renameᵗᵐ-id V

wkValue : (p : m ≼ n) {V : Term m} → Value V → Value (wkTm p V)
wkValue p v = renameᵗᵐ-preserves-Value (emb p) v

-- the payloads are V
Is : Term 0 → Payload
Is V {m} {n} U U′ = U ≐ wkTm (0≼ m) V ∧ U′ ≐ wkTm (0≼ n) V

Is-kripke : (V : Term 0) → PKripke (Is V)
Is-kripke V p q (refl , refl) = ≡→≐ (wk0ᵗᵐ p V) , ≡→≐ (wk0ᵗᵐ q V)

-- the left result is V
IsV : Term 0 → ∀ {m} → Term m → Prop
IsV V {m} W = W ≐ wkTm (0≼ m) V

IsL : Term 0 → Post
IsL V = Left (IsV V)

------------------------------------------------------------------------
-- ∀X. X ⇒ X
------------------------------------------------------------------------

module Ident (F : Term 0) (A : Ty 0) (V : Term 0) (v : Value V)
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ (＇ zero ⇒ ＇ zero)) F F) where

  open Chosen {A = A} {A′ = A} (Is-kripke V)

  c : sealᵐ ⊢ ＇ zero ⇒ ＇ zero ⇝ ⇑ᵗ A ⇒ ⇑ᵗ A
  c = 〖 zero , ⇑ᵗ A ↑ ＇ zero ⇒ ＇ zero 〗♯

  -- the function proxy's result, unsealed
  res𝒪 : ∀ j {m n} {w : World j m n} {α α′}
    → PairIn w α α′ (rS j)
    → ∀ {U U′} → Value U → Value U′
    → 𝒱 j w ((α ,ₛ α′) ∷ []) (＇ zero) U U′
    → ∀ {νL νR R R′} ⦃ md : νL ‼ α ≡ X♯ ⦄ ⦃ md′ : νR ‼ α′ ≡ X♯ ⦄
    → R ≡ wkTy (0≼ m) A → R′ ≡ wkTy (0≼ n) A
    → 𝒪 j (IsL V) (U ⟨ _♭_ {μ = νL} α R ⦃ md ⦄ ⟩)
        (U′ ⟨ _♭_ {μ = νR} α′ R′ ⦃ md′ ⦄ ⟩)
  res𝒪 zero pin u u′ h eR eR′ = tt
  res𝒪 (suc j) {w = w} {α} {α′} pin u u′ h {νL} {νR} ⦃ md ⦄ ⦃ md′ ⦄ eR eR′ =
    unseal𝒪 j {w = w} {α} {α′} {IsL V} pin (λ _ _ l → proj₁ l) {νL = νL} {νR = νR}
      ⦃ md = md ⦄ ⦃ md′ = md′ ⦄ eR eR′ u u′ h
    where
    proj₁ : ∀ {P Q : Prop} → P ∧ Q → P
    proj₁ (p , q) = p

  H : ∀ j {m n} {w : World j m n} (π : 1 ⇒ʳ m) (π′ : 1 ⇒ʳ n)
    → PairIn w (π zero) (π′ zero) (rS j)
    → ∀ {νL νR} (eL : ∀ X → νL ‼ π X ≡ sealᵐ ‼ X)
      (eR : ∀ X → νR ‼ π′ X ≡ sealᵐ ‼ X)
    → ∀ {W W′} → Value W → Value W′
    → 𝒱 j w ((π zero ,ₛ π′ zero) ∷ []) (＇ zero ⇒ ＇ zero) W W′
    → 𝒪 j (Plug (app₁ V) (app₁ V) (IsL V))
        (W ⟨ rename⇝ {μ′ = νL} π eL c ⟩) (W′ ⟨ rename⇝ {μ′ = νR} π′ eR c ⟩)
  H zero π π′ pin eL eR u u′ hW = tt
  H (suc j) {m} {n} {w} π π′ pin {νL} {νR} eL eR {W} {W′} u u′ (h₀ , hf) =
    𝒪-val (suc j) {Q = Plug (app₁ V) (app₁ V) (IsL V)}
      (u 《 fun 》) (u′ 《 fun 》) app
    where
    ρ = (π zero ,ₛ π′ zero) ∷ []

    -- the unseal at the end, at any representation that is A
    hyp : ∀ j₂ {m₂ n₂} {w₂ : World j₂ m₂ n₂} {ρ₂}
      → At (π zero) (π′ zero) j₂ w₂ ρ₂
      → ∀ {U U′} → Value U → Value U′ → 𝒱 j₂ w₂ ρ₂ (＇ zero) U U′
      → ∀ {νL νR R R′} ⦃ md : νL ‼ π zero ≡ X♯ ⦄
        ⦃ md′ : νR ‼ π′ zero ≡ X♯ ⦄
      → (∀ {m₃} (f : m ⇒ʳ m₃) → renameᵗ f R ≡ wkTy (0≼ m₃) A)
      → (∀ {n₃} (f : n ⇒ʳ n₃) → renameᵗ f R′ ≡ wkTy (0≼ n₃) A)
      → Plug (cast (_♭_ {μ = νL} (π zero) R ⦃ md ⦄))
          (cast (_♭_ {μ = νR} (π′ zero) R′ ⦃ md′ ⦄)) (IsL V) j₂ U U′
    hyp j₂ {w₂ = w₂} a u₀ u₀′ h eR eR′ p₃ q₃ =
      res𝒪 j₂
        (subst (λ ρ₀ → PairIn w₂ (σL ρ₀ zero) (σR ρ₀ zero) (rS j₂))
          (atNames a p₃ q₃) (At.pin a))
        u₀ u₀′ (𝒱-cong (atNames a p₃ q₃) refl refl h) ⦃ md = _ ⦄
        ⦃ md′ = _ ⦄ (eR _) (eR′ _)

    app : Plug (app₁ V) (app₁ V) (IsL V) (suc j)
      (W ⟨ rename⇝ {μ′ = νL} π eL c ⟩) (W′ ⟨ rename⇝ {μ′ = νR} π′ eR c ⟩)
    app p q =
      𝒪-antiL {Q = IsL V} (pure-step (β-⇒ u (wkValue p v)))
        (𝒪-antiR j {Q = IsL V} (↠-step (pure-step (β-⇒ u′ (wkValue q v))) ↠-refl)
          (𝒪-frame j {Q = IsL V} (cast _) (cast _)
            (ℰ-𝒪 {A = ＇ zero} (At (π zero) (π′ zero)) At-down At-ext
              (λ j₂ a u₀ u₀′ h → hyp j₂ a u₀ u₀′ h ⦃ md = _ ⦄ ⦃ md′ = _ ⦄
                (closed⇑² A π)
                (closed⇑² A π′))
              j
              (At-down {w = w} (at ≼-refl ≼-refl (sym (wkFin-refl _))
                (sym (wkFin-refl _)) pin))
              (ℰ-down j
                (ℰ-cong (wkᴵ-refl ρ) (cong (_· _) (wkTm-refl W))
                  (cong (_· _) (wkTm-refl W′))
                  (down hf w (⊒-refl {w = w}) _ _
                    (wkValue p v 《 seal ⦃ _ ⦄ 》)
                    (wkValue q v 《 seal ⦃ _ ⦄ 》)
                    (𝒱-cong {k = suc j} {w = w} {A = ＇ zero}
                      (sym (wkᴵ-refl ρ)) refl refl
                      (seal𝒱 (suc j) {w = w} pin ⦃ md = _ ⦄ ⦃ md′ = _ ⦄
                        (closed⇑ A π) (closed⇑ A π′)
                        (≡→≐ (wkV p V) , ≡→≐ (wkV q V))))))))))

  ident𝒪 : ∀ k → 𝒪 k (IsL V) (tyApp F (＇ zero ⇒ ＇ zero) A · V)
    (tyApp F (＇ zero ⇒ ＇ zero) A · V)
  ident𝒪 k = 𝒪-frame k (app₁ V) (app₁ V) (binder𝒪 c c hF H k)

ident : ∀ {F : Term 0} {A : Ty 0} {V : Term 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero) → Value V
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F (＇ zero ⇒ ＇ zero) A · V —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) V
ident {F} {A} {V} d v r w =
  leftOf {P = IsV V} (adequate (Ident.ident𝒪 F A V v (closed d)) r w)
