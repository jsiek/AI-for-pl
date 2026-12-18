{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.FreeTheorems (res : Resizing) where

-- File Charter:
--   * Free theorems of closed terms, read off the fundamental theorem
--     at a chosen relation for the binder's pair
--     (notes/parametricity.md, Section 9).  A type application is the
--     elaborator's binder `tyApp F B A = να:=A. F α ⟨c⟩`.
--   * Each theorem has a relational form (`*-rel`: two runs, at types
--     A and A′, with arguments related by P) and an exact form read
--     off it.  The exact forms hold for every type and every value
--     argument: the binder's seals make the arguments opaque.

open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero)
open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ) renaming (_,_ to _,ₛ_)
open import Data.Vec using ([]; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans; subst)

open import Types
open import Consistency hiding (empty)
open import Coercion hiding (Sealed)
open import CastTerms hiding (subst)
open import Reduction
open import TyStore using (store-empty)
open import Primitives using (Const; constTy)
open import Elaborate using (tyApp)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Fundamental res using (closed)
open import proof.Param.FreeKit res
open import proof.LR.Frame using (app₁; cast)

open Resizing.Resizing res

private
  variable
    m n : ℕ

X : Ty 1
X = ＇ zero

∅⊢_⦂_ : Term 0 → Ty 0 → Set
∅⊢ M ⦂ A = ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A

-- the right program returns W′, and W, W′ are weakenings of closed
-- values related by P
Out : CRel → Term m → Term 0 → Prop
Out P W M′ =
  ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
    (∥ M′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥ ∧ Lift P W W′)

First : Term 0 → CRel
First a V V′ = V ≐ a

first : ∀ {a} {W : Term m} {M′} → Out (First a) W M′ → W ≐ wkTm (0≼ m) a
first (_ , (_ , (_ , (_ , (_ , (V , (V′ , (refl , (e , _))))))))) = e

OneOf : Term 0 → Term 0 → CRel
OneOf a b V V′ = V ≐ a ∨ V ≐ b

oneOf : ∀ {a b} {W : Term m} {M′} → Out (OneOf a b) W M′
  → W ≐ wkTm (0≼ m) a ∨ W ≐ wkTm (0≼ m) b
oneOf (_ , (_ , (_ , (_ , (_ , (V , (V′ , (inl refl , (e , _))))))))) =
  inl e
oneOf (_ , (_ , (_ , (_ , (_ , (V , (V′ , (inr refl , (e , _))))))))) =
  inr e

------------------------------------------------------------------------
-- ∀X. X ⇒ X
------------------------------------------------------------------------

module Ident (A A′ : Ty 0) (P : CRel) {F : Term 0}
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ (X ⇒ X)) F F)
    {a a′ : Term 0} (va : Value a) (va′ : Value a′) (pa : P a a′) where

  open Chosen A A′ P

  c : (B : Ty 0) → sealᵐ ⊢ X ⇒ X ⇝ ⇑ᵗ B ⇒ ⇑ᵗ B
  c B = 〖 zero , ⇑ᵗ B ↑ X ⇒ X 〗♯

  H : ∀ j {m n} {w : World j m n} (π : 1 ⇒ʳ m) (π′ : 1 ⇒ʳ n)
    → PairIn w (π zero) (π′ zero) (rS j)
    → ∀ {νL νR} (eL : ∀ X → νL ‼ π X ≡ sealᵐ ‼ X)
      (eR : ∀ X → νR ‼ π′ X ≡ sealᵐ ‼ X)
    → ∀ {W W′} → Value W → Value W′
    → 𝒱 j w ((π zero ,ₛ π′ zero) ∷ []) (X ⇒ X) W W′
    → 𝒪 j (Plug (app₁ a) (app₁ a′) (LiftQ P))
        (W ⟨ rename⇝ {μ′ = νL} π eL (c A) ⟩)
        (W′ ⟨ rename⇝ {μ′ = νR} π′ eR (c A′) ⟩)
  H zero π π′ pin eL eR u u′ hW = tt
  H (suc j) {w = w} π π′ pin eL eR u u′ hW =
    𝒪-val (suc j) {Q = Plug (app₁ a) (app₁ a′) (LiftQ P)}
      (u 《 fun 》) (u′ 《 fun 》)
      (λ p q → applySeal j {w = w} {Q = LiftQ P} pin u u′ hW
        ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ (isA⇑ A π) (isA⇑ A′ π′)
        (wkValue p va) (wkValue q va′) (lift pa p q)
        (unsealAt (λ _ _ l → l) ⦃ md = _ ⦄ ⦃ md′ = _ ⦄
          (isA⇑ A π) (isA⇑ A′ π′)))

  run : ∀ k → 𝒪 k (LiftQ P) (tyApp F (X ⇒ X) A · a)
    (tyApp F (X ⇒ X) A′ · a′)
  run k = 𝒪-frame k (app₁ a) (app₁ a′) (binder𝒪 (c A) (c A′) hF H k)

ident-rel : ∀ {F a a′ : Term 0} {A A′ : Ty 0} (P : CRel)
  → ∅⊢ F ⦂ `∀ (X ⇒ X) → Value a → Value a′ → P a a′
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F (X ⇒ X) A · a —↠[ χs ] W → Value W
  → Out P W (tyApp F (X ⇒ X) A′ · a′)
ident-rel {A = A} {A′} P d va va′ pa r w =
  adequate (Ident.run A A′ P (closed d) va va′ pa) r w

ident : ∀ {F a : Term 0} {A : Ty 0}
  → ∅⊢ F ⦂ `∀ (X ⇒ X) → Value a
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F (X ⇒ X) A · a —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) a
ident {a = a} {A} d va r w =
  first (ident-rel {A = A} {A′ = A} (First a) d va va refl r w)

------------------------------------------------------------------------
-- ∀X. X ⇒ X ⇒ X
------------------------------------------------------------------------

module Choice (A A′ : Ty 0) (P : CRel) {F : Term 0}
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ (X ⇒ X ⇒ X)) F F)
    {a a′ b b′ : Term 0} (va : Value a) (va′ : Value a′)
    (vb : Value b) (vb′ : Value b′) (pa : P a a′) (pb : P b b′) where

  open Chosen A A′ P

  c : (B : Ty 0) → sealᵐ ⊢ X ⇒ X ⇒ X ⇝ ⇑ᵗ B ⇒ ⇑ᵗ B ⇒ ⇑ᵗ B
  c B = 〖 zero , ⇑ᵗ B ↑ X ⇒ X ⇒ X 〗♯

  Q₁ : Post
  Q₁ = Plug (app₁ b) (app₁ b′) (LiftQ P)

  H : ∀ j {m n} {w : World j m n} (π : 1 ⇒ʳ m) (π′ : 1 ⇒ʳ n)
    → PairIn w (π zero) (π′ zero) (rS j)
    → ∀ {νL νR} (eL : ∀ X → νL ‼ π X ≡ sealᵐ ‼ X)
      (eR : ∀ X → νR ‼ π′ X ≡ sealᵐ ‼ X)
    → ∀ {W W′} → Value W → Value W′
    → 𝒱 j w ((π zero ,ₛ π′ zero) ∷ []) (X ⇒ X ⇒ X) W W′
    → 𝒪 j (Plug (app₁ a) (app₁ a′) Q₁)
        (W ⟨ rename⇝ {μ′ = νL} π eL (c A) ⟩)
        (W′ ⟨ rename⇝ {μ′ = νR} π′ eR (c A′) ⟩)
  H zero π π′ pin eL eR u u′ hW = tt
  H (suc j) {w = w} π π′ pin eL eR u u′ hW =
    𝒪-val (suc j) {Q = Plug (app₁ a) (app₁ a′) Q₁}
      (u 《 fun 》) (u′ 《 fun 》)
      (λ p q → applySeal j {w = w} {Q = Q₁} pin u u′ hW
        ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ (isA⇑ A π) (isA⇑ A′ π′)
        (wkValue p va) (wkValue q va′) (lift pa p q)
        (λ j₂ a₂ u₂ u₂′ h₂ → sealApp vb vb′ pb j₂ a₂ u₂ u₂′ h₂
          ⦃ s = _ ⦄ ⦃ s′ = _ ⦄ ⦃ o = _ ⦄ ⦃ o′ = _ ⦄
          (isA⇑ A π) (isA⇑ A′ π′)))

  run : ∀ k → 𝒪 k (LiftQ P) (tyApp F (X ⇒ X ⇒ X) A · a · b)
    (tyApp F (X ⇒ X ⇒ X) A′ · a′ · b′)
  run k = 𝒪-frame k (app₁ b) (app₁ b′)
    (𝒪-frame k (app₁ a) (app₁ a′) (binder𝒪 (c A) (c A′) hF H k))

choice-rel : ∀ {F a a′ b b′ : Term 0} {A A′ : Ty 0} (P : CRel)
  → ∅⊢ F ⦂ `∀ (X ⇒ X ⇒ X)
  → Value a → Value a′ → Value b → Value b′ → P a a′ → P b b′
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F (X ⇒ X ⇒ X) A · a · b —↠[ χs ] W → Value W
  → Out P W (tyApp F (X ⇒ X ⇒ X) A′ · a′ · b′)
choice-rel {A = A} {A′} P d va va′ vb vb′ pa pb r w =
  adequate (Choice.run A A′ P (closed d) va va′ vb vb′ pa pb) r w

choice : ∀ {F a b : Term 0} {A : Ty 0}
  → ∅⊢ F ⦂ `∀ (X ⇒ X ⇒ X) → Value a → Value b
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F (X ⇒ X ⇒ X) A · a · b —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) a ∨ W ≐ wkTm (0≼ m) b
choice {a = a} {b} {A} d va vb r w =
  oneOf (choice-rel {A = A} {A′ = A} (OneOf a b) d va va vb vb
    (inl refl) (inr refl) r w)

------------------------------------------------------------------------
-- ∀X. X ⇒ ι
------------------------------------------------------------------------

Any : CRel
Any V V′ = ⊤ₚ

-- the results are one constant of base type ι
SameConst : Base → Post
SameConst ι j W W′ =
  ∃ₚ[ κ ∈ Const ] (W ≐ $ κ ∧ W′ ≐ $ κ ∧ constTy {0} κ ≐ ‵ ι)

module ConstFn (A A′ : Ty 0) (ι : Base) {F : Term 0}
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ (X ⇒ ‵ ι)) F F)
    {a a′ : Term 0} (va : Value a) (va′ : Value a′) where

  open Chosen A A′ Any

  c : (B : Ty 0) → sealᵐ ⊢ X ⇒ ‵ ι ⇝ ⇑ᵗ B ⇒ ‵ ι
  c B = 〖 zero , ⇑ᵗ B ↑ X ⇒ ‵ ι 〗♯

  -- the result cast `id ι`, around related constants
  result : ∀ j₂ {m₂ n₂} {w₂ : World j₂ m₂ n₂} {ρ₂ : Interp 1 m₂ n₂}
    {m₀ n₀} {μ : Env∼ m₀} {μ′ : Env∼ n₀}
    → ∀ {U : Term m₂} {U′ : Term n₂} → 𝒱 j₂ w₂ ρ₂ (‵ ι) U U′
    → Plug (cast (id {μ = μ} (‵ ι))) (cast (id {μ = μ′} (‵ ι)))
        (SameConst ι) j₂ U U′
  result zero h p q = tt
  result (suc j) (h₀ , (κ , (refl , (refl , t)))) p q =
    𝒪-antiL {Q = SameConst ι} (pure-step (β-id ($ κ)))
      (𝒪-antiR j {Q = SameConst ι}
        (↠-step (pure-step (β-id ($ κ))) ↠-refl)
        (𝒪-val j ($ κ) ($ κ) (κ , (refl , (refl , t)))))

  H : ∀ j {m n} {w : World j m n} (π : 1 ⇒ʳ m) (π′ : 1 ⇒ʳ n)
    → PairIn w (π zero) (π′ zero) (rS j)
    → ∀ {νL νR} (eL : ∀ X → νL ‼ π X ≡ sealᵐ ‼ X)
      (eR : ∀ X → νR ‼ π′ X ≡ sealᵐ ‼ X)
    → ∀ {W W′} → Value W → Value W′
    → 𝒱 j w ((π zero ,ₛ π′ zero) ∷ []) (X ⇒ ‵ ι) W W′
    → 𝒪 j (Plug (app₁ a) (app₁ a′) (SameConst ι))
        (W ⟨ rename⇝ {μ′ = νL} π eL (c A) ⟩)
        (W′ ⟨ rename⇝ {μ′ = νR} π′ eR (c A′) ⟩)
  H zero π π′ pin eL eR u u′ hW = tt
  H (suc j) {w = w} π π′ pin eL eR u u′ hW =
    𝒪-val (suc j) {Q = Plug (app₁ a) (app₁ a′) (SameConst ι)}
      (u 《 fun 》) (u′ 《 fun 》)
      (λ p q → applySeal j {w = w} {Q = SameConst ι} pin u u′ hW
        ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ (isA⇑ A π) (isA⇑ A′ π′)
        (wkValue p va) (wkValue q va′) (lift {P = Any} {V = a} {V′ = a′} tt p q)
        (λ j₂ _ _ _ h → result j₂ h))

  run : ∀ k → 𝒪 k (SameConst ι) (tyApp F (X ⇒ ‵ ι) A · a)
    (tyApp F (X ⇒ ‵ ι) A′ · a′)
  run k = 𝒪-frame k (app₁ a) (app₁ a′) (binder𝒪 (c A) (c A′) hF H k)

-- any two arguments, at any two types, give one constant
const : ∀ {F a a′ : Term 0} {A A′ : Ty 0} {ι : Base}
  → ∅⊢ F ⦂ `∀ (X ⇒ ‵ ι) → Value a → Value a′
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F (X ⇒ ‵ ι) A · a —↠[ χs ] W → Value W
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
      (∥ tyApp F (X ⇒ ‵ ι) A′ · a′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ SameConst ι 1 W W′)
const {A = A} {A′} {ι} d va va′ r w =
  adequate (ConstFn.run A A′ ι (closed d) va va′) r w

------------------------------------------------------------------------
-- ∀X. X
------------------------------------------------------------------------

None : CRel
None V V′ = ⊥ₚ

Never : Post
Never j W W′ = ⊥ₚ

module Empty (A : Ty 0) {F : Term 0}
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ X) F F) where

  open Chosen A A None

  c : sealᵐ ⊢ X ⇝ ⇑ᵗ A
  c = 〖 zero , ⇑ᵗ A ↑ X 〗♯

  noPayload : ∀ {U : Term m} {U′ : Term n} → Value U → Value U′
    → Lift None U U′ → ⊥ₚ
  noPayload u u′ (V , (V′ , (() , _)))

  H : ∀ j {m n} {w : World j m n} (π : 1 ⇒ʳ m) (π′ : 1 ⇒ʳ n)
    → PairIn w (π zero) (π′ zero) (rS j)
    → ∀ {νL νR} (eL : ∀ X → νL ‼ π X ≡ sealᵐ ‼ X)
      (eR : ∀ X → νR ‼ π′ X ≡ sealᵐ ‼ X)
    → ∀ {W W′} → Value W → Value W′
    → 𝒱 j w ((π zero ,ₛ π′ zero) ∷ []) X W W′
    → 𝒪 j Never (W ⟨ rename⇝ {μ′ = νL} π eL c ⟩)
        (W′ ⟨ rename⇝ {μ′ = νR} π′ eR c ⟩)
  H j {w = w} π π′ pin {νL} {νR} eL eR u u′ h =
    unseal𝒪 j {w = w} {Q = Never} pin (λ u u′ l → noPayload u u′ l)
      {νL = νL} {νR = νR}
      ⦃ md = _ ⦄ ⦃ md′ = _ ⦄
      (isA-at (isA⇑ A π)) (isA-at (isA⇑ A π′)) u u′ h

  run : ∀ k → 𝒪 k Never (tyApp F X A) (tyApp F X A)
  run k = binder𝒪 c c hF H k

-- no type application of a term of type ∀X. X returns a value
empty : ∀ {F : Term 0} {A : Ty 0}
  → ∅⊢ F ⦂ `∀ X
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F X A —↠[ χs ] W → Value W → ⊥
empty {F} {A} d r w =
  ⊥ₚ-elim (never (adequate (Empty.run A (closed d)) r w))
  where
  never : ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
      (∥ tyApp F X A —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥ ∧ ⊥ₚ) → ⊥ₚ
  never (_ , (_ , (_ , (_ , (_ , ())))))

------------------------------------------------------------------------
-- ∀X. (X ⇒ X) ⇒ X ⇒ X, at the identity
------------------------------------------------------------------------

IterTy : Ty 1
IterTy = (X ⇒ X) ⇒ X ⇒ X

idᵗ : Term 0
idᵗ = ƛ (` 0)

module Iter (A A′ : Ty 0) (P : CRel) {F : Term 0}
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ IterTy) F F)
    {z z′ : Term 0} (vz : Value z) (vz′ : Value z′) (pz : P z z′) where

  open Chosen A A′ P

  c : (B : Ty 0) → sealᵐ ⊢ IterTy ⇝ (⇑ᵗ B ⇒ ⇑ᵗ B) ⇒ ⇑ᵗ B ⇒ ⇑ᵗ B
  c B = 〖 zero , ⇑ᵗ B ↑ IterTy 〗♯

  Q₁ : Post
  Q₁ = Plug (app₁ z) (app₁ z′) (LiftQ P)

  H : ∀ j {m n} {w : World j m n} (π : 1 ⇒ʳ m) (π′ : 1 ⇒ʳ n)
    → PairIn w (π zero) (π′ zero) (rS j)
    → ∀ {νL νR} (eL : ∀ X → νL ‼ π X ≡ sealᵐ ‼ X)
      (eR : ∀ X → νR ‼ π′ X ≡ sealᵐ ‼ X)
    → ∀ {W W′} → Value W → Value W′
    → 𝒱 j w ((π zero ,ₛ π′ zero) ∷ []) IterTy W W′
    → 𝒪 j (Plug (app₁ idᵗ) (app₁ idᵗ) Q₁)
        (W ⟨ rename⇝ {μ′ = νL} π eL (c A) ⟩)
        (W′ ⟨ rename⇝ {μ′ = νR} π′ eR (c A′) ⟩)
  H zero π π′ pin eL eR u u′ hW = tt
  H (suc j) {w = w} π π′ pin eL eR u u′ hW =
    𝒪-val (suc j) {Q = Plug (app₁ idᵗ) (app₁ idᵗ) Q₁}
      (u 《 fun 》) (u′ 《 fun 》)
      (λ p q → apply𝒪 j {w = w} {Q = Q₁} pin u u′ hW (ƛ _) (ƛ _)
        ((ƛ _) 《 fun 》) ((ƛ _) 《 fun 》)
        (idWrap𝒱 (suc j) {w = w} pin ⦃ o = _ ⦄ ⦃ s = _ ⦄ ⦃ o′ = _ ⦄
          ⦃ s′ = _ ⦄ (isA⇑ A π) (isA⇑ A′ π′))
        (λ j₂ a₂ u₂ u₂′ h₂ → sealApp vz vz′ pz j₂ a₂ u₂ u₂′ h₂
          ⦃ s = _ ⦄ ⦃ s′ = _ ⦄ ⦃ o = _ ⦄ ⦃ o′ = _ ⦄
          (isA⇑ A π) (isA⇑ A′ π′)))

  run : ∀ k → 𝒪 k (LiftQ P) (tyApp F IterTy A · idᵗ · z)
    (tyApp F IterTy A′ · idᵗ · z′)
  run k = 𝒪-frame k (app₁ z) (app₁ z′)
    (𝒪-frame k (app₁ idᵗ) (app₁ idᵗ) (binder𝒪 (c A) (c A′) hF H k))

iter-rel : ∀ {F z z′ : Term 0} {A A′ : Ty 0} (P : CRel)
  → ∅⊢ F ⦂ `∀ IterTy → Value z → Value z′ → P z z′
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F IterTy A · idᵗ · z —↠[ χs ] W → Value W
  → Out P W (tyApp F IterTy A′ · idᵗ · z′)
iter-rel {A = A} {A′} P d vz vz′ pz r w =
  adequate (Iter.run A A′ P (closed d) vz vz′ pz) r w

iter : ∀ {F z : Term 0} {A : Ty 0}
  → ∅⊢ F ⦂ `∀ IterTy → Value z
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F IterTy A · idᵗ · z —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) z
iter {z = z} {A} d vz r w =
  first (iter-rel {A = A} {A′ = A} (First z) d vz vz refl r w)
