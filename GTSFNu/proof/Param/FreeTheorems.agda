{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.FreeTheorems (res : Resizing) where

-- File Charter:
--   * Free theorems of closed terms, read off the fundamental theorem
--     at a chosen relation for the binder's pair
--     (notes/parametricity.md, Section 9).  A type application is the
--     elaborator's binder `tyApp F B A = να:=A. F α ⟨c⟩`.
--   * Most theorems have a relational form (`*-rel`: two runs, at types
--     A and A′, with arguments related by P) and an exact form read
--     off it.  The exact forms hold for every type and every value
--     argument: the binder's seals make the arguments opaque.
--   * `k` (`∀X. ∀Y. X ⇒ Y ⇒ X`) has two binders, one chosen relation
--     for each, and its result is the first argument under reflexive
--     proxies (`IdWrap`): the generated coercions at a type with no
--     occurrence of the variable are such proxies, not `id`.

open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; proj₁; proj₂) renaming (_,_ to _,ₛ_)
open import Data.Vec using ([]; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans; subst; subst₂)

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
open import proof.Param.Mono res using (newPair-⊒; ℰ-cong)
open import proof.Param.Expr res using (ℰ-down; wkᴵ-refl; wkFin-refl)
open import proof.Param.Fundamental res using (closed)
open import proof.Param.FreeKit res
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Frame using (app₁; cast; bodyν)

open Resizing.Resizing res

private
  variable
    m n m′ n′ : ℕ

X : Ty 1
X = ＇ zero

∅⊢_⦂_ : Term 0 → Ty 0 → Set
∅⊢ M ⦂ A = ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A

-- the right program returns W′, and P W W′
Out : PRel → Term m → Term 0 → Prop
Out P W M′ =
  ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
    (∥ M′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥ ∧ P W W′)

First : Term 0 → CRel
First a V V′ = V ≐ a

first : ∀ {a} {W : Term m} {M′} → Out (Lift (First a)) W M′
  → W ≐ wkTm (0≼ m) a
first (_ , (_ , (_ , (_ , (_ , (V , (V′ , (refl , (e , _))))))))) = e

OneOf : Term 0 → Term 0 → CRel
OneOf a b V V′ = V ≐ a ∨ V ≐ b

oneOf : ∀ {a b} {W : Term m} {M′} → Out (Lift (OneOf a b)) W M′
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

  open Chosen A A′ (Hold (Lift P)) (λ _ → Lift-wk) (λ _ l → l)

  c : (B : Ty 0) → sealᵐ ⊢ X ⇒ X ⇝ ⇑ᵗ B ⇒ ⇑ᵗ B
  c B = 〖 zero , ⇑ᵗ B ↑ X ⇒ X 〗♯

  H : Reveal (c A) (c A′) (Plug (app₁ a) (app₁ a′) (Hold (Lift P)))
  H j π π′ at₀ eL eR u u′ hW =
    𝒪-val j (u 《 fun 》) (u′ 《 fun 》)
      (λ p q → applySeal (AtK zero _ _) j at₀ at₀ u u′ hW
        ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ (isA⇑ A π) (isA⇑ A′ π′)
        (wkValue p va) (wkValue q va′) (lift pa p q)
        (unsealAt (λ _ _ l → l) ⦃ md = _ ⦄ ⦃ md′ = _ ⦄
          (isA⇑ A π) (isA⇑ A′ π′)))

  run : ∀ k → 𝒪 k (Hold (Lift P)) (tyApp F (X ⇒ X) A · a)
    (tyApp F (X ⇒ X) A′ · a′)
  run k = 𝒪-frame k (app₁ a) (app₁ a′) (binder𝒪 (c A) (c A′) hF H k)

ident-rel : ∀ {F a a′ : Term 0} {A A′ : Ty 0} (P : CRel)
  → ∅⊢ F ⦂ `∀ (X ⇒ X) → Value a → Value a′ → P a a′
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F (X ⇒ X) A · a —↠[ χs ] W → Value W
  → Out (Lift P) W (tyApp F (X ⇒ X) A′ · a′)
ident-rel {A = A} {A′} P d va va′ pa r w =
  adequate 0 (Ident.run A A′ P (closed d) va va′ pa) r w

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

  open Chosen A A′ (Hold (Lift P)) (λ _ → Lift-wk) (λ _ l → l)

  c : (B : Ty 0) → sealᵐ ⊢ X ⇒ X ⇒ X ⇝ ⇑ᵗ B ⇒ ⇑ᵗ B ⇒ ⇑ᵗ B
  c B = 〖 zero , ⇑ᵗ B ↑ X ⇒ X ⇒ X 〗♯

  Q₁ : Post
  Q₁ = Plug (app₁ b) (app₁ b′) (Hold (Lift P))

  H : Reveal (c A) (c A′) (Plug (app₁ a) (app₁ a′) Q₁)
  H j π π′ at₀ eL eR u u′ hW =
    𝒪-val j (u 《 fun 》) (u′ 《 fun 》)
      (λ p q → applySeal (AtK zero _ _) j at₀ at₀ u u′ hW
        ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ (isA⇑ A π) (isA⇑ A′ π′)
        (wkValue p va) (wkValue q va′) (lift pa p q)
        (sealApp vb vb′ (λ _ → lift pb) ⦃ s = _ ⦄ ⦃ s′ = _ ⦄ ⦃ o = _ ⦄
          ⦃ o′ = _ ⦄ (isA⇑ A π) (isA⇑ A′ π′)))

  run : ∀ k → 𝒪 k (Hold (Lift P)) (tyApp F (X ⇒ X ⇒ X) A · a · b)
    (tyApp F (X ⇒ X ⇒ X) A′ · a′ · b′)
  run k = 𝒪-frame k (app₁ b) (app₁ b′)
    (𝒪-frame k (app₁ a) (app₁ a′) (binder𝒪 (c A) (c A′) hF H k))

choice-rel : ∀ {F a a′ b b′ : Term 0} {A A′ : Ty 0} (P : CRel)
  → ∅⊢ F ⦂ `∀ (X ⇒ X ⇒ X)
  → Value a → Value a′ → Value b → Value b′ → P a a′ → P b b′
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F (X ⇒ X ⇒ X) A · a · b —↠[ χs ] W → Value W
  → Out (Lift P) W (tyApp F (X ⇒ X ⇒ X) A′ · a′ · b′)
choice-rel {A = A} {A′} P d va va′ vb vb′ pa pb r w =
  adequate 0 (Choice.run A A′ P (closed d) va va′ vb vb′ pa pb) r w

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

-- the results are one constant of base type ι
SameConst : Base → Post
SameConst ι j W W′ =
  ∃ₚ[ κ ∈ Const ] (W ≐ $ κ ∧ W′ ≐ $ κ ∧ constTy {0} κ ≐ ‵ ι)

module ConstFn (A A′ : Ty 0) (ι : Base) {F : Term 0}
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ (X ⇒ ‵ ι)) F F)
    {a a′ : Term 0} (va : Value a) (va′ : Value a′) where

  open Chosen A A′ (Hold Any) (λ _ _ _ _ → tt) (λ _ l → l)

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

  H : Reveal (c A) (c A′) (Plug (app₁ a) (app₁ a′) (SameConst ι))
  H j π π′ at₀ eL eR u u′ hW =
    𝒪-val j (u 《 fun 》) (u′ 《 fun 》)
      (λ p q → applySeal (AtK zero _ _) j at₀ at₀ u u′ hW
        ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ (isA⇑ A π) (isA⇑ A′ π′)
        (wkValue p va) (wkValue q va′) tt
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
  adequate 0 (ConstFn.run A A′ ι (closed d) va va′) r w

------------------------------------------------------------------------
-- ∀X. X
------------------------------------------------------------------------

None : CRel
None V V′ = ⊥ₚ

Never : Post
Never j W W′ = ⊥ₚ

module Empty (A : Ty 0) {F : Term 0}
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ X) F F) where

  open Chosen A A (Hold (Lift None)) (λ _ → Lift-wk) (λ _ l → l)

  c : sealᵐ ⊢ X ⇝ ⇑ᵗ A
  c = 〖 zero , ⇑ᵗ A ↑ X 〗♯

  noPayload : ∀ {U : Term m} {U′ : Term n} → Value U → Value U′
    → Lift None U U′ → ⊥ₚ
  noPayload u u′ (V , (V′ , (() , _)))

  H : Reveal c c Never
  H j π π′ at₀ {νL} {νR} eL eR u u′ h =
    unseal𝒪 j at₀ (λ u u′ l → noPayload u u′ l) {νL = νL} {νR = νR}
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
  ⊥ₚ-elim (never (adequate 0 (Empty.run A (closed d)) r w))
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

  open Chosen A A′ (Hold (Lift P)) (λ _ → Lift-wk) (λ _ l → l)

  c : (B : Ty 0) → sealᵐ ⊢ IterTy ⇝ (⇑ᵗ B ⇒ ⇑ᵗ B) ⇒ ⇑ᵗ B ⇒ ⇑ᵗ B
  c B = 〖 zero , ⇑ᵗ B ↑ IterTy 〗♯

  Q₁ : Post
  Q₁ = Plug (app₁ z) (app₁ z′) (Hold (Lift P))

  H : Reveal (c A) (c A′) (Plug (app₁ idᵗ) (app₁ idᵗ) Q₁)
  H j π π′ at₀ eL eR u u′ hW =
    𝒪-val j (u 《 fun 》) (u′ 《 fun 》)
      (λ p q → apply𝒪 (AtK zero _ _) j at₀ u u′ (ƛ _) (ƛ _)
        (appℰ j hW ((ƛ _) 《 fun 》) ((ƛ _) 《 fun 》)
          (idWrap𝒱 j at₀ ⦃ o = _ ⦄ ⦃ s = _ ⦄ ⦃ o′ = _ ⦄ ⦃ s′ = _ ⦄
            (isA⇑ A π) (isA⇑ A′ π′)))
        (sealApp vz vz′ (λ _ → lift pz) ⦃ s = _ ⦄ ⦃ s′ = _ ⦄ ⦃ o = _ ⦄
          ⦃ o′ = _ ⦄ (isA⇑ A π) (isA⇑ A′ π′)))

  run : ∀ k → 𝒪 k (Hold (Lift P)) (tyApp F IterTy A · idᵗ · z)
    (tyApp F IterTy A′ · idᵗ · z′)
  run k = 𝒪-frame k (app₁ z) (app₁ z′)
    (𝒪-frame k (app₁ idᵗ) (app₁ idᵗ) (binder𝒪 (c A) (c A′) hF H k))

iter-rel : ∀ {F z z′ : Term 0} {A A′ : Ty 0} (P : CRel)
  → ∅⊢ F ⦂ `∀ IterTy → Value z → Value z′ → P z z′
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F IterTy A · idᵗ · z —↠[ χs ] W → Value W
  → Out (Lift P) W (tyApp F IterTy A′ · idᵗ · z′)
iter-rel {A = A} {A′} P d vz vz′ pz r w =
  adequate 0 (Iter.run A A′ P (closed d) vz vz′ pz) r w

iter : ∀ {F z : Term 0} {A : Ty 0}
  → ∅⊢ F ⦂ `∀ IterTy → Value z
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp F IterTy A · idᵗ · z —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) z
iter {z = z} {A} d vz r w =
  first (iter-rel {A = A} {A′ = A} (First z) d vz vz refl r w)

------------------------------------------------------------------------
-- ∀X. ∀Y. X ⇒ Y ⇒ X
------------------------------------------------------------------------

KBody : Ty 2
KBody = ＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero

-- the body at X := A, under the binder of Y
KInst : Ty 0 → Ty 1
KInst A = ⇑ᵗ A ⇒ ＇ zero ⇒ ⇑ᵗ A

-- U, U′ are a, a′ under reflexive proxies at A, A′
Wrap : Ty 0 → Ty 0 → Term 0 → Term 0 → PRel
Wrap A A′ a a′ {m} {n} U U′ =
  ∥ IdWrap (wkTy (0≼ m) A) (wkTm (0≼ m) a) U ∥
  ∧ ∥ IdWrap (wkTy (0≼ n) A′) (wkTm (0≼ n) a′) U′ ∥

wrapAt : ∀ {T : Ty m} {a : Term 0} (p q : 0 ≼ m) {U : Term m}
  → IdWrap T (wkTm p a) U → IdWrap T (wkTm q a) U
wrapAt {a = a} p q iw = subst (λ t → IdWrap _ t _) (wkTm-≡ p q a) iw

wrap-wk : ∀ {A : Ty 0} {a : Term 0} (p : m ≼ m′) {U : Term m}
  → IdWrap (wkTy (0≼ m) A) (wkTm (0≼ m) a) U
  → IdWrap (wkTy (0≼ m′) A) (wkTm (0≼ m′) a) (wkTm p U)
wrap-wk {A = A} {a} p iw =
  subst₂ (λ t u → IdWrap t u _) (wk0 p A) (wk0ᵗᵐ p a) (IdWrap-ren (emb p) iw)

Wrap-wk : ∀ {A A′ : Ty 0} {a a′ : Term 0} (p : m ≼ m′) (q : n ≼ n′)
  {U : Term m} {U′ : Term n}
  → Wrap A A′ a a′ U U′ → Wrap A A′ a a′ (wkTm p U) (wkTm q U′)
Wrap-wk p q (∣ iw ∣ , ∣ iw′ ∣) = ∣ wrap-wk p iw ∣ , ∣ wrap-wk q iw′ ∣

wrapL : ∀ {A A′ : Ty 0} {a a′ : Term 0} {W : Term m} {M′}
  → Out (Wrap A A′ a a′) W M′
  → ∥ IdWrap (wkTy (0≼ m) A) (wkTm (0≼ m) a) W ∥
wrapL (_ , (_ , (_ , (_ , (_ , (iw , _)))))) = iw

module Kfun (A A′ B B′ : Ty 0) {F : Term 0}
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ (`∀ KBody)) F F)
    {a a′ b b′ : Term 0} (va : Value a) (va′ : Value a′)
    (vb : Value b) (vb′ : Value b′) where

  module CX = Chosen A A′ (Hold (Wrap A A′ a a′)) (λ _ → Wrap-wk)
    (λ _ l → l)
  module CY = Chosen B B′ (Hold Any) (λ _ _ _ _ → tt) (λ _ l → l)

  cX : (T : Ty 0) → sealᵐ ⊢ `∀ KBody ⇝ replaceTy zero (⇑ᵗ T) (`∀ KBody)
  cX T = 〖 zero , ⇑ᵗ T ↑ `∀ KBody 〗♯

  cY : (T S : Ty 0) → sealᵐ ⊢ KInst T ⇝ replaceTy zero (⇑ᵗ S) (KInst T)
  cY T S = 〖 zero , ⇑ᵗ S ↑ KInst T 〗♯

  Q₀ : Post
  Q₀ = Hold (Wrap A A′ a a′)

  Qb : Post
  Qb = Plug (app₁ b) (app₁ b′) Q₀

  Qa : Post
  Qa = Plug (app₁ a) (app₁ a′) Qb

  Qν : Post
  Qν = Plug (bodyν B (cY A B)) (bodyν B′ (cY A′ B′)) Qa

  -- the second application, `U ⟨id γ ↦ α♭⟩ ⟨β♯ ↦ q⁺⟩ · b`: the
  -- argument sealed at Y, the result unsealed at X
  kSecond : ∀ j {m n} {w : World j m n} {ρ : Interp 2 m n} {αL αR βL βR}
    → CX.At (suc zero) αL αR j w ρ → CY.At zero βL βR j w ρ
    → ∀ {U U′} → Value U → Value U′ → 𝒱 j w ρ (＇ zero ⇒ ＇ suc zero) U U′
    → ∀ {νL νR ν′L ν′R γL γR RL RR SL SR TL TL′ TR TR′}
      {oL : νL ‼ αL ≡ X♯} {oR : νR ‼ αR ≡ X♯}
      {tL : flipᵐ ν′L ‼ βL ≡ X♯} {tR : flipᵐ ν′R ‼ βR ≡ X♯}
      {q⁺ : ν′L ⊢ TL ⇝ TL′} {q⁺′ : ν′R ⊢ TR ⇝ TR′}
    → Refl⇝ q⁺ → IsA A TL → IsA A TL′
    → Refl⇝ q⁺′ → IsA A′ TR → IsA A′ TR′
    → IsA A RL → IsA A′ RR → IsA B SL → IsA B′ SR
    → (p : 0 ≼ m) (q : 0 ≼ n)
    → 𝒪 j Q₀
        ((U ⟨ id {μ = flipᵐ νL} (＇ γL) ↦ _♭_ {μ = νL} αL RL ⦃ oL ⦄ ⟩
            ⟨ _♯_ {μ = flipᵐ ν′L} βL SL ⦃ tL ⦄ ↦ q⁺ ⟩) · wkTm p b)
        ((U′ ⟨ id {μ = flipᵐ νR} (＇ γR) ↦ _♭_ {μ = νR} αR RR ⦃ oR ⦄ ⟩
            ⟨ _♯_ {μ = flipᵐ ν′R} βR SR ⦃ tR ⦄ ↦ q⁺′ ⟩) · wkTm q b′)
  kSecond zero aX aY u u′ h rq iT iT′ rq′ jT jT′ iRL iRR iSL iSR p q = tt
  kSecond (suc j) aX aY u u′ h {q⁺ = q⁺} {q⁺′ = q⁺′} rq iT iT′ rq′ jT jT′
      iRL iRR iSL iSR p q =
    β⇒𝒪 j (u 《 fun 》) (u′ 《 fun 》) (wkValue p vb) (wkValue q vb′)
      (𝒪-frame j (cast _) (cast _)
        (apply𝒪 (CX.AtK (suc zero) _ _) j (CX.At-down aX) u u′ vs vs′
          (idArgℰ j u u′ (fst h) vs vs′
            (CY.seal𝒱 j (CY.At-down aY) ⦃ md = _ ⦄ ⦃ md′ = _ ⦄
              (isA-at iSL) (isA-at iSR) tt))
          (CX.unsealAt fin ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ iRL iRR)))
    where
    vs = wkValue p vb 《 seal ⦃ _ ⦄ 》
    vs′ = wkValue q vb′ 《 seal ⦃ _ ⦄ 》

    fin : ∀ {j₀ m n} {U : Term m} {U′ : Term n} → Value U → Value U′
      → Wrap A A′ a a′ U U′ → Plug (cast q⁺) (cast q⁺′) Q₀ j₀ U U′
    fin {j₀} u u′ (∣ iw ∣ , ∣ iw′ ∣) p₁ q₁ =
      refl𝒪 j₀ (λ _ l → l) {C = λ x → x} {C′ = λ x → x} pure-step
        pure-step u u′ iw iw′
        (Refl-ren _ _ rq) (iT _) (iT′ _) (Refl-ren _ _ rq′) (jT _) (jT′ _)
        (λ v v′ iw₁ iw₁′ → 𝒪-val j₀ v v′ (∣ iw₁ ∣ , ∣ iw₁′ ∣))

  -- the first application, `U ⟨α♯ ↦ id γ ↦ α♭⟩ ⟨q⁻ ↦ β♯ ↦ q⁺⟩ · a`:
  -- the argument under q⁻, then sealed at X
  kApp : ∀ j {m n} {w : World j m n} {ρ : Interp 2 m n} {αL αR βL βR}
    → CX.At (suc zero) αL αR j w ρ → CY.At zero βL βR j w ρ
    → ∀ {U U′} → Value U → Value U′ → 𝒱 j w ρ KBody U U′
    → ∀ {νL νR ν′L ν′R γL γR RL RR SL SR}
      {TL₁ TL₂ TL₃ TL₄ TR₁ TR₂ TR₃ TR₄}
      {sL : flipᵐ νL ‼ αL ≡ X♯} {sR : flipᵐ νR ‼ αR ≡ X♯}
      {oL : νL ‼ αL ≡ X♯} {oR : νR ‼ αR ≡ X♯}
      {tL : flipᵐ ν′L ‼ βL ≡ X♯} {tR : flipᵐ ν′R ‼ βR ≡ X♯}
      {q⁻ : flipᵐ ν′L ⊢ TL₁ ⇝ TL₂} {q⁺ : ν′L ⊢ TL₃ ⇝ TL₄}
      {q⁻′ : flipᵐ ν′R ⊢ TR₁ ⇝ TR₂} {q⁺′ : ν′R ⊢ TR₃ ⇝ TR₄}
    → Refl⇝ q⁻ → IsA A TL₁ → IsA A TL₂
    → Refl⇝ q⁻′ → IsA A′ TR₁ → IsA A′ TR₂
    → Refl⇝ q⁺ → IsA A TL₃ → IsA A TL₄
    → Refl⇝ q⁺′ → IsA A′ TR₃ → IsA A′ TR₄
    → IsA A RL → IsA A′ RR → IsA B SL → IsA B′ SR
    → (p : 0 ≼ m) (q : 0 ≼ n)
    → 𝒪 j Qb
        ((U ⟨ _♯_ {μ = flipᵐ νL} αL RL ⦃ sL ⦄
              ↦ (id {μ = flipᵐ νL} (＇ γL) ↦ _♭_ {μ = νL} αL RL ⦃ oL ⦄) ⟩
            ⟨ q⁻ ↦ (_♯_ {μ = flipᵐ ν′L} βL SL ⦃ tL ⦄ ↦ q⁺) ⟩)
          · wkTm p a)
        ((U′ ⟨ _♯_ {μ = flipᵐ νR} αR RR ⦃ sR ⦄
              ↦ (id {μ = flipᵐ νR} (＇ γR) ↦ _♭_ {μ = νR} αR RR ⦃ oR ⦄) ⟩
            ⟨ q⁻′ ↦ (_♯_ {μ = flipᵐ ν′R} βR SR ⦃ tR ⦄ ↦ q⁺′) ⟩)
          · wkTm q a′)
  kApp zero aX aY u u′ h rm im im′ rm′ jm jm′ rp ip ip′ rp′ jp jp′
    iRL iRR iSL iSR p q = tt
  kApp (suc j) aX aY u u′ h rm im im′ rm′ jm jm′ rp ip ip′ rp′ jp jp′
      iRL iRR iSL iSR p q =
    β⇒𝒪 j (u 《 fun 》) (u′ 《 fun 》) (wkValue p va) (wkValue q va′)
      (refl𝒪 j (Plug-down {K = app₁ b} {K′ = app₁ b′} (λ _ l → l))
        {C = λ x → (_ · x) ⟨ _ ⟩} {C′ = λ x → (_ · x) ⟨ _ ⟩}
        (λ s → ξ-⟨⟩ (ξ-·₂ (u 《 fun 》) (pure-step s) refl) refl)
        (λ s → ξ-⟨⟩ (ξ-·₂ (u′ 《 fun 》) (pure-step s) refl) refl)
        (wkValue p va) (wkValue q va′) unwrapped unwrapped
        rm (isA-at im) (isA-at im′) rm′ (isA-at jm) (isA-at jm′)
        (λ va₁ va₁′ iw iw′ → 𝒪-frame j (cast _) (cast _)
            (CX.applySeal (CX.AtK (suc zero) _ _ ⊗ CY.AtK zero _ _) j
              (CX.At-down aX ,ₛ CY.At-down aY) (CX.At-down aX) u u′ (fst h)
              ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ iRL iRR va₁ va₁′
              (∣ wrapAt p (0≼ _) iw ∣ , ∣ wrapAt q (0≼ _) iw′ ∣)
              (λ j₆ i₆ u₂ u₂′ h₂ p₆ q₆ →
                𝒪-val j₆ (u₂ 《 fun 》) (u₂′ 《 fun 》) (λ p₇ q₇ →
                  𝒪-val j₆ (u₂ 《 fun 》 《 fun 》) (u₂′ 《 fun 》 《 fun 》)
                    (λ p₈ q₈ →
                      kSecond j₆
                        (CX.rebase (proj₁ i₆) p₆ q₆ ≼-refl ≼-refl)
                        (CY.rebase (proj₂ i₆) p₇ q₇ ≼-refl ≼-refl)
                        u₂ u₂′ h₂
                        (Refl-ren _ _ rp) (IsA-ren ip _) (IsA-ren ip′ _)
                        (Refl-ren _ _ rp′) (IsA-ren jp _) (IsA-ren jp′ _)
                        (IsA-ren iRL _) (IsA-ren iRR _)
                        (IsA-ren iSL _) (IsA-ren iSR _) p₈ q₈))))))

  -- the representation types are A and B, renamed
  isA₁ : (T : Ty 0) → IsA T (⇑ᵗ T)
  isA₁ T = IsA-ren (closedTy T) suc

  isA₂ : (T : Ty 0) → IsA T (⇑ᵗ (⇑ᵗ T))
  isA₂ T = IsA-ren (isA₁ T) suc

  ren₂ : ∀ {T : Ty 0} {m₁ m₂ m₃} {R : Ty m₁} {f : m₁ ⇒ʳ m₂}
    {g : m₂ ⇒ʳ m₃} → IsA T R → IsA T (renameᵗ g (renameᵗ f R))
  ren₂ {f = f} {g} iR = IsA-ren (IsA-ren iR f) g

  -- the inner binder's reveal: the outer binder, then the applications
  H : CX.Reveal (cX A) (cX A′) Qν
  H zero π π′ a₀ eL eR v v′ h = tt
  H (suc zero) π π′ a₀ eL eR v v′ h =
    𝒪-val 1 {Q = Qν} (v 《 all 》) (v′ 《 all 》)
      (λ p q → 𝒪-antiL {Q = Qa} (ν-step (v 《 all 》)) tt)
  H (suc (suc j)) {w = w} {ρ} π π′ a₀ eL eR {V} {V′} v v′ (h₀ , hf) =
    𝒪-val (suc (suc j)) {Q = Qν} (v 《 all 》) (v′ 《 all 》)
      (λ p q →
        𝒪-antiL {Q = Qa} (ν-step (v 《 all 》))
          (𝒪-antiL {Q = Qa} (ξ-⟨⟩ (pure-step (β-∀• v)) refl)
            (𝒪-antiR j (↠-step (ν-step (v′ 《 all 》))
                (↠-step (ξ-⟨⟩ (pure-step (β-∀• v′)) refl) ↠-refl))
              (𝒪-frame j (cast _) (cast _)
                (𝒪-frame j (cast _) (cast _)
                  (ℰ-𝒪 (CX.AtK (suc zero) (suc (π zero)) (suc (π′ zero))
                          ⊗ CY.AtK zero zero zero)
                    (λ j₃ i u u′ hU p₃ q₃ →
                      𝒪-val j₃ (u 《 fun 》) (u′ 《 fun 》) (λ p₄ q₄ →
                        𝒪-val j₃ (u 《 fun 》 《 fun 》) (u′ 《 fun 》 《 fun 》)
                          (λ p₅ q₅ →
                            kApp j₃
                              (CX.rebase (proj₁ i) p₃ q₃ ≼-refl ≼-refl)
                              (CY.rebase (proj₂ i) p₄ q₄ ≼-refl ≼-refl)
                              u u′ hU
                              (Refl-ren _ _ (Refl-ren _ _
                                (refl-con zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))
                              (ren₂ (isA-fresh A (⇑ᵗ B))) (ren₂ (isA₁ A))
                              (Refl-ren _ _ (Refl-ren _ _
                                (refl-con zero (⇑ᵗ B′) suc A′ ⦃ _ ⦄ (λ Y ()))))
                              (ren₂ (isA-fresh A′ (⇑ᵗ B′))) (ren₂ (isA₁ A′))
                              (Refl-ren _ _ (Refl-ren _ _
                                (refl-gen zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))
                              (ren₂ (isA₁ A)) (ren₂ (isA-fresh A (⇑ᵗ B)))
                              (Refl-ren _ _ (Refl-ren _ _
                                (refl-gen zero (⇑ᵗ B′) suc A′ ⦃ _ ⦄ (λ Y ()))))
                              (ren₂ (isA₁ A′)) (ren₂ (isA-fresh A′ (⇑ᵗ B′)))
                              (IsA-ren (IsA-ren (isA₂ A) _) _)
                              (IsA-ren (IsA-ren (isA₂ A′) _) _)
                              (IsA-ren (isA⇑ B _) _)
                              (IsA-ren (isA⇑ B′ _) _) p₅ q₅)))
                    j (xAt ,ₛ CY.at ≼-refl ≼-refl (sym (wkFin-refl zero))
                         (sym (wkFin-refl zero)) here)
                    body))))))
    where
    r = CY.rS j

    body : ℰ j (newPair ⌊ ⌊ w ⌋ ⌋ r) (extᴵ ρ) KBody (V •) (V′ •)
    body = ℰ-cong (cong extᴵ (wkᴵ-refl ρ))
      (cong _• (renameᵗᵐ-id V)) (cong _• (renameᵗᵐ-id V′))
      (ℰ-down j (ℰ-down (suc j) (down hf w ⊒-refl (CY.rS (suc (suc j))))))

    x : CX.At (suc zero) (π zero) (π′ zero) j (newPair ⌊ ⌊ w ⌋ ⌋ r)
      (extᴵ ρ)
    x = CX.At-suc (CX.At-ext (newPair-⊒ ⊒-refl r)
      (CX.At-down (CX.At-down a₀)))

    xAt : CX.At (suc zero) (suc (π zero)) (suc (π′ zero)) j
      (newPair ⌊ ⌊ w ⌋ ⌋ r) (extᴵ ρ)
    xAt = CX.at ≼-refl ≼-refl (CX.atL x (≼-step ≼-refl))
      (CX.atR x (≼-step ≼-refl)) (CX.At.pin x)

  run : ∀ k → 𝒪 k Q₀
    (tyApp (tyApp F (`∀ KBody) A) (KInst A) B · a · b)
    (tyApp (tyApp F (`∀ KBody) A′) (KInst A′) B′ · a′ · b′)
  run k = 𝒪-frame k (app₁ b) (app₁ b′)
    (𝒪-frame k (app₁ a) (app₁ a′)
      (𝒪-frame k (bodyν B (cY A B)) (bodyν B′ (cY A′ B′))
        (CX.binder𝒪 (cX A) (cX A′) hF H k)))

-- the result is a under reflexive proxies
k : ∀ {F a b : Term 0} {A B : Ty 0}
  → ∅⊢ F ⦂ `∀ (`∀ KBody) → Value a → Value b
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp (tyApp F (`∀ KBody) A) (KInst A) B · a · b —↠[ χs ] W
  → Value W
  → ∥ IdWrap (wkTy (0≼ m) A) (wkTm (0≼ m) a) W ∥
k {A = A} {B} d va vb r w =
  wrapL (adequate 0 (Kfun.run A A B B (closed d) va va vb vb) r w)
