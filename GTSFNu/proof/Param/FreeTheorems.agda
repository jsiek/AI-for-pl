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
--   * `comp` (`∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`): if the type application to f
--     and a returns W, then `f · a` returns some W′, related to W at B
--     at every stage.  X's chosen relation is "a under reflexive
--     proxies", as for `k`; Y's is "related at B to the result of
--     `f · a`", at each stage.  The function F receives is f wrapped to
--     unseal at X, apply f to a under proxies, and seal at Y; it is
--     related at X ⇒ Y by the lemma on reflexive proxies
--     (`proof.Param.ReflProxy`) and a bind that follows the left
--     program against `f · a` (`ℰ-bindG`).

open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; proj₁; proj₂)
  renaming (_,_ to _,ₛ_)
open import Data.Vec using ([]; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)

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
open import proof.Param.Mono res
  using (newPair-⊒; ℰ-cong; 𝒱-cong; 𝒱-down; mono𝒱)
open import proof.Param.Expr res
  using (ℰ-down; ℰ-val; ℰ-antiR; wkᴵ-refl; wkFin-refl)
open import proof.Param.Fundamental res using (closed)
open import proof.ReflexiveProxy
open import proof.Param.FreeKit res
open import proof.Param.Bind res using (Cont; ℰ-bind)
open import proof.Param.BindSide res using (ContG; Reach; ℰ-bindG)
open import proof.Param.ReflProxy res
  using (ℰ-stepR; reflℰ; idWrapL𝒱; idWrapR𝒱)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Frame using (app₁; cast; bodyν)
open import Determinism using (det-↠-value)
open import proof.Param.CastLemma res using (sealUnseal)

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

-- the representation types are A and B, renamed
isA₁ : (T : Ty 0) → IsA T (⇑ᵗ T)
isA₁ T = IsA-ren (closedTy T) suc

isA₂ : (T : Ty 0) → IsA T (⇑ᵗ (⇑ᵗ T))
isA₂ T = IsA-ren (isA₁ T) suc

ren₂ : ∀ {T : Ty 0} {m₁ m₂ m₃} {R : Ty m₁} {f : m₁ ⇒ʳ m₂}
  {g : m₂ ⇒ʳ m₃} → IsA T R → IsA T (renameᵗ g (renameᵗ f R))
ren₂ {f = f} {g} iR = IsA-ren (IsA-ren iR f) g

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

------------------------------------------------------------------------
-- ∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y
------------------------------------------------------------------------

CBody : Ty 2
CBody = (＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero

-- the body at X := A, under the binder of Y
CInst : Ty 0 → Ty 1
CInst A = (⇑ᵗ A ⇒ ＇ zero) ⇒ ⇑ᵗ A ⇒ ＇ zero

-- U is related at B, at stage j, to W
AtB : Ty 0 → Post
AtB B j {m} {n} U W = resize (∃ₚ[ w ∈ World j m n ] 𝒱 j w ∅ᴵ B U W)

lowerB : ∀ B j {U : Term m} {W : Term n}
  → ∃ₚ[ w ∈ World (suc j) m n ] 𝒱 (suc j) w ∅ᴵ B U W
  → ∃ₚ[ w ∈ World j m n ] 𝒱 j w ∅ᴵ B U W
lowerB B j (w , h) = ⌊ w ⌋ , 𝒱-down B h

wkB : ∀ B j (p : m ≼ m′) {U : Term m} {W : Term n}
  → ∃ₚ[ w ∈ World j m n ] 𝒱 j w ∅ᴵ B U W
  → ∃ₚ[ w ∈ World j m′ n ] 𝒱 j w ∅ᴵ B (wkTm p U) W
wkB B j p {W = W} (w , h) =
  allocsL p w
  , 𝒱-cong refl refl (renameᵗᵐ-id W) (mono𝒱 j (allocsL⊒ p w) ∅ᴵ B h)

wkwk : (p : 0 ≼ m) (q : m ≼ m′) (V : Term 0)
  → wkTm q (wkTm p V) ≡ wkTm (0≼ m′) V
wkwk {m = m} p q V = trans (cong (wkTm q) (wkTm-≡ p (0≼ m) V)) (wk0ᵗᵐ q V)

module Comp (A B : Ty 0) {F f a : Term 0}
    (hF : ∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ (`∀ CBody)) F F)
    (hf : ∀ k → ℰ k ∅ʷ ∅ᴵ (A ⇒ B) f f) (ha : ∀ k → ℰ k ∅ʷ ∅ᴵ A a a)
    (vf : Value f) (va : Value a) where

  -- Y's chosen relation: the left payload is related at B to the
  -- result of f · a
  PY : Post
  PY j U U′ = Out (AtB B j) U (f · a)

  PY-down : Down PY
  PY-down j {W = U} o =
    reachMap {P₁ = λ W → AtB B (suc j) U W} {P₂ = λ W → AtB B j U W}
      (λ h → up (lowerB B j (down h))) o

  PY-wk : ∀ j {m n m′ n′} (p : m ≼ m′) (q : n ≼ n′) {U : Term m}
    {U′ : Term n} → PY j U U′ → PY j (wkTm p U) (wkTm q U′)
  PY-wk j p q {U} o =
    reachMap {P₁ = λ W → AtB B j U W} {P₂ = λ W → AtB B j (wkTm p U) W}
      (λ h → up (wkB B j p (down h))) o

  module CX = Chosen A A (Hold (Wrap A A a a)) (λ _ → Wrap-wk)
    (λ _ l → l)
  module CY = Chosen B B PY PY-wk PY-down

  cX : (T : Ty 0) → sealᵐ ⊢ `∀ CBody ⇝ replaceTy zero (⇑ᵗ T) (`∀ CBody)
  cX T = 〖 zero , ⇑ᵗ T ↑ `∀ CBody 〗♯

  cY : (T S : Ty 0) → sealᵐ ⊢ CInst T ⇝ replaceTy zero (⇑ᵗ S) (CInst T)
  cY T S = 〖 zero , ⇑ᵗ S ↑ CInst T 〗♯

  Qa : Post
  Qa = Plug (app₁ a) (app₁ a) PY

  Qf : Post
  Qf = Plug (app₁ f) (app₁ f) Qa

  Qν : Post
  Qν = Plug (bodyν B (cY A B)) (bodyν B (cY A B)) Qf

  -- PY, at every stage, of every value the left program reaches
  Gfa : ∀ {ℓ} → Term ℓ → Prop
  Gfa U = ∀ j → PY j U U

  -- f applied to a under proxies, against f · a
  fArg : ∀ {m₂} {a₂ : Term m₂} → Value a₂
    → IdWrap (wkTy (0≼ m₂) A) (wkTm (0≼ m₂) a) a₂
    → Reach Gfa (wkTm (0≼ m₂) f · a₂)
  fArg {m₂} {a₂} v₂ iw {U = U} r u j =
    reachMap {P₁ = λ W → AtB B (suc j) U W} {P₂ = λ W → AtB B j U W}
      (λ h → up (lowerB B j (down h))) (adequate j run r u)
    where
    hyp : Hyp ⊤K B (AtB B)
    hyp j₁ {w = w₁} {ρ = []} _ _ _ h = up (w₁ , h)

    run : ∀ k → 𝒪 k (AtB B) (wkTm (0≼ m₂) f · a₂) (f · a)
    run k =
      𝒪-cong refl (cong₂ _·_ (renameᵗᵐ-id f) (renameᵗᵐ-id a))
        (ℰ-𝒪 ⊤K hyp k tt₁
          (appℰ k (closed𝒱 hf vf k w₀) v₂ (wkValue (0≼ 0) va)
            (idWrapL𝒱 k A iw (sym (closedTy A _)) v₂ (wkValue (0≼ 0) va)
              (closed𝒱 ha va k w₀))))
      where
      w₀ : World k m₂ 0
      w₀ = allocsL (0≼ m₂) ∅ʷ

  -- the frame of Y's seal, at related values
  contSeal : ∀ j {m n} {w : World j m n} {ρ : Interp 2 m n} {βL βR}
    → CY.At zero βL βR j w ρ
    → ∀ {νL νR SL SR} {tL : νL ‼ βL ≡ X♯} {tR : νR ‼ βR ≡ X♯}
    → IsA B SL → IsA B SR
    → ContG j w ρ (＇ zero) Gfa (cast (_♯_ {μ = νL} βL SL ⦃ tL ⦄))
        (cast (_♯_ {μ = νR} βR SR ⦃ tR ⦄))
  contSeal zero aY iS iS′ = tt
  contSeal (suc j) aY {tL = tL} {tR} iS iS′ =
    up (λ {_} {_} w₁ e V V′ v v′ g →
         ℰ-val (suc j) (v 《 seal ⦃ _ ⦄ 》) (v′ 《 seal ⦃ _ ⦄ 》)
           (CY.seal𝒱 (suc j)
             (CY.rebase (CY.At-ext e aY) (leL e) (leR e) ≼-refl ≼-refl)
             ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ (isA-at (IsA-ren iS _))
             (isA-at (IsA-ren iS′ _)) (g (suc j))))
    , contSeal j (CY.At-down aY) {tL = tL} {tR} iS iS′

  -- the frame `□ ⟨id γ⟩`, which steps away
  contId : ∀ j {m n} {w : World j m n} {ρ : Interp 2 m n} {T}
    {μ : Env∼ m} {μ′ : Env∼ n} {γ γ′}
    → Cont j w ρ T T (cast (id {μ = μ} (＇ γ))) (cast (id {μ = μ′} (＇ γ′)))
  contId zero = tt
  contId (suc j) =
    up (λ {_} {_} w₁ e V V′ v v′ h →
         ℰ-stepL (suc j) (pure-step (β-id v))
           (ℰ-stepR (suc j) (pure-step (β-id v′)) (ℰ-val (suc j) v v′ h)))
    , contId j

  -- f applied to a under proxies, sealed at Y
  sealedApp : ∀ j {m n} {w : World j m n} {ρ : Interp 2 m n} {βL βR}
    → CY.At zero βL βR j w ρ
    → ∀ {νL νR SL SR μ μ′ γ γ′} {tL : νL ‼ βL ≡ X♯} {tR : νR ‼ βR ≡ X♯}
    → IsA B SL → IsA B SR
    → ∀ {a₂ a₂′} → Value a₂ → Value a₂′
    → IdWrap (wkTy (0≼ m) A) (wkTm (0≼ m) a) a₂
    → IdWrap (wkTy (0≼ n) A) (wkTm (0≼ n) a) a₂′
    → ℰ j w ρ (＇ zero)
        (((wkTm (0≼ m) f · a₂) ⟨ _♯_ {μ = νL} βL SL ⦃ tL ⦄ ⟩)
          ⟨ id {μ = μ} (＇ γ) ⟩)
        (((wkTm (0≼ n) f · a₂′) ⟨ _♯_ {μ = νR} βR SR ⦃ tR ⦄ ⟩)
          ⟨ id {μ = μ′} (＇ γ′) ⟩)
  sealedApp j {m} {n} {w} aY {tL = tL} {tR} iS iS′ v₂ v₂′ iw iw′ =
    ℰ-bind j (cast _) (cast _)
      (ℰ-bindG j Gfa (cast _) (cast _)
        (appℰ j (closed𝒱 hf vf j w) v₂ v₂′
          (idWrapR𝒱 j A iw′ (sym (closedTy A _)) v₂ v₂′
            (idWrapL𝒱 j A iw (sym (closedTy A _)) v₂ (wkValue (0≼ n) va)
              (closed𝒱 ha va j w))))
        (fArg v₂ iw) (contSeal j aY {tL = tL} {tR} iS iS′))
      (contId j)

  -- f, wrapped to unseal at X and seal at Y, applied to a value at X
  sfunℰ : ∀ j {m n} {w : World (suc j) m n} {ρ : Interp 2 m n}
    {αL αR βL βR}
    → CX.At (suc zero) αL αR (suc j) w ρ → CY.At zero βL βR (suc j) w ρ
    → ∀ {νL νR ν′L ν′R γL γR RL RR SL SR GL GL′ GR GR′}
      {oL : flipᵐ νL ‼ αL ≡ X♯} {oR : flipᵐ νR ‼ αR ≡ X♯}
      {tL : ν′L ‼ βL ≡ X♯} {tR : ν′R ‼ βR ≡ X♯}
      {gL : flipᵐ ν′L ⊢ GL ⇝ GL′}
      {gR : flipᵐ ν′R ⊢ GR ⇝ GR′}
    → Refl⇝ gL → IsA A GL → IsA A GL′ → Refl⇝ gR → IsA A GR → IsA A GR′
    → IsA A RL → IsA A RR → IsA B SL → IsA B SR
    → ∀ {W W′} → Value W → Value W′ → 𝒱 (suc j) w ρ (＇ suc zero) W W′
    → ℰ (suc j) w ρ (＇ zero)
        ((wkTm (0≼ m) f ⟨ gL ↦ _♯_ {μ = ν′L} βL SL ⦃ tL ⦄ ⟩
            ⟨ _♭_ {μ = flipᵐ νL} αL RL ⦃ oL ⦄
              ↦ id {μ = νL} (＇ γL) ⟩) · W)
        ((wkTm (0≼ n) f ⟨ gR ↦ _♯_ {μ = ν′R} βR SR ⦃ tR ⦄ ⟩
            ⟨ _♭_ {μ = flipᵐ νR} αR RR ⦃ oR ⦄
              ↦ id {μ = νR} (＇ γR) ⟩) · W′)
  sfunℰ j {m} {n} {w} {ρ} {αL} {αR} aX aY {oL = oL} {oR} {tL} {tR}
      rg ig ig′ rg′ jg jg′ iRL iRR iSL iSR vW vW′ hW =
    CX.sealView j aX vW vW′ hW
      (λ x y → ℰ (suc j) w ρ (＇ zero) (_ · x) (_ · y))
      (λ v₀ v₀′ l → body v₀ v₀′ l)
    where
    fv = wkValue (0≼ m) vf
    fv′ = wkValue (0≼ n) vf
    body : ∀ {μ μ′} {md : μ ‼ αL ≡ X♯} {md′ : μ′ ‼ αR ≡ X♯} {U U′}
      → Value U → Value U′ → Wrap A A a a U U′
      → ℰ (suc j) w ρ (＇ zero)
          (_ · (U ⟨ _♯_ {μ = μ} αL (wkTy (0≼ m) A) ⦃ md ⦄ ⟩))
          (_ · (U′ ⟨ _♯_ {μ = μ′} αR (wkTy (0≼ n) A) ⦃ md′ ⦄ ⟩))
    body {md = md} {md′} v₀ v₀′ (∣ iw ∣ , ∣ iw′ ∣) =
      ℰ-antiR (suc j) (⊒-refl {w = w})
        (↠-step (pure-step (β-⇒ (fv′ 《 fun 》) (v₀′ 《 seal ⦃ md′ ⦄ 》)))
          (↠-step (ξ-⟨⟩ (ξ-·₂ (fv′ 《 fun 》) (pure-step (sealUnseal
              ⦃ md = md′ ⦄ ⦃ md′ = oR ⦄ v₀′ (sym (isA-at iRR)))) refl) refl)
            (↠-step (ξ-⟨⟩ (pure-step (β-⇒ fv′ v₀′)) refl) ↠-refl)))
        (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl
          (ℰ-stepL (suc j) (pure-step (β-⇒ (fv 《 fun 》) (v₀ 《 seal ⦃ md ⦄ 》)))
            (ℰ-stepL (suc j) (ξ-⟨⟩ (ξ-·₂ (fv 《 fun 》) (pure-step
                (sealUnseal ⦃ md = md ⦄ ⦃ md′ = oL ⦄ v₀ (sym (isA-at iRL))))
                refl) refl)
              (ℰ-stepL (suc j) (ξ-⟨⟩ (pure-step (β-⇒ fv v₀)) refl)
                (reflℰ (suc j)
                  (λ s → ξ-⟨⟩ (ξ-⟨⟩ (ξ-·₂ fv (pure-step s) refl) refl) refl)
                  (λ s → ξ-⟨⟩ (ξ-⟨⟩ (ξ-·₂ fv′ (pure-step s) refl) refl) refl)
                  v₀ v₀′ iw iw′ rg (isA-at ig) (isA-at ig′)
                  rg′ (isA-at jg) (isA-at jg′)
                  (λ v₂ v₂′ iw₂ iw₂′ →
                    sealedApp (suc j) aY {tL = tL} {tR} iSL iSR v₂ v₂′
                      iw₂ iw₂′))))))

  -- ... and so it is related at X ⇒ Y
  sfun𝒱 : ∀ j {m n} {w : World j m n} {ρ : Interp 2 m n} {αL αR βL βR}
    → CX.At (suc zero) αL αR j w ρ → CY.At zero βL βR j w ρ
    → ∀ {νL νR ν′L ν′R γL γR RL RR SL SR GL GL′ GR GR′}
      {oL : flipᵐ νL ‼ αL ≡ X♯} {oR : flipᵐ νR ‼ αR ≡ X♯}
      {tL : ν′L ‼ βL ≡ X♯} {tR : ν′R ‼ βR ≡ X♯}
      {gL : flipᵐ ν′L ⊢ GL ⇝ GL′}
      {gR : flipᵐ ν′R ⊢ GR ⇝ GR′}
    → Refl⇝ gL → IsA A GL → IsA A GL′ → Refl⇝ gR → IsA A GR → IsA A GR′
    → IsA A RL → IsA A RR → IsA B SL → IsA B SR
    → (p : 0 ≼ m) (q : 0 ≼ n)
    → 𝒱 j w ρ (＇ suc zero ⇒ ＇ zero)
        (wkTm p f ⟨ gL ↦ _♯_ {μ = ν′L} βL SL ⦃ tL ⦄ ⟩
          ⟨ _♭_ {μ = flipᵐ νL} αL RL ⦃ oL ⦄
            ↦ id {μ = νL} (＇ γL) ⟩)
        (wkTm q f ⟨ gR ↦ _♯_ {μ = ν′R} βR SR ⦃ tR ⦄ ⟩
          ⟨ _♭_ {μ = flipᵐ νR} αR RR ⦃ oR ⦄
            ↦ id {μ = νR} (＇ γR) ⟩)
  sfun𝒱 zero aX aY rg ig ig′ rg′ jg jg′ iRL iRR iSL iSR p q = tt
  sfun𝒱 (suc j) aX aY rg ig ig′ rg′ jg jg′ iRL iRR iSL iSR p q =
    sfun𝒱 j (CX.At-down aX) (CY.At-down aY) rg ig ig′ rg′ jg jg′
      iRL iRR iSL iSR p q
    , up (λ {_} {_} w′ e W W′ vW vW′ hW →
        ℰ-cong refl (cong (λ t → (t ⟨ _ ⟩ ⟨ _ ⟩) · W) (sym (wkwk p (leL e) f)))
          (cong (λ t → (t ⟨ _ ⟩ ⟨ _ ⟩) · W′) (sym (wkwk q (leR e) f)))
          (sfunℰ j
            (CX.rebase (CX.At-ext e aX) (leL e) (leR e) ≼-refl ≼-refl)
            (CY.rebase (CY.At-ext e aY) (leL e) (leR e) ≼-refl ≼-refl)
            (Refl-ren _ _ rg) (IsA-ren ig _) (IsA-ren ig′ _)
            (Refl-ren _ _ rg′) (IsA-ren jg _) (IsA-ren jg′ _)
            (IsA-ren iRL _) (IsA-ren iRR _) (IsA-ren iSL _) (IsA-ren iSR _)
            vW vW′ hW))

  -- the result at Y: `id γ` steps away, then the unseal opens it
  unsealY : ∀ {m₀ n₀} {α₀ β₀ : Fin m₀} {α₀′ β₀′ : Fin n₀}
    {μ : Env∼ m₀} {μ′ : Env∼ n₀} {γ : Fin m₀} {γ′ : Fin n₀}
    {νL : Env∼ m₀} {νR : Env∼ n₀} {SL SR}
    {uL : νL ‼ β₀ ≡ X♯} {uR : νR ‼ β₀′ ≡ X♯}
    → IsA B SL → IsA B SR
    → Hyp (CX.AtK {2} (suc zero) α₀ α₀′ ⊗ CY.AtK zero β₀ β₀′) (＇ zero)
        (Plug (cast (id {μ = μ} (＇ γ))) (cast (id {μ = μ′} (＇ γ′)))
          (Plug (cast (_♭_ {μ = νL} β₀ SL ⦃ uL ⦄))
            (cast (_♭_ {μ = νR} β₀′ SR ⦃ uR ⦄)) PY))
  unsealY iS iS′ zero i u u′ h p q = tt
  unsealY iS iS′ (suc j) {w = w} (_ ,ₛ aY) u u′ h p q =
    𝒪-antiL (pure-step (β-id u))
      (𝒪-antiR j (↠-step (pure-step (β-id u′)) ↠-refl)
        (𝒪-val j u u′
          (CY.unsealAt (λ _ _ l → l) ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ iS iS′ j
            (CY.At-down {w = w} aY) u u′ (𝒱-down {w = w} (＇ zero) h))))

  -- the second application, `U ⟨α♯ ↦ id δ⟩ ⟨k ↦ β♭⟩ · a`: the
  -- argument under k, then sealed at X; the result unsealed at Y
  compSecond : ∀ j {m n} {w : World j m n} {ρ : Interp 2 m n}
    {αL αR βL βR}
    → CX.At (suc zero) αL αR j w ρ → CY.At zero βL βR j w ρ
    → ∀ {U U′} → Value U → Value U′
    → 𝒱 j w ρ (＇ suc zero ⇒ ＇ zero) U U′
    → ∀ {νL νR ν′L ν′R δL δR RL RR SL SR KL KL′ KR KR′}
      {sL : flipᵐ νL ‼ αL ≡ X♯} {sR : flipᵐ νR ‼ αR ≡ X♯}
      {uL : ν′L ‼ βL ≡ X♯} {uR : ν′R ‼ βR ≡ X♯}
      {kL : flipᵐ ν′L ⊢ KL ⇝ KL′} {kR : flipᵐ ν′R ⊢ KR ⇝ KR′}
    → Refl⇝ kL → IsA A KL → IsA A KL′ → Refl⇝ kR → IsA A KR → IsA A KR′
    → IsA A RL → IsA A RR → IsA B SL → IsA B SR
    → (p : 0 ≼ m) (q : 0 ≼ n)
    → 𝒪 j PY
        ((U ⟨ _♯_ {μ = flipᵐ νL} αL RL ⦃ sL ⦄ ↦ id {μ = νL} (＇ δL) ⟩
            ⟨ kL ↦ _♭_ {μ = ν′L} βL SL ⦃ uL ⦄ ⟩) · wkTm p a)
        ((U′ ⟨ _♯_ {μ = flipᵐ νR} αR RR ⦃ sR ⦄ ↦ id {μ = νR} (＇ δR) ⟩
            ⟨ kR ↦ _♭_ {μ = ν′R} βR SR ⦃ uR ⦄ ⟩) · wkTm q a)
  compSecond zero aX aY u u′ h rk ik ik′ rk′ jk jk′ iRL iRR iSL iSR p q =
    tt
  compSecond (suc j) aX aY u u′ h rk ik ik′ rk′ jk jk′ iRL iRR iSL iSR p q =
    β⇒𝒪 j (u 《 fun 》) (u′ 《 fun 》) (wkValue p va) (wkValue q va)
      (refl𝒪 j PY-down
        {C = λ x → (_ · x) ⟨ _ ⟩} {C′ = λ x → (_ · x) ⟨ _ ⟩}
        (λ s → ξ-⟨⟩ (ξ-·₂ (u 《 fun 》) (pure-step s) refl) refl)
        (λ s → ξ-⟨⟩ (ξ-·₂ (u′ 《 fun 》) (pure-step s) refl) refl)
        (wkValue p va) (wkValue q va) unwrapped unwrapped
        rk (isA-at ik) (isA-at ik′) rk′ (isA-at jk) (isA-at jk′)
        (λ va₁ va₁′ iw iw′ → 𝒪-frame j (cast _) (cast _)
          (CX.applySeal (CX.AtK (suc zero) _ _ ⊗ CY.AtK zero _ _) j
            (CX.At-down aX ,ₛ CY.At-down aY) (CX.At-down aX) u u′ (fst h)
            ⦃ md = _ ⦄ ⦃ md′ = _ ⦄ iRL iRR va₁ va₁′
            (∣ wrapAt p (0≼ _) iw ∣ , ∣ wrapAt q (0≼ _) iw′ ∣)
            (unsealY iSL iSR))))

  -- the first application, `U ⟨c₁ ↦ d₁⟩ ⟨c₂ ↦ d₂⟩ · f`: F receives f
  -- under c₂ = g ↦ β♯ and c₁ = α♭ ↦ id γ
  compApp : ∀ j {m n} {w : World j m n} {ρ : Interp 2 m n} {αL αR βL βR}
    → CX.At (suc zero) αL αR j w ρ → CY.At zero βL βR j w ρ
    → ∀ {U U′} → Value U → Value U′ → 𝒱 j w ρ CBody U U′
    → ∀ {νL νR ν′L ν′R γL γR δL δR RL RR SL SR}
      {GL GL′ GR GR′ KL KL′ KR KR′}
      {oL : flipᵐ (flipᵐ νL) ‼ αL ≡ X♯} {oR : flipᵐ (flipᵐ νR) ‼ αR ≡ X♯}
      {sL : flipᵐ νL ‼ αL ≡ X♯} {sR : flipᵐ νR ‼ αR ≡ X♯}
      {tL : flipᵐ ν′L ‼ βL ≡ X♯} {tR : flipᵐ ν′R ‼ βR ≡ X♯}
      {uL : ν′L ‼ βL ≡ X♯} {uR : ν′R ‼ βR ≡ X♯}
      {gL : flipᵐ (flipᵐ ν′L) ⊢ GL ⇝ GL′}
      {gR : flipᵐ (flipᵐ ν′R) ⊢ GR ⇝ GR′}
      {kL : flipᵐ ν′L ⊢ KL ⇝ KL′} {kR : flipᵐ ν′R ⊢ KR ⇝ KR′}
    → Refl⇝ gL → IsA A GL → IsA A GL′ → Refl⇝ gR → IsA A GR → IsA A GR′
    → Refl⇝ kL → IsA A KL → IsA A KL′ → Refl⇝ kR → IsA A KR → IsA A KR′
    → IsA A RL → IsA A RR → IsA B SL → IsA B SR
    → (p : 0 ≼ m) (q : 0 ≼ n)
    → 𝒪 j Qa
        ((U ⟨ (_♭_ {μ = flipᵐ (flipᵐ νL)} αL RL ⦃ oL ⦄
                ↦ id {μ = flipᵐ νL} (＇ γL))
              ↦ (_♯_ {μ = flipᵐ νL} αL RL ⦃ sL ⦄ ↦ id {μ = νL} (＇ δL)) ⟩
            ⟨ (gL ↦ _♯_ {μ = flipᵐ ν′L} βL SL ⦃ tL ⦄)
              ↦ (kL ↦ _♭_ {μ = ν′L} βL SL ⦃ uL ⦄) ⟩) · wkTm p f)
        ((U′ ⟨ (_♭_ {μ = flipᵐ (flipᵐ νR)} αR RR ⦃ oR ⦄
                ↦ id {μ = flipᵐ νR} (＇ γR))
              ↦ (_♯_ {μ = flipᵐ νR} αR RR ⦃ sR ⦄ ↦ id {μ = νR} (＇ δR)) ⟩
            ⟨ (gR ↦ _♯_ {μ = flipᵐ ν′R} βR SR ⦃ tR ⦄)
              ↦ (kR ↦ _♭_ {μ = ν′R} βR SR ⦃ uR ⦄) ⟩) · wkTm q f)
  compApp zero aX aY u u′ h rg ig ig′ rg′ jg jg′ rk ik ik′ rk′ jk jk′
    iRL iRR iSL iSR p q = tt
  compApp (suc j) aX aY u u′ h rg ig ig′ rg′ jg jg′ rk ik ik′ rk′ jk jk′
      iRL iRR iSL iSR p q =
    β⇒𝒪 j (u 《 fun 》) (u′ 《 fun 》) (wkValue p vf) (wkValue q vf)
      (𝒪-frame j (cast _) (cast _)
        (apply𝒪 (CX.AtK (suc zero) _ _ ⊗ CY.AtK zero _ _) j
          (CX.At-down aX ,ₛ CY.At-down aY) u u′
          (wkValue p vf 《 fun 》) (wkValue q vf 《 fun 》)
          (appℰ j (fst h) (wkValue p vf 《 fun 》 《 fun 》)
            (wkValue q vf 《 fun 》 《 fun 》)
            (sfun𝒱 j (CX.At-down aX) (CY.At-down aY) rg ig ig′ rg′ jg jg′
              iRL iRR iSL iSR p q))
          (λ j₆ i₆ u₂ u₂′ h₂ p₆ q₆ →
            𝒪-val j₆ (u₂ 《 fun 》) (u₂′ 《 fun 》) (λ p₇ q₇ →
              𝒪-val j₆ (u₂ 《 fun 》 《 fun 》) (u₂′ 《 fun 》 《 fun 》)
                (λ p₈ q₈ →
                  compSecond j₆ (CX.rebase (proj₁ i₆) p₆ q₆ ≼-refl ≼-refl)
                    (CY.rebase (proj₂ i₆) p₇ q₇ ≼-refl ≼-refl) u₂ u₂′ h₂
                    (Refl-ren _ _ rk) (IsA-ren ik _) (IsA-ren ik′ _)
                    (Refl-ren _ _ rk′) (IsA-ren jk _) (IsA-ren jk′ _)
                    (IsA-ren iRL _) (IsA-ren iRR _)
                    (IsA-ren iSL _) (IsA-ren iSR _) p₈ q₈)))))

  -- the inner binder's reveal: the outer binder, then the applications
  H : CX.Reveal (cX A) (cX A) Qν
  H zero π π′ a₀ eL eR v v′ h = tt
  H (suc zero) π π′ a₀ eL eR v v′ h =
    𝒪-val 1 {Q = Qν} (v 《 all 》) (v′ 《 all 》)
      (λ p q → 𝒪-antiL {Q = Qf} (ν-step (v 《 all 》)) tt)
  H (suc (suc j)) {w = w} {ρ} π π′ a₀ eL eR {V} {V′} v v′ (h₀ , hv) =
    𝒪-val (suc (suc j)) {Q = Qν} (v 《 all 》) (v′ 《 all 》)
      (λ p q →
        𝒪-antiL {Q = Qf} (ν-step (v 《 all 》))
          (𝒪-antiL {Q = Qf} (ξ-⟨⟩ (pure-step (β-∀• v)) refl)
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
                            compApp j₃
                              (CX.rebase (proj₁ i) p₃ q₃ ≼-refl ≼-refl)
                              (CY.rebase (proj₂ i) p₄ q₄ ≼-refl ≼-refl)
                              u u′ hU
                              (Refl-ren _ _ (Refl-ren _ _
                                (refl-gen zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))
                              (ren₂ (isA₁ A)) (ren₂ (isA-fresh A (⇑ᵗ B)))
                              (Refl-ren _ _ (Refl-ren _ _
                                (refl-gen zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))
                              (ren₂ (isA₁ A)) (ren₂ (isA-fresh A (⇑ᵗ B)))
                              (Refl-ren _ _ (Refl-ren _ _
                                (refl-con zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))
                              (ren₂ (isA-fresh A (⇑ᵗ B))) (ren₂ (isA₁ A))
                              (Refl-ren _ _ (Refl-ren _ _
                                (refl-con zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))
                              (ren₂ (isA-fresh A (⇑ᵗ B))) (ren₂ (isA₁ A))
                              (IsA-ren (IsA-ren (isA₂ A) _) _)
                              (IsA-ren (IsA-ren (isA₂ A) _) _)
                              (IsA-ren (isA⇑ B _) _)
                              (IsA-ren (isA⇑ B _) _) p₅ q₅)))
                    j (xAt ,ₛ CY.at ≼-refl ≼-refl (sym (wkFin-refl zero))
                         (sym (wkFin-refl zero)) here)
                    body))))))
    where
    r = CY.rS j

    body : ℰ j (newPair ⌊ ⌊ w ⌋ ⌋ r) (extᴵ ρ) CBody (V •) (V′ •)
    body = ℰ-cong (cong extᴵ (wkᴵ-refl ρ))
      (cong _• (renameᵗᵐ-id V)) (cong _• (renameᵗᵐ-id V′))
      (ℰ-down j (ℰ-down (suc j) (down hv w ⊒-refl (CY.rS (suc (suc j))))))

    x : CX.At (suc zero) (π zero) (π′ zero) j (newPair ⌊ ⌊ w ⌋ ⌋ r)
      (extᴵ ρ)
    x = CX.At-suc (CX.At-ext (newPair-⊒ ⊒-refl r)
      (CX.At-down (CX.At-down a₀)))

    xAt : CX.At (suc zero) (suc (π zero)) (suc (π′ zero)) j
      (newPair ⌊ ⌊ w ⌋ ⌋ r) (extᴵ ρ)
    xAt = CX.at ≼-refl ≼-refl (CX.atL x (≼-step ≼-refl))
      (CX.atR x (≼-step ≼-refl)) (CX.At.pin x)

  Prog : Term 0
  Prog = tyApp (tyApp F (`∀ CBody) A) (CInst A) B · f · a

  run : ∀ k → 𝒪 k PY Prog Prog
  run k = 𝒪-frame k (app₁ a) (app₁ a)
    (𝒪-frame k (app₁ f) (app₁ f)
      (𝒪-frame k (bodyν B (cY A B)) (bodyν B (cY A B))
        (CX.binder𝒪 (cX A) (cX A) hF H k)))

-- the program returns W: f · a returns W′, and W, W′ are related at B
-- at every stage
comp : ∀ {F f a : Term 0} {A B : Ty 0}
  → ∅⊢ F ⦂ `∀ (`∀ CBody) → ∅⊢ f ⦂ (A ⇒ B) → ∅⊢ a ⦂ A → Value f → Value a
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp (tyApp F (`∀ CBody) A) (CInst A) B · f · a —↠[ χs ] W
  → Value W
  → ∃ₚ[ n ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n ] ∃ₚ[ W′ ∈ Term n ]
      (∥ f · a —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ (∀ j → ∃ₚ[ w ∈ World j m n ] 𝒱 j w ∅ᴵ B W W′))
comp {F} {f} {a} {A} {B} dF df da vf va {m} {W = W} r w = go (out 0)
  where
  out : ∀ i → Out (AtB B (suc i)) W (f · a)
  out i = pick (adequate i
    (Comp.run A B (closed dF) (closed df) (closed da) vf va) r w)
    where
    pick : ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ N′ ∈ Term n₁ ]
        (∥ tyApp (tyApp F (`∀ CBody) A) (CInst A) B · f · a —↠[ χs′ ] N′ ∥
         ∧ ∥ Value N′ ∥
         ∧ Out (AtB B (suc i)) W (f · a))
      → Out (AtB B (suc i)) W (f · a)
    pick (_ , (_ , (_ , (_ , (_ , o))))) = o

  go : Out (AtB B 1) W (f · a)
    → ∃ₚ[ n ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n ] ∃ₚ[ W′ ∈ Term n ]
        (∥ f · a —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
         ∧ (∀ j → ∃ₚ[ w ∈ World j m n ] 𝒱 j w ∅ᴵ B W W′))
  go (n , (χs′ , (W′ , (∣ r′ ∣ , (∣ v′ ∣ , _))))) =
    n , (χs′ , (W′ , (∣ r′ ∣ , (∣ v′ ∣ , (λ j → same j (out j))))))
    where
    move : ∀ {j n₂} {χs₂ : StoreChanges 0 n₂} {W₂ : Term n₂}
      → _≡_ {A = Σ ℕ (λ n₁ → StoreChanges 0 n₁ × Term n₁)}
          (n ,ₛ (χs′ ,ₛ W′)) (n₂ ,ₛ (χs₂ ,ₛ W₂))
      → ∃ₚ[ w ∈ World j m n₂ ] 𝒱 j w ∅ᴵ B W W₂
      → ∃ₚ[ w ∈ World j m n ] 𝒱 j w ∅ᴵ B W W′
    move refl h = h

    same : ∀ j → Out (AtB B (suc j)) W (f · a)
      → ∃ₚ[ w ∈ World j m n ] 𝒱 j w ∅ᴵ B W W′
    same j (n₂ , (χs₂ , (W₂ , (∣ r₂ ∣ , (∣ v₂ ∣ , h))))) =
      move (det-↠-value r′ v′ r₂ v₂) (lowerB B j (down h))

-- at a base type, both are the same constant
comp-base : ∀ {F f a : Term 0} {A : Ty 0} {ι : Base}
  → ∅⊢ F ⦂ `∀ (`∀ CBody) → ∅⊢ f ⦂ (A ⇒ ‵ ι) → ∅⊢ a ⦂ A
  → Value f → Value a
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → tyApp (tyApp F (`∀ CBody) A) (CInst A) (‵ ι) · f · a —↠[ χs ] W
  → Value W
  → ∃ₚ[ n ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n ] ∃ₚ[ W′ ∈ Term n ]
      (∥ f · a —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥ ∧ SameConst ι 1 W W′)
comp-base {ι = ι} dF df da vf va r w = go (comp dF df da vf va r w)
  where
  go : ∀ {m n₀} {W : Term m} {M′ : Term n₀}
    → ∃ₚ[ n ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges n₀ n ] ∃ₚ[ W′ ∈ Term n ]
        (∥ M′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
         ∧ (∀ j → ∃ₚ[ w ∈ World j m n ] 𝒱 j w ∅ᴵ (‵ ι) W W′))
    → ∃ₚ[ n ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges n₀ n ] ∃ₚ[ W′ ∈ Term n ]
        (∥ M′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥ ∧ SameConst ι 1 W W′)
  go (n , (χs′ , (W′ , (r′ , (v′ , h))))) =
    n , (χs′ , (W′ , (r′ , (v′ , base (h 1)))))
    where
    base : ∃ₚ[ w ∈ World 1 _ n ] 𝒱 1 w ∅ᴵ (‵ ι) _ W′ → SameConst ι 1 _ W′
    base (w , (_ , t)) = t
