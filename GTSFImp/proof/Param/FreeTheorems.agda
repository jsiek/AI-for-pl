{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.FreeTheorems (res : Resizing) where

-- File Charter:
--   * Classic free theorems ("Theorems for free!") for closed
--     well-typed cast-calculus terms, derived from the fundamental
--     theorem (`closed`) with relations chosen as on paper
--     (`proof.Param.FreeKit`).  "Returns" means: if the run reaches a
--     value; blame and divergence are allowed outcomes.
--   * `ident-rel`, `ident`, `ident-atom`, ∀X. X ⇒ X: the result is the
--     argument.  No theorem assumes that f is a value, so f may be
--     any compiled program.
--   * `choice-rel`, ∀X. X ⇒ X ⇒ X: for any relation P between closed
--     terms, if P a a′ and P b b′ and f [A] a b returns W, then
--     f [A′] a′ b′ returns some W′, and W, W′ are P-related values up to
--     identity wrappers (exactly, at atomic A and A′:
--     `choice-rel-atom`).  `choice`, `choice-atom`: f [A] a b returns a
--     or b (exactly, at an atomic A).
--   * `k-rel`, `k-first`, `k-first-atom`, ∀X. ∀Y. X ⇒ Y ⇒ X: the
--     result is the first argument.
--   * `const`, ∀X. X ⇒ ι: f [A] a and f [A′] a′ return the same
--     constant, for any types A, A′.
--   * `empty`, ∀X. X: an instance never returns a value.
--   * `iter-id-rel`, `iter-id`, `iter-id-atom`, ∀X. (X ⇒ X) ⇒ X ⇒ X:
--     with the identity as step function, the result is the start.

open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using ([])
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Primitives using (Const; constTy)
open import TyStore using (store-empty)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Fundamental res using (closed)
open import proof.Param.FreeKit res

private
  variable
    m : ℕ

X : Ty 1
X = ＇ zero

∅ : Ctx
∅ = ⟨ 0 , store-empty , [] ⟩

------------------------------------------------------------------------
-- Reading a wrapped result at an atomic type
------------------------------------------------------------------------

atom-eq : ∀ {A : Ty 0} {V : Term 0} {W : Term m} → Atom A
  → ∥ IdWrap (wkTy (0≼ m) A) (wkTm (0≼ m) V) W ∥ → W ≐ wkTm (0≼ m) V
atom-eq a ∣ h ∣ = wrap-atom (wkAtom a) h

-- the right program returns W′, and W, W′ are exactly closed values
-- related by P
OutAtom : (Term 0 → Term 0 → Prop) → ∀ {m₁} → Term m₁ → Term 0 → Prop
OutAtom P {m₁} W M′ =
  ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
    (∥ M′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
     ∧ ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V′ ∈ Term 0 ]
         (P V V′ ∧ W ≐ wkTm (0≼ m₁) V ∧ W′ ≐ wkTm (0≼ n₁) V′))

out-atom : ∀ {P} {A A′ : Ty 0} {m₁} {W : Term m₁} {M′ : Term 0}
  → Atom A → Atom A′ → Out P A A′ W M′ → OutAtom P W M′
out-atom aA aA′ (n₁ , χs′ , W′ , r , v , V , V′ , p , iw , iw′) =
  n₁ , χs′ , W′ , r , v , V , V′ , p , atom-eq aA iw , atom-eq aA′ iw′

------------------------------------------------------------------------
-- ∀X. X ⇒ X
------------------------------------------------------------------------

X⇒X : Ty 1
X⇒X = X ⇒ X

ident-rel : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a a′ : Term 0} {A A′ : Ty 0}
  (P : Term 0 → Term 0 → Prop)
  → ∅ ⊢ F ⦂ `∀ X⇒X → Value a → Value a′ → P a a′
  → (F ⦂∀ X⇒X [ A ]) · a —↠[ χs ] W → Value W
  → Out P A A′ W ((F ⦂∀ X⇒X [ A′ ]) · a′)
ident-rel {A = A} {A′} P ⊢F va va′ pa run w =
  readVar (adequate (At-0 ρ refl) H run w)
  where
  ρ : Interp 1 0 0
  ρ = [] ,ᴵ liftE A A′ P
  H : ∀ k → ℰ k ∅ʷ ρ X _ _
  H k = bind-app (instℰ k [] (liftE A A′ P) (closed ⊢F k)) va va′
    (var-lift P pa k ∅ʷ ρ zero refl)

-- the first argument
First : Term 0 → Term 0 → Term 0 → Prop
First a V V′ = V ≐ a

ident : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ X⇒X → Value a
  → (F ⦂∀ X⇒X [ A ]) · a —↠[ χs ] W → Value W
  → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) a) W ∥
ident {a = a} ⊢F va run w =
  pick (ident-rel (First a) ⊢F va va refl run w)
  where
  pick : ∀ {m₁ A} {W : Term m₁} {M′}
    → Out (First a) A A W M′
    → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) a) W ∥
  pick (_ , _ , _ , _ , _ , V , V′ , refl , iw , _) = iw

ident-atom : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ X⇒X → Atom A → Value a
  → (F ⦂∀ X⇒X [ A ]) · a —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m₁) a
ident-atom ⊢F aA va run w = atom-eq aA (ident ⊢F va run w)

------------------------------------------------------------------------
-- ∀X. X ⇒ X ⇒ X
------------------------------------------------------------------------

X⇒X⇒X : Ty 1
X⇒X⇒X = X ⇒ X ⇒ X

choice-rel : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a b a′ b′ : Term 0} {A A′ : Ty 0}
  (P : Term 0 → Term 0 → Prop)
  → ∅ ⊢ F ⦂ `∀ X⇒X⇒X
  → Value a → Value b → Value a′ → Value b′ → P a a′ → P b b′
  → (F ⦂∀ X⇒X⇒X [ A ]) · a · b —↠[ χs ] W → Value W
  → Out P A A′ W ((F ⦂∀ X⇒X⇒X [ A′ ]) · a′ · b′)
choice-rel {F = F} {A = A} {A′} P ⊢F va vb va′ vb′ pa pb run w =
  readVar (adequate (At-0 ρ refl) H run w)
  where
  ρ : Interp 1 0 0
  ρ = [] ,ᴵ liftE A A′ P
  H : ∀ k → ℰ k ∅ʷ ρ X _ _
  H k = bind-app
    (bind-app (instℰ k [] (liftE A A′ P) (closed ⊢F k)) va va′
      (var-lift P pa k ∅ʷ ρ zero refl))
    vb vb′ (var-lift P pb k ∅ʷ ρ zero refl)

choice-rel-atom : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a b a′ b′ : Term 0} {A A′ : Ty 0}
  (P : Term 0 → Term 0 → Prop)
  → ∅ ⊢ F ⦂ `∀ X⇒X⇒X → Atom A → Atom A′
  → Value a → Value b → Value a′ → Value b′ → P a a′ → P b b′
  → (F ⦂∀ X⇒X⇒X [ A ]) · a · b —↠[ χs ] W → Value W
  → OutAtom P W ((F ⦂∀ X⇒X⇒X [ A′ ]) · a′ · b′)
choice-rel-atom P ⊢F aA aA′ va vb va′ vb′ pa pb run w =
  out-atom aA aA′ (choice-rel P ⊢F va vb va′ vb′ pa pb run w)

-- one of the two arguments
OneOf : Term 0 → Term 0 → Term 0 → Term 0 → Prop
OneOf a b V V′ = V ≐ a ∨ V ≐ b

choice : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a b : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ X⇒X⇒X → Value a → Value b
  → (F ⦂∀ X⇒X⇒X [ A ]) · a · b —↠[ χs ] W → Value W
  → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) a) W ∥
    ∨ ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) b) W ∥
choice {a = a} {b} ⊢F va vb run w =
  pick (choice-rel (OneOf a b) ⊢F va vb va vb (inl refl) (inr refl) run w)
  where
  pick : ∀ {m₁ A} {W : Term m₁} {M′}
    → Out (OneOf a b) A A W M′
    → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) a) W ∥
      ∨ ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) b) W ∥
  pick (_ , _ , _ , _ , _ , V , V′ , inl refl , iw , _) = inl iw
  pick (_ , _ , _ , _ , _ , V , V′ , inr refl , iw , _) = inr iw

choice-atom : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a b : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ X⇒X⇒X → Atom A → Value a → Value b
  → (F ⦂∀ X⇒X⇒X [ A ]) · a · b —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m₁) a ∨ W ≐ wkTm (0≼ m₁) b
choice-atom {m₁} {W = W} {a = a} {b} {A} ⊢F aA va vb run w =
  go (choice ⊢F va vb run w)
  where
  go : ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) a) W ∥
       ∨ ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) b) W ∥
    → W ≐ wkTm (0≼ m₁) a ∨ W ≐ wkTm (0≼ m₁) b
  go (inl h) = inl (atom-eq aA h)
  go (inr h) = inr (atom-eq aA h)

------------------------------------------------------------------------
-- ∀X. ∀Y. X ⇒ Y ⇒ X
------------------------------------------------------------------------

-- the body ∀Y. X ⇒ Y ⇒ X, and its instance after X := A
KBody : Ty 2
KBody = ＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero

KInst : Ty 0 → Ty 1
KInst A = ⇑ᵗ A ⇒ ＇ zero ⇒ ⇑ᵗ A

k-rel : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a b a′ b′ : Term 0} {A A′ B B′ : Ty 0}
  (P Q : Term 0 → Term 0 → Prop)
  → ∅ ⊢ F ⦂ `∀ (`∀ KBody)
  → Value a → Value b → Value a′ → Value b′ → P a a′ → Q b b′
  → ((F ⦂∀ `∀ KBody [ A ]) ⦂∀ KInst A [ B ]) · a · b —↠[ χs ] W
  → Value W
  → Out P A A′ W (((F ⦂∀ `∀ KBody [ A′ ]) ⦂∀ KInst A′ [ B′ ]) · a′ · b′)
k-rel {A = A} {A′} {B} {B′} P Q ⊢F va vb va′ vb′ pa qb run w =
  readVar (adequate (At-0 ρ refl) H run w)
  where
  ρ : Interp 2 0 0
  ρ = [] ,ᴵ liftE A A′ P ,ᴵ liftE B B′ Q
  H : ∀ k → ℰ k ∅ʷ ρ (＇ suc zero) _ _
  H k = bind-app
    (bind-app
      (instℰ k ([] ,ᴵ liftE A A′ P) (liftE B B′ Q)
        (instℰ k [] (liftE A A′ P) (closed ⊢F k)))
      va va′ (var-lift P pa k ∅ʷ ρ (suc zero) refl))
    vb vb′ (var-lift Q qb k ∅ʷ ρ zero refl)

-- anything, as the second argument
Any : Term 0 → Term 0 → Prop
Any V V′ = ⊤ₚ

k-first : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a b : Term 0} {A B : Ty 0}
  → ∅ ⊢ F ⦂ `∀ (`∀ KBody) → Value a → Value b
  → ((F ⦂∀ `∀ KBody [ A ]) ⦂∀ KInst A [ B ]) · a · b —↠[ χs ] W
  → Value W
  → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) a) W ∥
k-first {a = a} {B = B} ⊢F va vb run w =
  pick (k-rel {B′ = B} (First a) Any ⊢F va vb va vb refl tt run w)
  where
  pick : ∀ {m₁ A} {W : Term m₁} {M′}
    → Out (First a) A A W M′ → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) a) W ∥
  pick (_ , _ , _ , _ , _ , V , V′ , refl , iw , _) = iw

k-first-atom : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a b : Term 0} {A B : Ty 0}
  → ∅ ⊢ F ⦂ `∀ (`∀ KBody) → Atom A → Value a → Value b
  → ((F ⦂∀ `∀ KBody [ A ]) ⦂∀ KInst A [ B ]) · a · b —↠[ χs ] W
  → Value W
  → W ≐ wkTm (0≼ m₁) a
k-first-atom ⊢F aA va vb run w = atom-eq aA (k-first ⊢F va vb run w)

------------------------------------------------------------------------
-- ∀X. X ⇒ ι
------------------------------------------------------------------------

-- the two arguments, at different types
Args : Term 0 → Term 0 → Term 0 → Term 0 → Prop
Args a a′ V V′ = V ≐ a ∧ V′ ≐ a′

const : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F a a′ : Term 0} {A A′ : Ty 0} {ι : Base}
  → ∅ ⊢ F ⦂ `∀ (X ⇒ ‵ ι) → Value a → Value a′
  → (F ⦂∀ (X ⇒ ‵ ι) [ A ]) · a —↠[ χs ] W → Value W
  → ∃ₚ[ κ ∈ Const ]
      (W ≐ $ κ ∧ constTy {0} κ ≐ ‵ ι
       ∧ ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ]
           ∥ (F ⦂∀ (X ⇒ ‵ ι) [ A′ ]) · a′ —↠[ χs′ ] $ κ ∥)
const {a = a} {a′} {A} {A′} ⊢F va va′ run w =
  readBase (adequate (At-0 {i = zero} ρ refl) H run w)
  where
  E = liftE A A′ (Args a a′)
  ρ : Interp 1 0 0
  ρ = [] ,ᴵ E
  H : ∀ k → ℰ k ∅ʷ ρ (‵ _) _ _
  H k = bind-app (instℰ k [] E (closed ⊢F k)) va va′
    (var-lift (Args a a′) (refl , refl) k ∅ʷ ρ zero refl)

------------------------------------------------------------------------
-- ∀X. X
------------------------------------------------------------------------

None : Term 0 → Term 0 → Prop
None V V′ = ⊥ₚ

empty : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁} {F : Term 0}
  {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ X
  → F ⦂∀ X [ A ] —↠[ χs ] W → Value W → ⊥
empty {A = A} ⊢F run w =
  ⊥ₚ-elim (readEmpty (adequate (At-0 ρ refl) H run w))
  where
  ρ : Interp 1 0 0
  ρ = [] ,ᴵ liftE A A None
  H : ∀ k → ℰ k ∅ʷ ρ X _ _
  H k = instℰ k [] (liftE A A None) (closed ⊢F k)

------------------------------------------------------------------------
-- ∀X. (X ⇒ X) ⇒ X ⇒ X, with the identity as the step function
------------------------------------------------------------------------

IterTy : Ty 1
IterTy = (X ⇒ X) ⇒ X ⇒ X

idᵗ : Term 0
idᵗ = ƛ (` 0)

iter-id-rel : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F z z′ : Term 0} {A A′ : Ty 0}
  (P : Term 0 → Term 0 → Prop)
  → ∅ ⊢ F ⦂ `∀ IterTy → Value z → Value z′ → P z z′
  → (F ⦂∀ IterTy [ A ]) · idᵗ · z —↠[ χs ] W → Value W
  → Out P A A′ W ((F ⦂∀ IterTy [ A′ ]) · idᵗ · z′)
iter-id-rel {A = A} {A′} P ⊢F vz vz′ pz run w =
  readVar (adequate (At-0 ρ refl) H run w)
  where
  ρ : Interp 1 0 0
  ρ = [] ,ᴵ liftE A A′ P
  H : ∀ k → ℰ k ∅ʷ ρ X _ _
  H k = bind-app
    (bind-app (instℰ k [] (liftE A A′ P) (closed ⊢F k)) (ƛ _) (ƛ _)
      (idRel k ∅ʷ ρ X))
    vz vz′ (var-lift P pz k ∅ʷ ρ zero refl)

iter-id : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F z : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ IterTy → Value z
  → (F ⦂∀ IterTy [ A ]) · idᵗ · z —↠[ χs ] W → Value W
  → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) z) W ∥
iter-id {z = z} ⊢F vz run w =
  pick (iter-id-rel (First z) ⊢F vz vz refl run w)
  where
  pick : ∀ {m₁ A} {W : Term m₁} {M′}
    → Out (First z) A A W M′ → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) z) W ∥
  pick (_ , _ , _ , _ , _ , V , V′ , refl , iw , _) = iw

iter-id-atom : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F z : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ IterTy → Atom A → Value z
  → (F ⦂∀ IterTy [ A ]) · idᵗ · z —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m₁) z
iter-id-atom ⊢F aA vz run w = atom-eq aA (iter-id ⊢F vz run w)
