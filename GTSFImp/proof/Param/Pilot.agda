{-# OPTIONS --prop #-}

open import Resizing using (Resizing)
import ParamRelation as PR
open import ParamWorld using (World; Hist)
open import Types using (TyCtx; Ty; ＇_; _⇒_)
open import CastTerms using (Term; Value; _·_)

module proof.Param.Pilot (res : Resizing)
  -- assumed for the pilot: the bind lemma at an application
  (bind-app : ∀ {k Δ m n} {w : World k m n} {ρ : PR.Interp res Δ m n}
     {A B : Ty Δ} {L : Term m} {L′ : Term n} {V : Term m} {V′ : Term n}
     → PR.ℰ res k w ρ (A ⇒ B) L L′ → Value V → Value V′
     → PR.𝒱 res k w ρ A V V′
     → PR.ℰ res k w ρ B (L · V) (L′ · V′))
  where

-- File Charter:
--   * The `--prop` pilot (notes/parametricity.md, Section 7): the free
--     theorem for `∀X. X ⇒ X`, derived from the relation of
--     `ParamRelation` and an assumed bind lemma (a module parameter,
--     not a postulate; the real one is proved in Phase 3).
--   * It exercises the parts of the relation where `Prop` matters:
--     resizing in and out of the `∀` clause and the value case of `ℰ`,
--     eliminating `Prop` existentials into `Prop` goals, choosing a
--     semantic relation (a singleton), proving it Kripke, and reading
--     the closure `Close` back as a squashed wrapping `IdWrap`.

open import Agda.Primitive using (lzero; lsuc)
open import Data.Fin using (zero)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤′_; ≤′-refl; ≤′-step)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Data.Vec using (Vec; _∷_; lookup)

open import Types
open import Consistency using (Env∼; _⊢_∼_)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.LR.Steps using (_—→^_[_]_; none; more)

open Resizing.Resizing res

private
  variable
    Δ m n : TyCtx

------------------------------------------------------------------------
-- Weakening composes
------------------------------------------------------------------------

≤′-trans : ∀ {a b c} → a ≤′ b → b ≤′ c → a ≤′ c
≤′-trans p ≤′-refl = p
≤′-trans p (≤′-step q) = ≤′-step (≤′-trans p q)

wkTm-trans : ∀ {a b c} (p : a ≤′ b) (q : b ≤′ c) (M : Term a)
  → wkTm q (wkTm p M) ≡ wkTm (≤′-trans p q) M
wkTm-trans p ≤′-refl M = refl
wkTm-trans p (≤′-step q) M = cong ⇑ᵗᵐ (wkTm-trans p q M)

0≤′ : ∀ m → 0 ≤′ m
0≤′ zero = ≤′-refl
0≤′ (suc m) = ≤′-step (0≤′ m)

0≤′-unique : ∀ {m} (p : 0 ≤′ m) → p ≡ 0≤′ m
0≤′-unique ≤′-refl = refl
0≤′-unique (≤′-step p) = cong ≤′-step (0≤′-unique p)

------------------------------------------------------------------------
-- The singleton relation {(V, V)}, for a closed V
------------------------------------------------------------------------

single : Term 0 → SemRel
single V k {m} {n} w T T′ W W′ =
  W ≐ wkTm (0≤′ m) V ∧ W′ ≐ wkTm (0≤′ n) V

≐-wk : ∀ {a b} (V : Term 0) (q : a ≤′ b)
  → wkTm q (wkTm (0≤′ a) V) ≐ wkTm (0≤′ b) V
≐-wk {a} {b} V q =
  ≡→≐ (wkTm-trans (0≤′ a) q V) (0≤′-unique (≤′-trans (0≤′ a) q))
  where
  ≡→≐ : ∀ {X : Term b} {p : 0 ≤′ b}
    → X ≡ wkTm p V → p ≡ 0≤′ b → X ≐ wkTm (0≤′ b) V
  ≡→≐ refl refl = refl

single-kripke : ∀ V → Kripke (single V)
single-kripke V k e (refl , refl) = ≐-wk V (leL e) , ≐-wk V (leR e)

------------------------------------------------------------------------
-- Adequacy: following the left run through the guarded ℰ
------------------------------------------------------------------------

-- the bound variable is read by the relation R, whatever the stores
record SemAt0 (R : SemRel) {m n} (ρ : Interp (suc Δ) m n) : Set₁ where
  constructor sem-at
  field
    T : Ty m
    T′ : Ty n
    eq : lookup ρ zero ≡ sem T T′ R

semAt0-wk : ∀ {R} {m n m′ n′} (p : m ≤′ m′) (q : n ≤′ n′)
  (ρ : Interp (suc Δ) m n)
  → SemAt0 R ρ → SemAt0 R (wkᴵ p q ρ)
semAt0-wk p q (E ∷ ρ) (sem-at T T′ eq) =
  sem-at (wkTy p T) (wkTy q T′) (cong (wkEntry p q) eq)

semAt0-step : ∀ {R} {m m₁ n} (χ : StoreChange m m₁) (ρ : Interp (suc Δ) m n)
  → SemAt0 R ρ → SemAt0 R (stepᴵ χ ρ)
semAt0-step keep ρ s = s
semAt0-step (bind A) ρ s = semAt0-wk (≤′-step ≤′-refl) ≤′-refl ρ s

-- the result of adequacy: a related right value, in some world and
-- interpretation that still reads the bound variable by R
data Result (R : SemRel) (k : ℕ) {m₁} (A : Ty (suc Δ)) (N : Term m₁)
    : Prop₁ where
  result : ∀ {n₁} (w₁ : World (suc k) m₁ n₁) (ρ₁ : Interp (suc Δ) m₁ n₁)
    (N′ : Term n₁)
    → ∥ SemAt0 R ρ₁ ∥ → 𝒱 (suc k) w₁ ρ₁ A N N′ → Result R k A N

adequacy : ∀ {R} j k {m n m₁} {w : World (j + suc k) m n}
  {ρ : Interp (suc Δ) m n} {A : Ty (suc Δ)} {M : Term m} {M′ : Term n}
  {χs : StoreChanges m m₁} {N : Term m₁}
  → SemAt0 R ρ
  → ℰ (j + suc k) w ρ A M M′
  → M —→^ j [ χs ] N → Value N
  → Result R k A N
adequacy zero k s (val , _ , _) none v with down (val v)
adequacy zero k s (val , _ , _) none v
  | n′ , χs , V′ , w′ , e , (_ , _ , rel) =
  result w′ _ V′ ∣ semAt0-wk (leL e) (leR e) _ s ∣ rel
adequacy (suc j) k s (_ , _ , step) (more {χ = χ} st ss) v =
  adequacy j k (semAt0-step χ _ s) (step χ _ st) ss v

------------------------------------------------------------------------
-- Reading the closure back
------------------------------------------------------------------------

-- W is V wrapped in zero or more inert identity wrappers at T
data IdWrap {m} (T : Ty m) (V : Term m) : Term m → Set where
  here : IdWrap T V V
  wrap : ∀ {W W′} → IdWrap T V W → IdStep T W W′ → IdWrap T V W′

∥wrap∥ : ∀ {m} {T : Ty m} {V W W′ : Term m}
  → ∥ IdWrap T V W ∥ → IdStep T W W′ → ∥ IdWrap T V W′ ∥
∥wrap∥ ∣ h ∣ s = ∣ wrap h s ∣

close→wrap : ∀ {T : Ty m} {T′ : Ty n} {V₀ : Term m} {V₀′ : Term n}
  {W : Term m} {W′ : Term n}
  → Close T T′ (λ X Y → X ≐ V₀ ∧ Y ≐ V₀′) W W′ → ∥ IdWrap T V₀ W ∥
close→wrap (base (refl , _)) = ∣ here ∣
close→wrap (wrapL s h) = ∥wrap∥ (close→wrap h) s
close→wrap (wrapR s h) = close→wrap h

------------------------------------------------------------------------
-- The free theorem for ∀X. X ⇒ X
------------------------------------------------------------------------

substₚ : ∀ {ℓ ℓ′} {A : Set ℓ} (P : A → Prop ℓ′) {x y : A}
  → x ≡ y → P x → P y
substₚ P refl p = p

X⇒X : Ty 1
X⇒X = ＇ zero ⇒ ＇ zero

-- V is related to itself at X, read as {(V, V)}
var-single : ∀ {A : Ty 0} {ρ₀ : Interp 0 0 0} (V : Term 0) k
  (w : World k 0 0)
  → 𝒱 k w (ρ₀ ,ᴵ sem A A (single V)) (＇ zero) V V
var-single V zero w = tt
var-single V (suc k) w = var-single V k ⌊ w ⌋ , base (refl , refl)

+-suc : ∀ j k → j + suc k ≡ suc (j + k)
+-suc zero k = refl
+-suc (suc j) k = cong suc (+-suc j k)

-- if f [A] V returns W, then W is V up to identity wrappers
free-id : ∀ {j m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  (F V : Term 0) (A : Ty 0)
  → (∀ k → 𝒱 k empty ∅ᴵ (`∀ X⇒X) F F)
  → Value V
  → (F ⦂∀ X⇒X [ A ]) · V —→^ j [ χs ] W → Value W
  → ∃ₚ[ T ∈ Ty m₁ ] ∥ IdWrap T (wkTm (0≤′ m₁) V) W ∥
free-id {j} F V A hF v run w with hF (suc (j + 0))
free-id {j} F V A hF v run w | _ , clause =
  read (adequacy j 0 (sem-at A A refl)
    (substₚ (λ s → ℰ s empty ρ X′ L L) (sym (+-suc j 0)) app) run w)
  where
  open import Relation.Binary.PropositionalEquality using (sym)
  R = single V
  ρ : Interp 1 0 0
  ρ = ∅ᴵ ↑ᴵ ⊒-refl {w = empty {E = Rel (suc (j + 0))}} ,ᴵ sem A A R
  X′ : Ty 1
  X′ = ＇ zero
  L = (F ⦂∀ X⇒X [ A ]) · V
  inst = down clause empty ⊒-refl A A R (single-kripke V)
  app : ℰ (suc (j + 0)) empty ρ X′ L L
  app = bind-app inst v v (var-single V (suc (j + 0)) empty)
  read : ∀ {m₁} {W : Term m₁} → Result R 0 X′ W
    → ∃ₚ[ T ∈ Ty m₁ ] ∥ IdWrap T (wkTm (0≤′ m₁) V) W ∥
  read (result w₁ ρ₁ N′ ∣ sem-at T T′ eq ∣ (_ , rel)) =
    T , close→wrap (substₚ (λ E → var 0 w₁ E _ N′) eq rel)
