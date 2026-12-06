{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module ParametricityExamples (res : Resizing) where

-- File Charter:
--   * The free theorems of `Parametricity` and `FreeTheorems` applied
--     to concrete runs, evaluated by `Eval.eval`; one application of a
--     theorem per example.
--   * ∀X. X ⇒ X: `f = (ΛX. ƛ x. x) ⟨ ∀ᶜ (id X ↦ id X) ⟩` is the value
--     that the compiled source program
--     `pass = (λ h : ∀X. X ⇒ X. h) (ΛX. λ x : X. x)` returns
--     (notes/ParamCounterexample.agda).  `f [ℕ] 3` returns 3 exactly
--     (`free-id-atom`); `f [ℕ ⇒ ℕ] g` returns `g ⟨ c ⟩ ⟨ c ⟩` with
--     `c = id ℕ ↦ id ℕ`, g up to identity wrappers (`free-id`); so does
--     the compiled program itself, `compileᴱ pass [ℕ ⇒ ℕ] g`
--     (`free-id-compileᴱ`).
--   * ∀X. X ⇒ X ⇒ X: `sel [ℕ] 1 2` returns 1, one of the arguments
--     (`free-choice-atom`); with the relation {(1, true), (2, false)},
--     `sel [𝔹] true false` returns true, the same choice at another
--     type (`free-choice-rel-atom`).
--   * ∀X. ∀Y. X ⇒ Y ⇒ X: `k2 [ℕ ⇒ ℕ] [𝔹] g true` returns g wrapped in
--     two identity conversions (notes/ParamConvCounterexample.agda),
--     the first argument up to identity wrappers (`free-k`).
--   * ∀X. X ⇒ 𝔹: `konst [ℕ] 3` returns true, so `konst [ℕ ⇒ ℕ] g`
--     returns true too (`free-const`).
--   * ∀X. X: `bottom = (ΛX. 0 ⟨ ℕ ! ⟩) ⟨ bot-intro ⟩` blames at `ℕ`,
--     and no instance of it returns a value (`free-empty`).
--   * ∀X. (X ⇒ X) ⇒ X ⇒ X: `twice [ℕ] id 3` returns 3
--     (`free-iter-id-atom`).

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Primitives using (κℕ; κ𝔹; Const; constTy)
open import TyStore using (store-empty)
open import Consistency
open import Conversion using (id↑; id↓; _↦↑_; _↦↓_)
open import CastTerms
open import Reduction
open import Eval
import TermCtx
open import TermCtx using (Z; S)
import GradualTerms as G
open import GradualTypeCheck
  using (type-check-expect; IsJust; is-just; fromJust)
open import Elaborate using (compileᴱ)
open import Resizing hiding (Resizing)
open import ParamWorld using (0≼; wkTy; wkTm)
open import ParamRelation res using (IdWrap)
open import Parametricity using (free-id; free-id-atom; free-id-compileᴱ)
open import FreeTheorems
  using (X⇒X⇒X; KBody; KInst; IterTy; free-choice-atom;
         free-choice-rel-atom; free-k; free-const; free-empty;
         free-iter-id-atom)

∅ : Ctx
∅ = ⟨ 0 , store-empty , [] ⟩

X⇒X : Ty 1
X⇒X = ＇ zero ⇒ ＇ zero

ℕ⇒ℕ : ∀ {Δ} → Ty Δ
ℕ⇒ℕ = ‵ `ℕ ⇒ ‵ `ℕ

nat : ℕ → ∀ {Δ} → Term Δ
nat n = $ (κℕ n)

bool : Bool → ∀ {Δ} → Term Δ
bool b = $ (κ𝔹 b)

g : ∀ {Δ} → Term Δ
g = ƛ (` 0)

-- the value a run returns, if it returns one within the fuel
returned? : ∀ {M : Term 0} → Maybe (EvalOutcome M) → Maybe (EvalResult M)
returned? (just (returned r)) = just r
returned? (just (blamed χs b)) = nothing
returned? nothing = nothing

-- whether a run blames within the fuel
blamed? : ∀ {M : Term 0} → Maybe (EvalOutcome M) → Bool
blamed? (just (returned r)) = false
blamed? (just (blamed χs b)) = true
blamed? nothing = false

------------------------------------------------------------------------
-- ∀X. X ⇒ X
------------------------------------------------------------------------

-- the identity cast at ∀X. X ⇒ X
idAll : (`∀ X⇒X) ∼ (`∀ X⇒X)
idAll = ∀ᶜ (id (＇ zero) ↦ id (＇ zero))

f : Term 0
f = (Λ (ƛ (` 0))) ⟨ idAll ⟩

f-⊢ : ∅ ⊢ f ⦂ `∀ X⇒X
f-⊢ = ⊢⟨⟩ (⊢Λ (ƛ (` 0)) (⊢ƛ (⊢` Z))) idAll

-- At ℕ: exactly the argument

runℕ : EvalResult ((f ⦂∀ X⇒X [ ‵ `ℕ ]) · nat 3)
runℕ = fromJust (returned? (eval 20 ((f ⦂∀ X⇒X [ ‵ `ℕ ]) · nat 3)))
  is-just

-- f [ℕ] 3 returns 3
resultℕ : term runℕ ≐ wkTm (0≼ (Δ′ runℕ)) (nat 3)
resultℕ = free-id-atom res f-⊢ (‵ `ℕ) ($ (κℕ 3)) (trace runℕ)
  (value runℕ)

-- At ℕ ⇒ ℕ: up to identity wrappers

-- the identity cast at ℕ ⇒ ℕ that β-∀ creates from `id X`, after the
-- allocation
c : extᵐ (idᶜ {0}) ⊢ ℕ⇒ℕ ∼ ℕ⇒ℕ
c = id (‵ `ℕ) ↦ id (‵ `ℕ)

runFun : EvalResult ((f ⦂∀ X⇒X [ ℕ⇒ℕ ]) · g)
runFun = fromJust (returned? (eval 20 ((f ⦂∀ X⇒X [ ℕ⇒ℕ ]) · g))) is-just

-- the run returns g wrapped twice in c
runFun-term : term runFun ≡ g ⟨ c ⟩ ⟨ c ⟩
runFun-term = refl

-- which the free theorem reads as g up to identity wrappers
resultFun : ∥ IdWrap (wkTy (0≼ 1) ℕ⇒ℕ) (wkTm (0≼ 1) g) (g ⟨ c ⟩ ⟨ c ⟩) ∥
resultFun = free-id res f-⊢ (ƛ (` 0)) (trace runFun) (value runFun)

-- The compiled source program

polyIdᴳ : G.GTerm 0
polyIdᴳ = G.Λ (G.ƛ ＇ 0 ⇒ G.` 0)

-- (λ h : ∀X. X ⇒ X. h) (ΛX. λ x : X. x)
passᴳ : G.GTerm 0
passᴳ = (G.ƛ `∀ X⇒X ⇒ G.` 0) G.·[ 0 ] polyIdᴳ

pass-check : IsJust (type-check-expect 0 [] passᴳ (`∀ X⇒X))
pass-check = is-just

pass-⊢ : 0 G.∣ [] ⊢ passᴳ ⦂ `∀ X⇒X
pass-⊢ = fromJust (type-check-expect 0 [] passᴳ (`∀ X⇒X)) pass-check

runPass : EvalResult ((compileᴱ pass-⊢ ⦂∀ X⇒X [ ℕ⇒ℕ ]) · g)
runPass =
  fromJust (returned? (eval 40 ((compileᴱ pass-⊢ ⦂∀ X⇒X [ ℕ⇒ℕ ]) · g)))
    is-just

-- the compiled program, instantiated and applied, returns g wrapped
-- twice in c, which the free theorem reads as g up to identity wrappers
runPass-term : term runPass ≡ g ⟨ c ⟩ ⟨ c ⟩
runPass-term = refl

resultPass :
  ∥ IdWrap (wkTy (0≼ (Δ′ runPass)) ℕ⇒ℕ) (wkTm (0≼ (Δ′ runPass)) g)
      (term runPass) ∥
resultPass =
  free-id-compileᴱ res pass-⊢ (ƛ (` 0)) (trace runPass) (value runPass)

------------------------------------------------------------------------
-- ∀X. X ⇒ X ⇒ X
------------------------------------------------------------------------

sel : Term 0
sel = Λ (ƛ (ƛ (` 1)))

sel-⊢ : ∅ ⊢ sel ⦂ `∀ X⇒X⇒X
sel-⊢ = ⊢Λ (ƛ (ƛ (` 1))) (⊢ƛ (⊢ƛ (⊢` (S Z))))

runSel : EvalResult ((sel ⦂∀ X⇒X⇒X [ ‵ `ℕ ]) · nat 1 · nat 2)
runSel =
  fromJust (returned? (eval 20 ((sel ⦂∀ X⇒X⇒X [ ‵ `ℕ ]) · nat 1 · nat 2)))
    is-just

runSel-term : term runSel ≡ nat 1
runSel-term = refl

-- sel [ℕ] 1 2 returns 1 or 2
resultSel : term runSel ≐ wkTm (0≼ (Δ′ runSel)) (nat 1)
  ∨ term runSel ≐ wkTm (0≼ (Δ′ runSel)) (nat 2)
resultSel = free-choice-atom res sel-⊢ (‵ `ℕ) ($ (κℕ 1)) ($ (κℕ 2))
  (trace runSel) (value runSel)

-- the relation {(1, true), (2, false)} between ℕ and 𝔹
Graph : Term 0 → Term 0 → Prop
Graph V V′ = (V ≐ nat 1 ∧ V′ ≐ bool true)
  ∨ (V ≐ nat 2 ∧ V′ ≐ bool false)

-- If a run returns 1 and its related run returns some W′, then W′ is
-- true.
sameChoice : ∀ {m} {W : Term m} {M′ : Term 0} → W ≡ nat 1
  → ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ] ∃ₚ[ W′ ∈ Term m′ ]
      (∥ M′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V′ ∈ Term 0 ]
           (Graph V V′ ∧ W ≐ wkTm (0≼ m) V ∧ W′ ≐ wkTm (0≼ m′) V′))
  → ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ]
      ∥ M′ —↠[ χs′ ] bool true ∥
sameChoice refl (m′ , χs′ , W′ , r , v , V , V′ , inl (refl , refl) ,
  refl , refl) = m′ , χs′ , r
sameChoice refl (m′ , χs′ , W′ , r , v , V , V′ , inr (refl , refl) ,
  () , e′)

-- sel [𝔹] true false returns true, if it returns: the same choice
resultSel𝔹 : ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ]
  ∥ (sel ⦂∀ X⇒X⇒X [ ‵ `𝔹 ]) · bool true · bool false —↠[ χs′ ] bool true ∥
resultSel𝔹 = sameChoice runSel-term
  (free-choice-rel-atom res Graph sel-⊢ (‵ `ℕ) (‵ `𝔹)
    ($ (κℕ 1)) ($ (κℕ 2)) ($ (κ𝔹 true)) ($ (κ𝔹 false))
    (inl (refl , refl)) (inr (refl , refl)) (trace runSel) (value runSel))

------------------------------------------------------------------------
-- ∀X. ∀Y. X ⇒ Y ⇒ X
------------------------------------------------------------------------

k2 : Term 0
k2 = Λ (Λ (ƛ (ƛ (` 1))))

k2-⊢ : ∅ ⊢ k2 ⦂ `∀ (`∀ KBody)
k2-⊢ = ⊢Λ (Λ (ƛ (ƛ (` 1)))) (⊢Λ (ƛ (ƛ (` 1))) (⊢ƛ (⊢ƛ (⊢` (S Z)))))

-- k2 [ℕ ⇒ ℕ] [𝔹] g true
runK : EvalResult
  (((k2 ⦂∀ `∀ KBody [ ℕ⇒ℕ ]) ⦂∀ KInst ℕ⇒ℕ [ ‵ `𝔹 ]) · g · bool true)
runK = fromJust (returned? (eval 20
  (((k2 ⦂∀ `∀ KBody [ ℕ⇒ℕ ]) ⦂∀ KInst ℕ⇒ℕ [ ‵ `𝔹 ]) · g · bool true)))
  is-just

-- g comes back wrapped in two identity conversions
runK-term : term runK
  ≡ (g ↓ (id↑ (‵ `ℕ) ↦↓ id↓ (‵ `ℕ))) ↑ (id↓ (‵ `ℕ) ↦↑ id↑ (‵ `ℕ))
runK-term = refl

-- which the free theorem reads as g up to identity wrappers
resultK : ∥ IdWrap (wkTy (0≼ (Δ′ runK)) ℕ⇒ℕ) (wkTm (0≼ (Δ′ runK)) g)
  (term runK) ∥
resultK = free-k res k2-⊢ (ƛ (` 0)) ($ (κ𝔹 true)) (trace runK) (value runK)

------------------------------------------------------------------------
-- ∀X. X ⇒ 𝔹
------------------------------------------------------------------------

konst : Term 0
konst = Λ (ƛ (bool true))

konst-⊢ : ∅ ⊢ konst ⦂ `∀ (＇ zero ⇒ ‵ `𝔹)
konst-⊢ = ⊢Λ (ƛ (bool true)) (⊢ƛ (⊢$ (κ𝔹 true)))

runKonst : EvalResult ((konst ⦂∀ (＇ zero ⇒ ‵ `𝔹) [ ‵ `ℕ ]) · nat 3)
runKonst = fromJust
  (returned? (eval 20 ((konst ⦂∀ (＇ zero ⇒ ‵ `𝔹) [ ‵ `ℕ ]) · nat 3)))
  is-just

runKonst-term : term runKonst ≡ bool true
runKonst-term = refl

-- konst [ℕ] 3 returns a constant κ, and konst [ℕ ⇒ ℕ] g returns κ too
resultKonst : ∃ₚ[ κ ∈ Const ]
  (term runKonst ≐ $ κ ∧ constTy {0} κ ≐ ‵ `𝔹
   ∧ ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ]
       ∥ (konst ⦂∀ (＇ zero ⇒ ‵ `𝔹) [ ℕ⇒ℕ ]) · g —↠[ χs′ ] $ κ ∥)
resultKonst = free-const res {A′ = ℕ⇒ℕ} konst-⊢ ($ (κℕ 3)) (ƛ (` 0))
  (trace runKonst) (value runKonst)

------------------------------------------------------------------------
-- ∀X. X
------------------------------------------------------------------------

-- 0 injected into ★, under a Λ: a value of type ∀X. ★
ℕ!¹ : _∼_ {Δ = 1} (‵ `ℕ) ★
ℕ!¹ = id (‵ `ℕ) !

-- cast to ∀X. X
bottom : Term 0
bottom = (Λ (nat 0 ⟨ ℕ!¹ ⟩)) ⟨ bot-intro {μ = idᶜ} ⟩

bottom-⊢ : ∅ ⊢ bottom ⦂ `∀ (＇ zero)
bottom-⊢ =
  ⊢⟨⟩ (⊢Λ (($ (κℕ 0)) 《 inj 》) (⊢⟨⟩ (⊢$ (κℕ 0)) ℕ!¹))
    (bot-intro {μ = idᶜ})

-- bottom [ℕ] blames
bottom-blames : blamed? (eval 20 (bottom ⦂∀ ＇ zero [ ‵ `ℕ ])) ≡ true
bottom-blames = refl

-- and no instance of bottom returns a value
bottom-never : ∀ {m} {χs : StoreChanges 0 m} {W : Term m} {A : Ty 0}
  → bottom ⦂∀ ＇ zero [ A ] —↠[ χs ] W → Value W → ⊥
bottom-never = free-empty res bottom-⊢

------------------------------------------------------------------------
-- ∀X. (X ⇒ X) ⇒ X ⇒ X
------------------------------------------------------------------------

twice : Term 0
twice = Λ (ƛ (ƛ (` 1 · (` 1 · ` 0))))

twice-⊢ : ∅ ⊢ twice ⦂ `∀ IterTy
twice-⊢ = ⊢Λ (ƛ (ƛ (` 1 · (` 1 · ` 0))))
  (⊢ƛ (⊢ƛ (⊢· (⊢` (S Z)) (⊢· (⊢` (S Z)) (⊢` Z)))))

runTwice : EvalResult ((twice ⦂∀ IterTy [ ‵ `ℕ ]) · g · nat 3)
runTwice = fromJust
  (returned? (eval 20 ((twice ⦂∀ IterTy [ ‵ `ℕ ]) · g · nat 3)))
  is-just

-- twice [ℕ] id 3 returns 3
resultTwice : term runTwice ≐ wkTm (0≼ (Δ′ runTwice)) (nat 3)
resultTwice = free-iter-id-atom res twice-⊢ (‵ `ℕ) ($ (κℕ 3))
  (trace runTwice) (value runTwice)
