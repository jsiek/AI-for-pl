{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module notes.MergedStageCounterexample (res : Resizing) where

-- File Charter:
--   * A checked negative record for notes/merged-relation.md, Section 3
--     (the stop): with worlds stratified by stage (`ParamWorld`), the
--     relation at `★` is not a "later" relation.  It reads a tagged
--     name pair's payload through the stage-k component of the pair's
--     relation, which a world of stage k + 1 holds and its truncation
--     `⌊ w ⌋` does not.
--   * Two worlds of stage 1 with one name pair each, whose relations
--     differ only in that component (`⊤` against `⊥`), have the same
--     truncation (`same-truncation`, by `refl`), but the payload clause
--     of `★` (`ParamRelation.Sealed`) holds in the first and fails in
--     the second.  So no relation L of the truncated world agrees with
--     it (`not-later`).
--   * In the merged relation's `≻` direction, the leaf of a left-only
--     variable must be such a later relation (a left `gen` stores it as
--     its name's tag, read one stage down), while `•⊑` at `★` needs the
--     leaf to be the relation at `★` itself.
--   * The two programs of the note's example, compiled and run: both
--     return (`left-returns`, `right-returns`); the left allocates α
--     (the `gen` instantiated at `★`) before β (the name whose pair the argument is
--     tagged with), the right allocates β′ only (`left-allocs`,
--     `right-allocs`).

open import Data.Fin using (zero)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; map)
open import Data.Nat using (ℕ; s≤s; z≤n)
open import Data.Product using (_,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Primitives using (κℕ)
open import Conversion using (seal)
open import CastTerms using (Term; $; _↓_)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res using (Sealed; seal-view)
open import Eval using (eval; outcomeCtx; EvalOutcome; returned; blamed)
open import Data.Bool using (Bool; true; false)
import GradualTerms as G
open import GradualTypeCheck
  using (type-check-expect; IsJust; is-just; fromJust)
open import Elaborate using (compileᴱ)

open Resizing.Resizing res

------------------------------------------------------------------------
-- Two worlds of stage 1 with the same truncation
------------------------------------------------------------------------

topT topF : RelTop 0
topT w T T′ V V′ = ⊤ₚ
topF w T T′ V V′ = ⊥ₚ

kripkeT : KripkeTop 0 topT
kripkeT e r = tt

kripkeF : KripkeTop 0 topF
kripkeF e ()

relT relF : Rel 1
relT = tt₁ , (topT ,ₘ kripkeT)
relF = tt₁ , (topF ,ₘ kripkeF)

-- one name on each side, paired with relation r
w : Rel 1 → World 1 1 1
w r = world (⟪ 0 , 0 , r ⟫ ∷ []) (wf-∷ fresh-[] wf-[])
  (bnd-∷ (s≤s z≤n) (s≤s z≤n) bnd-[])

same-truncation : ⌊ w relT ⌋ ≡ ⌊ w relF ⌋
same-truncation = refl

------------------------------------------------------------------------
-- The payload clause of ★ tells them apart
------------------------------------------------------------------------

-- 0 sealed at the name
V : Term 1
V = $ (κℕ 0) ↓ seal zero (‵ `ℕ)

sealedT : Sealed (w relT) zero zero V V
sealedT = up (relT , (∣ here ∣ ,
  (seal-view (‵ `ℕ) ($ (κℕ 0)) refl ,
   (seal-view (‵ `ℕ) ($ (κℕ 0)) refl , tt))))

onlyF : ∀ {r} {u : World 0 1 1} {A B M N}
  → PairIn (w relF) zero zero r → it (proj₂ r) u A B M N → ⊥ₚ
onlyF here q = q
onlyF (there ()) q

notSealedF : Sealed (w relF) zero zero V V → ⊥ₚ
notSealedF s with down s
... | r , (∣ p ∣ , (s₁ , (s₂ , q))) = onlyF p q

-- no relation of the truncated world is the payload clause
not-later : (L : World 0 1 1 → Prop)
  → (∀ r → Sealed (w r) zero zero V V → L ⌊ w r ⌋)
  → (∀ r → L ⌊ w r ⌋ → Sealed (w r) zero zero V V)
  → ⊥ₚ
not-later L to from = notSealedF (from relF (to relT sealedT))

------------------------------------------------------------------------
-- The example programs (notes/merged-relation.md, Section 3)
------------------------------------------------------------------------

X⇒X Y⇒★ : Ty 1
X⇒X = ＇ zero ⇒ ＇ zero
Y⇒★ = ＇ zero ⇒ ★

-- λy:★. y
idDyn : G.GTerm 0
idDyn = G.ƛ ★ ⇒ G.` 0

-- (λh:∀Y. Y ⇒ ★. h [★ ⇒ ★] idDyn) idDyn : ★, a value tagged by the
-- name that h's instantiation allocates
arg : G.GTerm 0
arg = (G.ƛ `∀ Y⇒★ ⇒ ((G.` 0 G.`[ ★ ⇒ ★ ]) G.·[ 0 ] idDyn))
  G.·[ 0 ] idDyn

-- (λf:∀X. X ⇒ X. (f [★]) arg) idDyn
leftᴳ : G.GTerm 0
leftᴳ = (G.ƛ `∀ X⇒X ⇒ ((G.` 0 G.`[ ★ ]) G.·[ 0 ] arg)) G.·[ 0 ] idDyn

-- (λf:★ ⇒ ★. f arg) idDyn
rightᴳ : G.GTerm 0
rightᴳ = (G.ƛ (★ ⇒ ★) ⇒ (G.` 0 G.·[ 0 ] arg)) G.·[ 0 ] idDyn

left-check : IsJust (type-check-expect 0 [] leftᴳ ★)
left-check = is-just

right-check : IsJust (type-check-expect 0 [] rightᴳ ★)
right-check = is-just

left-⊢ : 0 G.∣ [] ⊢ leftᴳ ⦂ ★
left-⊢ = fromJust (type-check-expect 0 [] leftᴳ ★) left-check

right-⊢ : 0 G.∣ [] ⊢ rightᴳ ⦂ ★
right-⊢ = fromJust (type-check-expect 0 [] rightᴳ ★) right-check

-- the run returns a value (does not blame)
returns : ∀ {M : Term 0} → EvalOutcome M → Bool
returns (returned r) = true
returns (blamed χs M↠blame) = false

left-returns : map returns (eval 100 (compileᴱ left-⊢)) ≡ just true
left-returns = refl

right-returns : map returns (eval 100 (compileᴱ right-⊢)) ≡ just true
right-returns = refl

-- the left allocates α and β, the right β′ only
left-allocs : map outcomeCtx (eval 100 (compileᴱ left-⊢)) ≡ just 2
left-allocs = refl

right-allocs : map outcomeCtx (eval 100 (compileᴱ right-⊢)) ≡ just 1
right-allocs = refl
