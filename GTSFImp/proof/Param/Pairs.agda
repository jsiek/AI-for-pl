{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Pairs (res : Resizing) where

-- File Charter:
--   * The relation a name pair carries (notes/parametricity.md,
--     Section 6): a semantic relation `S` is stored as its restriction
--     to the stages below a world's (`restrictS`).  A pair created at
--     representation types `T₀`, `T₀′` with relation `R` stores
--     `PairRel T₀ T₀′ R`: the seals' types are those types, weakened,
--     and from stage 1 on (`topS`)
--     and the payloads are related by `R` up to identity wrappers.
--   * A world's pairs are a partial bijection, so a name pair has one
--     relation (`pair-unique`) and a name has one partner
--     (`partnerL`, `partnerR`); reading (`Sealed-use`) and making
--     (`Sealed-make`) sealed pairs.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n; <-irrefl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; sym; trans)

open import Types
open import Conversion using (seal)
open import CastTerms
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res

open Resizing.Resizing res

private
  variable
    k m n m₀ n₀ : ℕ

------------------------------------------------------------------------
-- Stored relations
------------------------------------------------------------------------

restrictS : (S : SemRel) → Kripke S → (k : ℕ) → Rel k
restrictS S κ zero = tt₁
restrictS S κ (suc k) = restrictS S κ k , (S k ,ₘ κ k)

-- a payload relation as stored: nothing at stage 0, where it is never
-- read (unsealing is a step), so sealing at stage 1 needs nothing
topS : SemRel → (k : ℕ) → World k m n → Ty m → Ty n → Term m → Term n
  → Prop
topS R zero w T S′ U V′ = ⊤ₚ
topS R (suc k) w T S′ U V′ = Close T S′ (R (suc k) w T S′) U V′

topS-wk : ∀ {R : SemRel} → Kripke R → ∀ k {m′ n′} {w : World k m n}
  {w′ : World k m′ n′} (e : w′ ⊒ w) {T S′ U V′}
  → topS R k w T S′ U V′
  → topS R k w′ (wkTy (leL e) T) (wkTy (leR e) S′) (wkTm (leL e) U)
      (wkTm (leR e) V′)
topS-wk κ zero e h = tt
topS-wk κ (suc k) e h = Close-wk e κ h

topS-ty : ∀ {R : SemRel} k {w : World k m n} {T T₁ S′ U V′}
  → T ≡ T₁ → topS R k w T S′ U V′ → topS R k w T₁ S′ U V′
topS-ty k refl h = h

PairRel : Ty m₀ → Ty n₀ → SemRel → SemRel
PairRel {m₀} {n₀} T₀ T₀′ R k {m} {n} w T T′ U U′ =
  ∃ₚ[ p ∈ m₀ ≼ m ] ∃ₚ[ q ∈ n₀ ≼ n ]
    (T ≐ wkTy p T₀ ∧ T′ ≐ wkTy q T₀′ ∧ topS R k w T T′ U U′)

≡-≐′ : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → x ≐ y
≡-≐′ refl = refl

PairRel-kripke : (T₀ : Ty m₀) (T₀′ : Ty n₀) {R : SemRel} → Kripke R
  → Kripke (PairRel T₀ T₀′ R)
PairRel-kripke T₀ T₀′ κR k e (p , (q , (refl , (refl , c)))) =
  ≼-trans p (leL e) , (≼-trans q (leR e) ,
    (≡-≐′ (wkTy-trans p (leL e) T₀) ,
      (≡-≐′ (wkTy-trans q (leR e) T₀′) , topS-wk κR k e c)))

------------------------------------------------------------------------
-- Pairs in a world
------------------------------------------------------------------------

∈ₚ-map : ∀ {E F : Set₁} (f : E → F) {x : Pair E} {ps}
  → x ∈ₚ ps → mapPair f x ∈ₚ map (mapPair f) ps
∈ₚ-map f here = here
∈ₚ-map f (there i) = there (∈ₚ-map f i)

PairIn-⌊⌋ : ∀ {w : World (suc k) m n} {α α′ r}
  → PairIn w α α′ r → PairIn ⌊ w ⌋ α α′ (proj₁ r)
PairIn-⌊⌋ i = ∈ₚ-map proj₁ i

fresh-mem : ∀ {E : Set₁} {ℓ ℓ′} {ps : List (Pair E)} {y}
  → Fresh ℓ ℓ′ ps → y ∈ₚ ps → (ℓ ≢ ℓL y) × (ℓ′ ≢ ℓR y)
fresh-mem (fresh-∷ a b f) here = a , b
fresh-mem (fresh-∷ a b f) (there j) = fresh-mem f j

-- two pairs sharing a level on either side are the same pair
uniq : ∀ {E : Set₁} {ps : List (Pair E)} {x y}
  → WFPairs ps → x ∈ₚ ps → y ∈ₚ ps
  → (ℓL x ≡ ℓL y) ⊎ (ℓR x ≡ ℓR y) → x ≡ y
uniq wf here here s = refl
uniq (wf-∷ fr wf) here (there j) (inj₁ eq) =
  ⊥-elim (proj₁ (fresh-mem fr j) eq)
uniq (wf-∷ fr wf) here (there j) (inj₂ eq) =
  ⊥-elim (proj₂ (fresh-mem fr j) eq)
uniq (wf-∷ fr wf) (there i) here (inj₁ eq) =
  ⊥-elim (proj₁ (fresh-mem fr i) (sym eq))
uniq (wf-∷ fr wf) (there i) here (inj₂ eq) =
  ⊥-elim (proj₂ (fresh-mem fr i) (sym eq))
uniq (wf-∷ fr wf) (there i) (there j) s = uniq wf i j s

pair-unique : ∀ {E} {w : WorldOf E m n} {α α′ r r′}
  → PairIn w α α′ r → PairIn w α α′ r′ → r ≡ r′
pair-unique {w = w} i j = cong rel (uniq (wf w) i j (inj₁ refl))

lvl< : ∀ {m} (γ : Fin m) → lvl m γ < m
lvl< {suc m} zero = ≤-refl
lvl< {suc m} (suc γ) = m≤n⇒m≤1+n (lvl< γ)

lvl≢ : ∀ {m} (γ : Fin m) → lvl m γ ≢ m
lvl≢ γ eq = <-irrefl eq (lvl< γ)

lvl-inj : ∀ {m} (α β : Fin m) → lvl m α ≡ lvl m β → α ≡ β
lvl-inj {suc m} zero zero eq = refl
lvl-inj {suc m} zero (suc β) eq = ⊥-elim (lvl≢ β (sym eq))
lvl-inj {suc m} (suc α) zero eq = ⊥-elim (lvl≢ α eq)
lvl-inj {suc m} (suc α) (suc β) eq = cong suc (lvl-inj α β eq)

-- a name has at most one partner
partnerL : ∀ {E} {w : WorldOf E m n} {α β′ γ′ r r′}
  → PairIn w α β′ r → PairIn w α γ′ r′ → β′ ≡ γ′
partnerL {n = n} {w = w} {β′ = β′} {γ′} i j =
  lvl-inj β′ γ′ (cong ℓR (uniq (wf w) i j (inj₁ refl)))

partnerR : ∀ {E} {w : WorldOf E m n} {β γ α′ r r′}
  → PairIn w β α′ r → PairIn w γ α′ r′ → β ≡ γ
partnerR {m = m} {w = w} {β = β} {γ} i j =
  lvl-inj β γ (cong ℓL (uniq (wf w) i j (inj₂ refl)))

------------------------------------------------------------------------
-- Reading and making sealed pairs
------------------------------------------------------------------------

substₚ′ : ∀ {ℓ ℓ′} {A : Set ℓ} (P : A → Prop ℓ′) {x y : A}
  → x ≡ y → P x → P y
substₚ′ P refl p = p

Sealed-use : ∀ {w : World (suc k) m n} {α α′} {S : SemRel} {κ : Kripke S}
  {V V′}
  → PairIn w α α′ (restrictS S κ (suc k))
  → Sealed w α α′ V V′
  → ∃ₚ[ s ∈ SealAt α V ] ∃ₚ[ s′ ∈ SealAt α′ V′ ]
      S k ⌊ w ⌋ (T s) (T s′) (U s) (U s′)
Sealed-use {k = k} {w = w} {α} {α′} {S} {κ} {V} {V′} pin h = go (down h)
  where
  go : ∃ₚ[ r ∈ Rel (suc k) ] (∥ PairIn w α α′ r ∥
        ∧ ∃ₚ[ s ∈ SealAt α V ] ∃ₚ[ s′ ∈ SealAt α′ V′ ]
            it (proj₂ r) ⌊ w ⌋ (T s) (T s′) (U s) (U s′))
    → ∃ₚ[ s ∈ SealAt α V ] ∃ₚ[ s′ ∈ SealAt α′ V′ ]
        S k ⌊ w ⌋ (T s) (T s′) (U s) (U s′)
  go (r , (∣ pin′ ∣ , (s , (s′ , rel)))) =
    s , (s′ , substₚ′ (λ r₀ → it (proj₂ r₀) ⌊ w ⌋ (T s) (T s′) (U s) (U s′))
                (pair-unique {w = w} pin′ pin) rel)

Sealed-make : ∀ {w : World (suc k) m n} {α α′} {S : SemRel}
  {κ : Kripke S} {T₀ T₀′ U U′}
  → PairIn w α α′ (restrictS S κ (suc k))
  → S k ⌊ w ⌋ T₀ T₀′ U U′
  → Sealed w α α′ (U ↓ seal α T₀) (U′ ↓ seal α′ T₀′)
Sealed-make {k = k} {S = S} {κ} {T₀} {T₀′} {U} {U′} pin rel =
  up (restrictS S κ (suc k) , (∣ pin ∣ ,
    (seal-view T₀ U refl , (seal-view T₀′ U′ refl , rel))))
