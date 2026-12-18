{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Pairs (res : Resizing) where

-- File Charter:
--   * The relations name pairs carry (notes/parametricity.md,
--     Section 5): a semantic relation `S` is stored as its restriction
--     to the stages below a world's (`restrictS`).  The binder and `ν̅`
--     store `RA ρ A`, `𝒱⟦A⟧ρ` as a semantic relation, which records the
--     seals' representation types.
--   * `Agree k r ρ R`: the stored relation r reads exactly `𝒱⟦R⟧ρ`, at
--     every future store and every stage below k, in both directions
--     (making a sealed pair, using one).  It holds of `RA ρ A`
--     (`Agree-RA`), and survives weakening (`Agree-wk`) and type
--     renaming (`Agree-ren`).
--   * A world's pairs are a partial bijection, so a name pair has one
--     relation (`pair-unique`) and a name has one partner (`partnerL`,
--     `partnerR`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (<-irrefl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; sym; trans)

open import Types
open import CastTerms
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Ren res using (Pt; at; Pt-wk; 𝒱-ren)

open Resizing.Resizing res

private
  variable
    Δ Δ′ k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- Semantic relations and stored relations
------------------------------------------------------------------------

-- a relation at every stage and world, given the seals' types
SemRel : Set₁
SemRel = (k : ℕ) → ∀ {m n} → World k m n → Ty m → Ty n
  → Term m → Term n → Prop

-- R is preserved by world extension
Kripke : SemRel → Prop₁
Kripke R = ∀ k {m n m′ n′} {w : World k m n} {w′ : World k m′ n′}
  (e : w′ ⊒ w) {T T′ V V′}
  → R k w T T′ V V′
  → R k w′ (wkTy (leL e) T) (wkTy (leR e) T′)
      (wkTm (leL e) V) (wkTm (leR e) V′)

restrictS : (S : SemRel) → Kripke S → (k : ℕ) → Rel k
restrictS S κ zero = tt₁
restrictS S κ (suc k) = restrictS S κ k , (S k ,ₘ κ k)

-- the representation types of A's variables, weakened
tyL : (p : m ≼ m′) (ρ : Interp Δ m n) → Ty Δ → Ty m′
tyL p ρ A = wkTy p (renameᵗ (σL ρ) A)

tyR : (q : n ≼ n′) (ρ : Interp Δ m n) → Ty Δ → Ty n′
tyR q ρ A = wkTy q (renameᵗ (σR ρ) A)

-- 𝒱⟦A⟧ρ, at the seals' types A
RA : (ρ : Interp Δ m n) (A : Ty Δ) → SemRel
RA {m = m} {n} ρ A k {m₁} {n₁} w T T′ V V′ =
  ∃ₚ[ p ∈ m ≼ m₁ ] ∃ₚ[ q ∈ n ≼ n₁ ]
    (T ≐ tyL p ρ A ∧ T′ ≐ tyR q ρ A ∧ 𝒱 k w (wkᴵ p q ρ) A V V′)

RA-kripke : (ρ : Interp Δ m n) (A : Ty Δ) → Kripke (RA ρ A)
RA-kripke ρ A k e (p , (q , (refl , (refl , h)))) =
  ≼-trans p (leL e) , (≼-trans q (leR e) ,
    (≡-≐ (wkTy-trans p (leL e) _) refl ,
      (≡-≐ (wkTy-trans q (leR e) _) refl ,
        𝒱-cong (wkᴵ-trans p (leL e) q (leR e) ρ) refl refl
          (mono𝒱 k e (wkᴵ p q ρ) A h))))

-- the relation the binder `να:=A` stores
storeA : (ρ : Interp Δ m n) (A : Ty Δ) (k : ℕ) → Rel k
storeA ρ A = restrictS (RA ρ A) (RA-kripke ρ A)

------------------------------------------------------------------------
-- Agreement of a stored relation with 𝒱⟦R⟧ρ
------------------------------------------------------------------------

record True₁ : Prop₁ where
  constructor tt₁ₚ

-- the top of a stored relation reads 𝒱⟦R⟧ρ, at the seals' types
AgreeTop : ∀ k → RelTop k → Interp Δ m n → Ty Δ → Prop₁
AgreeTop {m = m} {n = n} k t ρ R =
  ∀ {m₁ n₁} (w₁ : World k m₁ n₁) (p : m ≼ m₁) (q : n ≼ n₁) {U U′}
  → (𝒱 k w₁ (wkᴵ p q ρ) R U U′ → t w₁ (tyL p ρ R) (tyR q ρ R) U U′)
    ∧ (∀ {T T′} → t w₁ T T′ U U′
       → T ≐ tyL p ρ R ∧ T′ ≐ tyR q ρ R ∧ 𝒱 k w₁ (wkᴵ p q ρ) R U U′)

Agree : ∀ k → Rel k → Interp Δ m n → Ty Δ → Prop₁
Agree zero r ρ R = True₁
Agree (suc k) r ρ R = Agree k (proj₁ r) ρ R ∧ AgreeTop k (it (proj₂ r)) ρ R

Agree-RA : ∀ k (ρ : Interp Δ m n) (A : Ty Δ) → Agree k (storeA ρ A k) ρ A
Agree-RA zero ρ A = tt₁ₚ
Agree-RA (suc k) ρ A =
  Agree-RA k ρ A
  , (λ w₁ p q → (λ h → p , (q , (refl , (refl , h)))) , use p q)
  where
  use : ∀ {m₁ n₁} {w₁ : World k m₁ n₁} (p : _ ≼ m₁) (q : _ ≼ n₁)
    {U U′ T T′} → RA ρ A k w₁ T T′ U U′
    → T ≐ tyL p ρ A ∧ T′ ≐ tyR q ρ A ∧ 𝒱 k w₁ (wkᴵ p q ρ) A U U′
  use p q (p₁ , (q₁ , (e , (e′ , h))))
      with ≼-unique p₁ p | ≼-unique q₁ q
  use p q (p₁ , (q₁ , (e , (e′ , h)))) | refl | refl = e , (e′ , h)

-- the types of a weakened interpretation
tyL-wk : (p₀ : m ≼ m′) (q₀ : n ≼ n′) (ρ : Interp Δ m n) (R : Ty Δ)
  → renameᵗ (σL (wkᴵ p₀ q₀ ρ)) R ≡ wkTy p₀ (renameᵗ (σL ρ) R)
tyL-wk p₀ q₀ ρ R =
  trans (renameᵗ-cong R (σL-wk p₀ q₀ ρ))
    (sym (renameᵗ-comp (σL ρ) (wkFin p₀) R))

tyR-wk : (p₀ : m ≼ m′) (q₀ : n ≼ n′) (ρ : Interp Δ m n) (R : Ty Δ)
  → renameᵗ (σR (wkᴵ p₀ q₀ ρ)) R ≡ wkTy q₀ (renameᵗ (σR ρ) R)
tyR-wk p₀ q₀ ρ R =
  trans (renameᵗ-cong R (σR-wk p₀ q₀ ρ))
    (sym (renameᵗ-comp (σR ρ) (wkFin q₀) R))

module _ {m₁ n₁} {T₁ T₂ : Ty m₁} {T₁′ T₂′ : Ty n₁} where

  ≐-trans₂ : ∀ {T T′} → T ≐ T₁ → T′ ≐ T₁′ → T₁ ≡ T₂ → T₁′ ≡ T₂′
    → T ≐ T₂ ∧ T′ ≐ T₂′
  ≐-trans₂ refl refl refl refl = refl , refl

Agree-wk : ∀ k {r : Rel k} {ρ : Interp Δ m n} {R : Ty Δ}
  (p₀ : m ≼ m′) (q₀ : n ≼ n′)
  → Agree k r ρ R → Agree k r (wkᴵ p₀ q₀ ρ) R
Agree-wk zero p₀ q₀ a = tt₁ₚ
Agree-wk (suc k) {r} {ρ} {R} p₀ q₀ (a₀ , a) =
  Agree-wk k p₀ q₀ a₀
  , (λ w₁ p q →
       (λ h → subst₂ₚ (λ T T′ → it (proj₂ r) w₁ T T′ _ _)
                (sym (eL p)) (sym (eR q))
                (fst (a w₁ (≼-trans p₀ p) (≼-trans q₀ q))
                  (𝒱-cong (eρ p q) refl refl h)))
       , (λ ht → go p q (snd (a w₁ (≼-trans p₀ p) (≼-trans q₀ q)) ht)))
  where
  eL : ∀ {m₁} (p : _ ≼ m₁)
    → tyL p (wkᴵ p₀ q₀ ρ) R ≡ tyL (≼-trans p₀ p) ρ R
  eL p = trans (cong (wkTy p) (tyL-wk p₀ q₀ ρ R)) (wkTy-trans p₀ p _)
  eR : ∀ {n₁} (q : _ ≼ n₁)
    → tyR q (wkᴵ p₀ q₀ ρ) R ≡ tyR (≼-trans q₀ q) ρ R
  eR q = trans (cong (wkTy q) (tyR-wk p₀ q₀ ρ R)) (wkTy-trans q₀ q _)
  eρ : ∀ {m₁ n₁} (p : _ ≼ m₁) (q : _ ≼ n₁)
    → wkᴵ p q (wkᴵ p₀ q₀ ρ) ≡ wkᴵ (≼-trans p₀ p) (≼-trans q₀ q) ρ
  eρ p q = wkᴵ-trans p₀ p q₀ q ρ
  go : ∀ {m₁ n₁} {w₁ : World k m₁ n₁} (p : _ ≼ m₁) (q : _ ≼ n₁)
    {T T′ U U′}
    → T ≐ tyL (≼-trans p₀ p) ρ R ∧ T′ ≐ tyR (≼-trans q₀ q) ρ R
      ∧ 𝒱 k w₁ (wkᴵ (≼-trans p₀ p) (≼-trans q₀ q) ρ) R U U′
    → T ≐ tyL p (wkᴵ p₀ q₀ ρ) R ∧ T′ ≐ tyR q (wkᴵ p₀ q₀ ρ) R
      ∧ 𝒱 k w₁ (wkᴵ p q (wkᴵ p₀ q₀ ρ)) R U U′
  go p q (e , (e′ , h)) with ≐-trans₂ e e′ (sym (eL p)) (sym (eR q))
  go p q (e , (e′ , h)) | f , f′ =
    f , (f′ , 𝒱-cong (sym (eρ p q)) refl refl h)

Agree-ren : ∀ k {r : Rel k} (π : Δ ⇒ʳ Δ′) {ρ : Interp Δ m n}
  {ρ′ : Interp Δ′ m n} {R : Ty Δ}
  → Pt π ρ ρ′ → Agree k r ρ R → Agree k r ρ′ (renameᵗ π R)
Agree-ren zero π pt a = tt₁ₚ
Agree-ren (suc k) {r} π {ρ} {ρ′} {R} pt (a₀ , a) =
  Agree-ren k π pt a₀
  , (λ w₁ p q →
       (λ h → subst₂ₚ (λ T T′ → it (proj₂ r) w₁ T T′ _ _)
                (sym (cong (wkTy p) eL)) (sym (cong (wkTy q) eR))
                (fst (a w₁ p q)
                  (snd (𝒱-ren k π (Pt-wk π p q pt) R) h)))
       , (λ ht → go p q (snd (a w₁ p q) ht)))
  where
  eL : renameᵗ (σL ρ′) (renameᵗ π R) ≡ renameᵗ (σL ρ) R
  eL = trans (renameᵗ-comp π (σL ρ′) R)
    (renameᵗ-cong R (λ X → sym (cong proj₁ (at pt X))))
  eR : renameᵗ (σR ρ′) (renameᵗ π R) ≡ renameᵗ (σR ρ) R
  eR = trans (renameᵗ-comp π (σR ρ′) R)
    (renameᵗ-cong R (λ X → sym (cong proj₂ (at pt X))))
  go : ∀ {m₁ n₁} {w₁ : World k m₁ n₁} (p : _ ≼ m₁) (q : _ ≼ n₁)
    {T T′ U U′}
    → T ≐ tyL p ρ R ∧ T′ ≐ tyR q ρ R ∧ 𝒱 k w₁ (wkᴵ p q ρ) R U U′
    → T ≐ tyL p ρ′ (renameᵗ π R) ∧ T′ ≐ tyR q ρ′ (renameᵗ π R)
      ∧ 𝒱 k w₁ (wkᴵ p q ρ′) (renameᵗ π R) U U′
  go p q (e , (e′ , h))
      with ≐-trans₂ e e′ (sym (cong (wkTy p) eL)) (sym (cong (wkTy q) eR))
  go p q (e , (e′ , h)) | f , f′ =
    f , (f′ , fst (𝒱-ren k π (Pt-wk π p q pt) R) h)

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

fresh-memL : ∀ {E : Set₁} {ℓ ℓ′} {ps : List (Pair E)} {y}
  → Fresh ℓ ℓ′ ps → y ∈ₚ ps → ℓ ≡ ℓL y → ⊥ₚ
fresh-memL (fresh-∷ a b f) here eq = absurdₚ (a eq)
fresh-memL (fresh-∷ a b f) (there j) eq = fresh-memL f j eq

fresh-memR : ∀ {E : Set₁} {ℓ ℓ′} {ps : List (Pair E)} {y}
  → Fresh ℓ ℓ′ ps → y ∈ₚ ps → ℓ′ ≡ ℓR y → ⊥ₚ
fresh-memR (fresh-∷ a b f) here eq = absurdₚ (b eq)
fresh-memR (fresh-∷ a b f) (there j) eq = fresh-memR f j eq

wf-head : ∀ {E : Set₁} {p : Pair E} {ps}
  → WFPairs (p ∷ ps) → Fresh (ℓL p) (ℓR p) ps
wf-head (wf-∷ fr wf) = fr

wf-tail : ∀ {E : Set₁} {p : Pair E} {ps} → WFPairs (p ∷ ps) → WFPairs ps
wf-tail (wf-∷ fr wf) = wf

-- two pairs sharing a level on either side are the same pair
uniq : ∀ {E : Set₁} {ps : List (Pair E)} {x y}
  → WFPairs ps → x ∈ₚ ps → y ∈ₚ ps
  → (ℓL x ≡ ℓL y) ⊎ (ℓR x ≡ ℓR y) → x ≡ y
uniq wf here here s = refl
uniq wf here (there j) (inj₁ eq) = ⊥ₚ-elim (fresh-memL (wf-head wf) j eq)
uniq wf here (there j) (inj₂ eq) = ⊥ₚ-elim (fresh-memR (wf-head wf) j eq)
uniq wf (there i) here (inj₁ eq) =
  ⊥ₚ-elim (fresh-memL (wf-head wf) i (sym eq))
uniq wf (there i) here (inj₂ eq) =
  ⊥ₚ-elim (fresh-memR (wf-head wf) i (sym eq))
uniq wf (there i) (there j) s = uniq (wf-tail wf) i j s

pair-unique : ∀ {E} {w : WorldOf E m n} {α α′ r r′}
  → PairIn w α α′ r → PairIn w α α′ r′ → r ≡ r′
pair-unique {w = w} i j = cong rel (uniq (wf w) i j (inj₁ refl))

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
