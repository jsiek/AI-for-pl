{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Bound (res : Resizing) where

-- File Charter:
--   * Runtime stores for the parametricity relation
--     (notes/merged-relation.md, Sections 16 and 17).  A name bound in
--     the term's store, `Σ ∋ X ⦂ R`, is paired in the world with a
--     relation that reads sealed payloads as `𝒱` at R and is made from
--     `𝒱` at R (`BoundAt`); `Bound` asks this of every bound name.
--   * `Bound` is preserved by world extension, truncation and the
--     binder of a `Λ` or a `∀` conversion (`Bound-wk`, `Bound-⌊⌋`,
--     `Bound-lift`); a store of lifts binds nothing (`Bound-lifts`).
--   * The natural world `natW Σ k` pairs every name of the store with
--     itself, a bound name with `PairRel` of its binding read by `RA`
--     (`natW-bound`, `natW-paired`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe as Maybe
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (_≟_)
open import Data.Vec using (Vec; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import TyStore
open import Consistency using (_↪ᵗ_; keep; id↪ᵗ; toRenameᵗ)
open import CastTerms using (Term; Value)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Pairs res
open import proof.Param.Compat res using (nameE; ρᴺ; ρᴺ-↑; Paired)
open import proof.Param.Comp res using (RA; RA-kripke; fromClose)
open import proof.Param.Ren res using (mkPt; 𝒱-ren)
open import proof.Param.CompatTyAbs res using (ρᴺ-keep)
open import proof.Param.RevealSyntax res using (subst-wkL; subst-wkR)
open import proof.Param.DiagWorld res using (diagW; diagPairs;
  diag-paired; diag-in)
open import proof.LR.Semantic using (liftsᵗ)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst using (toRename-id-eq)

open Resizing.Resizing res

private
  variable
    Δ Θ k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- A bound name's pair
------------------------------------------------------------------------

≐-≡ : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≐ y → y ≡ z → x ≐ z
≐-≡ h refl = h

-- the pair (α, α′) carries a relation S that reads sealed payloads as
-- 𝒱 at R under ρ (`use`, from stage 1 on) and is made from it (`make`)
record BoundAt {k m n Δ} (w : World k m n) (ρ : Interp Δ m n)
    (α : Fin m) (α′ : Fin n) (R : Ty Δ) : Set₁ where
  constructor bound
  field
    S : SemRel
    κS : Kripke S
    pin : PairIn w α α′ (restrictS S κS k)
    use : ∀ j {m′ n′} (w′ : World (suc j) m′ n′) (p : m ≼ m′)
      (q : n ≼ n′) {T T′ U U′} → S (suc j) w′ T T′ U U′
      → (T ≐ wkTy p (substᵗ (σL ρ) R) ∧ T′ ≐ wkTy q (substᵗ (σR ρ) R))
        ∧ ((∥ Value U ∥ ∧ ∥ Value U′ ∥)
           ∧ 𝒱 (suc j) w′ (wkᴵ p q ρ) R U U′)
    make : ∀ j {m′ n′} (w′ : World j m′ n′) (p : m ≼ m′) (q : n ≼ n′)
      {U U′} → Value U → Value U′ → 𝒱 j w′ (wkᴵ p q ρ) R U U′
      → S j w′ (wkTy p (substᵗ (σL ρ) R)) (wkTy q (substᵗ (σR ρ) R)) U U′

open BoundAt public

BoundAt-cast : ∀ {w : World k m n} {ρ ρ′ : Interp Δ m n} {α β α′ β′ R}
  → ρ ≡ ρ′ → α ≡ β → α′ ≡ β′ → BoundAt w ρ α α′ R → BoundAt w ρ′ β β′ R
BoundAt-cast refl refl refl b = b

BoundAt-wk : ∀ {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
  {ρ : Interp Δ m n} {α α′ R}
  → BoundAt w ρ α α′ R
  → BoundAt w′ (ρ ↑ᴵ e) (wkFin (leL e) α) (wkFin (leR e) α′) R
BoundAt-wk e {ρ} {R = R} b =
  bound (S b) (κS b) (PairIn-wk e (pin b)) use′ make′
  where
  pe = leL e
  qe = leR e
  eqL : ∀ {m″} (p : _ ≼ m″)
    → wkTy (≼-trans pe p) (substᵗ (σL ρ) R)
      ≡ wkTy p (substᵗ (σL (ρ ↑ᴵ e)) R)
  eqL p = trans (sym (wkTy-trans pe p _))
    (cong (wkTy p) (sym (subst-wkL pe qe ρ R)))
  eqR : ∀ {n″} (q : _ ≼ n″)
    → wkTy (≼-trans qe q) (substᵗ (σR ρ) R)
      ≡ wkTy q (substᵗ (σR (ρ ↑ᴵ e)) R)
  eqR q = trans (sym (wkTy-trans qe q _))
    (cong (wkTy q) (sym (subst-wkR pe qe ρ R)))
  eqρ : ∀ {m″ n″} (p : _ ≼ m″) (q : _ ≼ n″)
    → wkᴵ (≼-trans pe p) (≼-trans qe q) ρ ≡ wkᴵ p q (ρ ↑ᴵ e)
  eqρ p q = sym (wkᴵ-trans pe p qe q ρ)
  use′ : ∀ j {m″ n″} (w″ : World (suc j) m″ n″) (p : _ ≼ m″)
    (q : _ ≼ n″) {T T′ U U′} → S b (suc j) w″ T T′ U U′
    → (T ≐ wkTy p (substᵗ (σL (ρ ↑ᴵ e)) R)
       ∧ T′ ≐ wkTy q (substᵗ (σR (ρ ↑ᴵ e)) R))
      ∧ ((∥ Value U ∥ ∧ ∥ Value U′ ∥)
         ∧ 𝒱 (suc j) w″ (wkᴵ p q (ρ ↑ᴵ e)) R U U′)
  use′ j w″ p q s =
    (≐-≡ (fst (fst h)) (eqL p) , ≐-≡ (snd (fst h)) (eqR q))
    , (fst (snd h) , 𝒱-cong (eqρ p q) refl refl (snd (snd h)))
    where
    h = use b j w″ (≼-trans pe p) (≼-trans qe q) s
  make′ : ∀ j {m″ n″} (w″ : World j m″ n″) (p : _ ≼ m″) (q : _ ≼ n″)
    {U U′} → Value U → Value U′ → 𝒱 j w″ (wkᴵ p q (ρ ↑ᴵ e)) R U U′
    → S b j w″ (wkTy p (substᵗ (σL (ρ ↑ᴵ e)) R))
        (wkTy q (substᵗ (σR (ρ ↑ᴵ e)) R)) U U′
  make′ j w″ p q u u′ h =
    subst₂ₚ (λ T T′ → S b j w″ T T′ _ _) (eqL p) (eqR q)
      (make b j w″ (≼-trans pe p) (≼-trans qe q) u u′
        (𝒱-cong (sym (eqρ p q)) refl refl h))

BoundAt-⌊⌋ : ∀ {w : World (suc k) m n} {ρ : Interp Δ m n} {α α′ R}
  → BoundAt w ρ α α′ R → BoundAt ⌊ w ⌋ ρ α α′ R
BoundAt-⌊⌋ {w = w} b =
  bound (S b) (κS b) (PairIn-⌊⌋ {w = w} (pin b)) (use b) (make b)

-- under one more type variable: the binding is shifted
BoundAt-ext : ∀ {w : World k m n} {ρ : Interp Δ m n} {α α′ R}
  (E : Entry m n) → BoundAt w ρ α α′ R → BoundAt w (E ∷ ρ) α α′ (⇑ᵗ R)
BoundAt-ext {ρ = ρ} {R = R} E b = bound (S b) (κS b) (pin b) use′ make′
  where
  sL : substᵗ (σL (E ∷ ρ)) (⇑ᵗ R) ≡ substᵗ (σL ρ) R
  sL = trans (substᵗ-rename (σL (E ∷ ρ)) suc R) (substᵗ-cong R λ X → refl)
  sR : substᵗ (σR (E ∷ ρ)) (⇑ᵗ R) ≡ substᵗ (σR ρ) R
  sR = trans (substᵗ-rename (σR (E ∷ ρ)) suc R) (substᵗ-cong R λ X → refl)
  use′ : ∀ j {m″ n″} (w″ : World (suc j) m″ n″) (p : _ ≼ m″)
    (q : _ ≼ n″) {T T′ U U′} → S b (suc j) w″ T T′ U U′
    → (T ≐ wkTy p (substᵗ (σL (E ∷ ρ)) (⇑ᵗ R))
       ∧ T′ ≐ wkTy q (substᵗ (σR (E ∷ ρ)) (⇑ᵗ R)))
      ∧ ((∥ Value U ∥ ∧ ∥ Value U′ ∥)
         ∧ 𝒱 (suc j) w″ (wkᴵ p q (E ∷ ρ)) (⇑ᵗ R) U U′)
  use′ j w″ p q s =
    (≐-≡ (fst (fst h)) (cong (wkTy p) (sym sL))
     , ≐-≡ (snd (fst h)) (cong (wkTy q) (sym sR)))
    , (fst (snd h)
       , fst (𝒱-ren (suc j) suc (mkPt (λ X → refl)) R) (snd (snd h)))
    where
    h = use b j w″ p q s
  make′ : ∀ j {m″ n″} (w″ : World j m″ n″) (p : _ ≼ m″) (q : _ ≼ n″)
    {U U′} → Value U → Value U′
    → 𝒱 j w″ (wkᴵ p q (E ∷ ρ)) (⇑ᵗ R) U U′
    → S b j w″ (wkTy p (substᵗ (σL (E ∷ ρ)) (⇑ᵗ R)))
        (wkTy q (substᵗ (σR (E ∷ ρ)) (⇑ᵗ R))) U U′
  make′ j w″ p q u u′ h =
    subst₂ₚ (λ T T′ → S b j w″ T T′ _ _) (cong (wkTy p) (sym sL))
      (cong (wkTy q) (sym sR))
      (make b j w″ p q u u′
        (snd (𝒱-ren j suc (mkPt (λ X → refl)) R) h))

------------------------------------------------------------------------
-- Every bound name of the store
------------------------------------------------------------------------

Bound : ∀ {k m n Δ} → World k m n → Δ ↪ᵗ m → Δ ↪ᵗ n → TyStore Δ → Set₁
Bound w ηL ηR Σ = ∀ {X R} → Σ ∋ X ⦂ R
  → BoundAt w (ρᴺ ηL ηR) (toRenameᵗ ηL X) (toRenameᵗ ηR X) R

Bound-wk : ∀ {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
  {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n} {Σ : TyStore Δ}
  → Bound w ηL ηR Σ
  → Bound w′ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR) Σ
Bound-wk e {ηL} {ηR} bd {X} x =
  BoundAt-cast (ρᴺ-↑ e ηL ηR) (sym (toRenameᵗ-∘ (emb (leL e)) ηL X))
    (sym (toRenameᵗ-∘ (emb (leR e)) ηR X)) (BoundAt-wk e (bd x))

Bound-⌊⌋ : ∀ {w : World (suc k) m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
  {Σ : TyStore Δ} → Bound w ηL ηR Σ → Bound ⌊ w ⌋ ηL ηR Σ
Bound-⌊⌋ bd x = BoundAt-⌊⌋ (bd x)

wkFin-1 : (p : m ≼ suc m) (X : Fin m) → wkFin p X ≡ suc X
wkFin-1 p X rewrite ≼-unique p (≼-step ≼-refl) = cong suc (toRename-id-eq X)

-- under the binder of a Λ or a ∀ conversion, after both allocations
Bound-lift : ∀ {w : World k m n} {w₂ : World k (suc m) (suc n)}
  (e : w₂ ⊒ w) {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n} {Σ : TyStore Δ}
  → Bound w ηL ηR Σ → Bound w₂ (keep ηL) (keep ηR) (store-lift Σ)
Bound-lift e {ηL} {ηR} bd (S-lift∋ {X = Y} x refl) =
  BoundAt-cast eqρ (wkFin-1 (leL e) (toRenameᵗ ηL Y))
    (wkFin-1 (leR e) (toRenameᵗ ηR Y))
    (BoundAt-ext (nameE zero zero) (BoundAt-wk e (bd x)))
  where
  eqρ : nameE zero zero ∷ (ρᴺ ηL ηR ↑ᴵ e) ≡ ρᴺ (keep ηL) (keep ηR)
  eqρ = trans
    (cong (nameE zero zero ∷_)
      (wkᴵ-≡ (leL e) (≼-step ≼-refl) (leR e) (≼-step ≼-refl) _))
    (sym (ρᴺ-keep ηL ηR))

-- a store of lifts binds nothing
lifts∌ : ∀ Θ {X R} → liftsᵗ Θ ∋ X ⦂ R → ⊥
lifts∌ zero ()
lifts∌ (suc Θ) (S-lift∋ x eq) = lifts∌ Θ x

Bound-lifts : ∀ {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
  → Bound w ηL ηR (liftsᵗ Δ)
Bound-lifts {Δ = Δ} x = ⊥-elim (lifts∌ Δ x)

------------------------------------------------------------------------
-- The natural world of a store
------------------------------------------------------------------------

-- the binding of a name, if the name is bound
bindingOf : TyStore Θ → Fin Θ → Maybe (Ty Θ)
bindingOf (store-lift Σ) zero = nothing
bindingOf (store-lift Σ) (suc X) = Maybe.map ⇑ᵗ (bindingOf Σ X)
bindingOf (store-bind Σ A) zero = just (⇑ᵗ A)
bindingOf (store-bind Σ A) (suc X) = Maybe.map ⇑ᵗ (bindingOf Σ X)

bindingOf-∋ : ∀ {Σ : TyStore Θ} {X R} → Σ ∋ X ⦂ R
  → bindingOf Σ X ≡ just R
bindingOf-∋ (Z∋ refl) = refl
bindingOf-∋ (S-lift∋ x refl) = cong (Maybe.map ⇑ᵗ) (bindingOf-∋ x)
bindingOf-∋ (S-bind∋ x refl) = cong (Maybe.map ⇑ᵗ) (bindingOf-∋ x)

-- the name at a level
ofLvl : (Θ : ℕ) → ℕ → Maybe (Fin Θ)
ofLvl zero ℓ = nothing
ofLvl (suc Θ) ℓ with ℓ ≟ Θ
ofLvl (suc Θ) ℓ | yes eq = just zero
ofLvl (suc Θ) ℓ | no ne = Maybe.map suc (ofLvl Θ ℓ)

ofLvl-lvl : ∀ Θ (X : Fin Θ) → ofLvl Θ (lvl Θ X) ≡ just X
ofLvl-lvl (suc Θ) zero with Θ ≟ Θ
ofLvl-lvl (suc Θ) zero | yes eq = refl
ofLvl-lvl (suc Θ) zero | no ne = ⊥-elim (ne refl)
ofLvl-lvl (suc Θ) (suc X) with lvl Θ X ≟ Θ
ofLvl-lvl (suc Θ) (suc X) | yes eq = ⊥-elim (lvl≢ X eq)
ofLvl-lvl (suc Θ) (suc X) | no ne = cong (Maybe.map suc) (ofLvl-lvl Θ X)

bindingAt : TyStore Θ → Maybe (Fin Θ) → Maybe (Ty Θ)
bindingAt Σ (just X) = bindingOf Σ X
bindingAt Σ nothing = nothing

-- a bound name's relation: sealed at the binding, payloads 𝒱 at it
natS : Interp Θ m n → Maybe (Ty Θ) → SemRel
natS ρ (just R) = PairRel (substᵗ (σL ρ) R) (substᵗ (σR ρ) R) (RA ρ R)
natS ρ nothing k w T T′ U U′ = ⊤ₚ

natK : (ρ : Interp Θ m n) (b : Maybe (Ty Θ)) → Kripke (natS ρ b)
natK ρ (just R) = PairRel-kripke _ _ (RA-kripke ρ R)
natK ρ nothing k e h = tt

-- every name paired with itself
ρΘ : Interp Θ Θ Θ
ρΘ = ρᴺ id↪ᵗ id↪ᵗ

natRel : (k : ℕ) → Maybe (Ty Θ) → Rel k
natRel k b = restrictS (natS ρΘ b) (natK ρΘ b) k

natW : TyStore Θ → (k : ℕ) → World k Θ Θ
natW {Θ} Σ k = diagW (λ ℓ → natRel k (bindingAt Σ (ofLvl Θ ℓ))) Θ

natW-paired : (Σ : TyStore Θ) (k : ℕ) → Paired (natW Σ k) id↪ᵗ id↪ᵗ
natW-paired {Θ} Σ k =
  diag-paired (λ ℓ → natRel k (bindingAt Σ (ofLvl Θ ℓ))) id↪ᵗ

natW-bound : (Σ : TyStore Θ) (k : ℕ) → Bound (natW Σ k) id↪ᵗ id↪ᵗ Σ
natW-bound {Θ} Σ k {X} {R} x =
  BoundAt-cast refl (sym (toRename-id-eq X)) (sym (toRename-id-eq X)) b
  where
  S₀ = natS {Θ} ρΘ (just R)
  eqb : bindingAt Σ (ofLvl Θ (lvl Θ X)) ≡ just R
  eqb = trans (cong (bindingAt Σ) (ofLvl-lvl Θ X)) (bindingOf-∋ x)
  pin₀ : PairIn (natW Σ k) X X (restrictS S₀ (natK ρΘ (just R)) k)
  pin₀ = subst (λ b₀ → ⟪ lvl Θ X , lvl Θ X , natRel k b₀ ⟫
                         ∈ₚ diagPairs (λ ℓ → natRel k
                              (bindingAt Σ (ofLvl Θ ℓ))) Θ)
           eqb (diag-in _ Θ (lvl< X))
  use₀ : ∀ j {m′ n′} (w′ : World (suc j) m′ n′) (p : Θ ≼ m′)
    (q : Θ ≼ n′) {T T′ U U′} → S₀ (suc j) w′ T T′ U U′
    → (T ≐ wkTy p (substᵗ (σL ρΘ) R) ∧ T′ ≐ wkTy q (substᵗ (σR ρΘ) R))
      ∧ ((∥ Value U ∥ ∧ ∥ Value U′ ∥)
         ∧ 𝒱 (suc j) w′ (wkᴵ p q ρΘ) R U U′)
  use₀ j w′ p q (p₁ , (q₁ , (refl , (refl , c)))) =
    (≡-≐ (cong (λ z → wkTy z _) (≼-unique p₁ p)) refl
     , ≡-≐ (cong (λ z → wkTy z _) (≼-unique q₁ q)) refl)
    , (fst h , 𝒱-cong (wkᴵ-≡ p₁ p q₁ q ρΘ) refl refl (snd h))
    where
    h = fromClose j ρΘ R p₁ q₁ c
  make₀ : ∀ j {m′ n′} (w′ : World j m′ n′) (p : Θ ≼ m′) (q : Θ ≼ n′)
    {U U′} → Value U → Value U′ → 𝒱 j w′ (wkᴵ p q ρΘ) R U U′
    → S₀ j w′ (wkTy p (substᵗ (σL ρΘ) R)) (wkTy q (substᵗ (σR ρΘ) R))
        U U′
  make₀ zero w′ p q u u′ h = p , (q , (refl , (refl , tt)))
  make₀ (suc j) w′ p q u u′ h =
    p , (q , (refl , (refl ,
      base (p , (q , (refl , (refl , (∣ u ∣ , (∣ u′ ∣ , h)))))))))
  b : BoundAt (natW Σ k) ρΘ X X R
  b = bound S₀ (natK ρΘ (just R)) pin₀ use₀ make₀
