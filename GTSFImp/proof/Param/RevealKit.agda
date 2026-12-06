{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.RevealKit (res : Resizing) where

-- File Charter:
--   * The interface of the one-sided reveal lemma
--     (notes/parametricity.md, Section 6) at the revealed position:
--     the relation there reads sealed values before the reveal, their
--     payloads after it.  `KitL` abstracts over how: a name pair of the
--     world (for `Λ`), or a name allocated by the left side alone (for
--     the closure lemma), `kitSL`.
--   * `VarRel`: the value relation at a variable, entry-wise, all
--     stages (`𝒱-var`); unsealing and sealing at every stage from the
--     kit's top-stage facts (`unsealV`, `sealV`); identity wrappers at a
--     variable (`VarRel-wrapL`, `VarRel-wrapR`).
--   * `SealedL`: values sealed at a left name, payloads related by R one
--     stage down; it is Kripke (`SealedL-kripke`).

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Vec using (lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst)

open import Types
open import Conversion using (seal)
open import CastTerms
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Pairs res using (lvl-inj)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ m₀ : ℕ

------------------------------------------------------------------------
-- The relation at a variable
------------------------------------------------------------------------

-- the top stage of a variable's relation (nothing at stage 0)
top : (k : ℕ) → World k m n → Entry m n → Term m → Term n → Prop
top zero w E V V′ = ⊤ₚ
top (suc k) w E V V′ = var k w E V V′

VarRel : (k : ℕ) → World k m n → Entry m n → Term m → Term n → Prop
VarRel zero w E V V′ = ⊤ₚ
VarRel (suc k) w E V V′ = VarRel k ⌊ w ⌋ E V V′ ∧ var k w E V V′

𝒱-var : ∀ k {w : World k m n} (ρ : Interp Δ m n) X {V V′}
  → 𝒱 k w ρ (＇ X) V V′ ≡ VarRel k w (lookup ρ X) V V′
𝒱-var zero ρ X = refl
𝒱-var (suc k) {w} ρ X {V} {V′} =
  cong (λ P → P ∧ var k w (lookup ρ X) V V′) (𝒱-var k ρ X)

toVar : ∀ k {w : World k m n} (ρ : Interp Δ m n) X {V V′}
  → 𝒱 k w ρ (＇ X) V V′ → VarRel k w (lookup ρ X) V V′
toVar k ρ X h = substₚ (λ P → P) (𝒱-var k ρ X) h

fromVar : ∀ k {w : World k m n} (ρ : Interp Δ m n) X {V V′}
  → VarRel k w (lookup ρ X) V V′ → 𝒱 k w ρ (＇ X) V V′
fromVar k ρ X h = substₚ (λ P → P) (sym (𝒱-var k ρ X)) h

VarRel-top : ∀ k {w : World k m n} {E V V′}
  → VarRel k w E V V′ → top k w E V V′
VarRel-top zero h = tt
VarRel-top (suc k) (h₀ , h) = h

VarRel-wrapL : ∀ k {w : World k m n} (E : Entry m n) {V W V′}
  → IdStep (entryL E) V W → VarRel k w E V V′ → VarRel k w E W V′
VarRel-wrapL zero E st h = tt
VarRel-wrapL (suc k) (sem T T′ R κ) st (h₀ , h) =
  VarRel-wrapL k (sem T T′ R κ) st h₀ , wrapL st h

VarRel-wrapR : ∀ k {w : World k m n} (E : Entry m n) {V V′ W′}
  → IdStep (entryR E) V′ W′ → VarRel k w E V V′ → VarRel k w E V W′
VarRel-wrapR zero E st h = tt
VarRel-wrapR (suc k) (sem T T′ R κ) st (h₀ , h) =
  VarRel-wrapR k (sem T T′ R κ) st h₀ , wrapR st h

------------------------------------------------------------------------
-- The kit
------------------------------------------------------------------------

-- Sp k w α T EI EO: at stage k in world w, the entry EI reads values
-- sealed at α, the entry EO their payloads, of type T
record KitL : Set₂ where
  field
    Sp : ∀ k {m n} → World k m n → Fin m → Ty m → Entry m n → Entry m n
      → Set₁
    sp-down : ∀ {k m n} {w : World (suc k) m n} {α T EI EO}
      → Sp (suc k) w α T EI EO → Sp k ⌊ w ⌋ α T EI EO
    sp-wk : ∀ {k m n m′ n′} {w : World k m n} {w′ : World k m′ n′}
      (e : w′ ⊒ w) {α T EI EO}
      → Sp k w α T EI EO
      → Sp k w′ (wkFin (leL e) α) (wkTy (leL e) T)
          (wkEntry (leL e) (leR e) EI) (wkEntry (leL e) (leR e) EO)
    sp-unseal : ∀ {k m n} {w : World (suc k) m n} {α T EI EO V V′}
      → Sp (suc k) w α T EI EO → var k w EI V V′
      → ∃ₚ[ U ∈ Term m ] (V ≐ U ↓ seal α T ∧ top k ⌊ w ⌋ EO U V′)
    sp-seal : ∀ {k m n} {w : World (suc k) m n} {α T EI EO W W′}
      → Sp (suc k) w α T EI EO → top k ⌊ w ⌋ EO W W′
      → var k w EI (W ↓ seal α T) W′

open KitL public

module _ (K : KitL) where

  unsealV : ∀ k {w : World (suc k) m n} {α T EI EO V V′}
    → Sp K (suc k) w α T EI EO → VarRel (suc k) w EI V V′
    → ∃ₚ[ U ∈ Term m ] (V ≐ U ↓ seal α T ∧ VarRel k ⌊ w ⌋ EO U V′)
  unsealV zero sp (h₀ , h) with sp-unseal K sp h
  unsealV zero sp (h₀ , h) | U , (eq , t) = U , (eq , tt)
  unsealV (suc k) sp (h₀ , h) with sp-unseal K sp h
                                   | unsealV k (sp-down K sp) h₀
  unsealV (suc k) sp (h₀ , h) | U , (refl , t) | U₁ , (refl , l) =
    U , (refl , (l , t))

  sealV : ∀ k {w : World k m n} {α T EI EO W W′}
    → Sp K k w α T EI EO → VarRel k w EO W W′
    → VarRel k w EI (W ↓ seal α T) W′
  sealV zero sp h = tt
  sealV (suc k) sp (h₀ , h) =
    sealV k (sp-down K sp) h₀ , sp-seal K sp (VarRel-top k h₀)

------------------------------------------------------------------------
-- A name of the left side alone
------------------------------------------------------------------------

-- the payload relation one stage down (nothing at stage 0)
topS : SemRel → (k : ℕ) → World k m n → Ty m → Ty n → Term m → Term n
  → Prop
topS R zero w T S′ U V′ = ⊤ₚ
topS R (suc k) w T S′ U V′ = Close T S′ (R (suc k) w T S′) U V′

-- sealed at the left name of level ℓ, at the type T₀ weakened
SealedL : ℕ → Ty m₀ → SemRel → SemRel
SealedL ℓ T₀ R zero w A S′ V V′ = ⊤ₚ
SealedL {m₀} ℓ T₀ R (suc k) {m} {n} w A S′ V V′ =
  ∃ₚ[ β ∈ Fin m ] ∃ₚ[ p ∈ m₀ ≼ m ] ∃ₚ[ U ∈ Term m ]
    (lvl m β ≐ ℓ ∧ A ≐ ＇ β ∧ V ≐ U ↓ seal β (wkTy p T₀)
     ∧ topS R k ⌊ w ⌋ (wkTy p T₀) S′ U V′)

≡→≐ : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → x ≐ y
≡→≐ refl = refl

topS-wk : ∀ {R : SemRel} → Kripke R → ∀ k {w : World k m n}
  {w′ : World k m′ n′} (e : w′ ⊒ w) {T S′ U V′}
  → topS R k w T S′ U V′
  → topS R k w′ (wkTy (leL e) T) (wkTy (leR e) S′) (wkTm (leL e) U)
      (wkTm (leR e) V′)
topS-wk κ zero e h = tt
topS-wk κ (suc k) e h = Close-wk e κ h

topS-ty : ∀ {R : SemRel} k {w : World k m n} {T T₁ S′ U V′}
  → T ≡ T₁ → topS R k w T S′ U V′ → topS R k w T₁ S′ U V′
topS-ty k refl h = h

SealedL-kripke : ∀ ℓ (T₀ : Ty m₀) {R : SemRel} → Kripke R
  → Kripke (SealedL ℓ T₀ R)
SealedL-kripke ℓ T₀ κ zero e h = tt
SealedL-kripke ℓ T₀ κ (suc k) e
    (β , (p , (U , (l , (refl , (refl , t)))))) =
  wkFin (leL e) β , (≼-trans p (leL e) , (wkTm (leL e) U ,
    (≡-≐ (lvl-wk (leL e) β) l , (refl ,
      (≡→≐ (cong (λ X → wkTm (leL e) U ↓ seal (wkFin (leL e) β) X)
        (wkTy-trans p (leL e) T₀)) ,
       topS-ty k (wkTy-trans p (leL e) T₀) (topS-wk κ k ⌊ e ⌋ᵉ t))))))


-- the entries of a left name β, created at type T₀ with relation R
record SpSL (k : ℕ) {m n : ℕ} (w : World k m n) (β : Fin m) (T : Ty m)
    (EI EO : Entry m n) : Set₁ where
  constructor spsl
  field
    {m₀′} : ℕ
    T₀ : Ty m₀′
    p : m₀′ ≼ m
    R : SemRel
    κR : Kripke R
    S′ : Ty n
    eqT : T ≡ wkTy p T₀
    eqI : EI ≡ sem (＇ β) S′ (SealedL (lvl m β) T₀ R)
                (SealedL-kripke (lvl m β) T₀ κR)
    eqO : EO ≡ sem T S′ R κR

topS-wrapR : ∀ {R : SemRel} k {w : World k m n} {T S′ U V₀′ V′}
  → IdStep S′ V₀′ V′ → topS R k w T S′ U V₀′ → topS R k w T S′ U V′
topS-wrapR zero st h = tt
topS-wrapR (suc k) st h = wrapR st h

top-topS : ∀ {R : SemRel} {κ : Kripke R} k {w : World k m n}
  {T S′ U V′}
  → topS R k w T S′ U V′ → top k w (sem T S′ R κ) U V′
top-topS zero h = tt
top-topS (suc k) h = h

topS-top : ∀ {R : SemRel} {κ : Kripke R} k {w : World k m n}
  {T S′ U V′}
  → top k w (sem T S′ R κ) U V′ → topS R k w T S′ U V′
topS-top zero h = tt
topS-top (suc k) h = h

unsealSL : ∀ {k} {w : World (suc k) m n} {β : Fin m} (T₀ : Ty m₀)
  (p : m₀ ≼ m) {R : SemRel} {S′ : Ty n} {V V′}
  → Close (＇ β) S′ (SealedL (lvl m β) T₀ R (suc k) w (＇ β) S′) V V′
  → ∃ₚ[ U ∈ Term m ] (V ≐ U ↓ seal β (wkTy p T₀)
      ∧ topS R k ⌊ w ⌋ (wkTy p T₀) S′ U V′)
unsealSL {k = k} T₀ p (base (β , (p₁ , (U , (l , (refl , (refl , t)))))))
  with ≼-unique p₁ p
unsealSL {k = k} T₀ p (base (β , (p₁ , (U , (l , (refl , (refl , t)))))))
  | refl = U , (refl , t)
unsealSL {k = k} T₀ p (wrapL (id-↦ () rc rd) h)
unsealSL {k = k} T₀ p (wrapL (id-∀ () rc) h)
unsealSL {k = k} T₀ p (wrapL (id-↦↑ () c d) h)
unsealSL {k = k} T₀ p (wrapL (id-∀↑ () c) h)
unsealSL {k = k} T₀ p (wrapL (id-↦↓ () c d) h)
unsealSL {k = k} T₀ p (wrapL (id-∀↓ () c) h)
unsealSL {k = k} T₀ p (wrapR st h) with unsealSL T₀ p h
unsealSL {k = k} T₀ p (wrapR st h) | U , (eq , t) =
  U , (eq , topS-wrapR k st t)

kitSL : KitL
kitSL = record
  { Sp = SpSL
  ; sp-down = λ s → spsl (SpSL.T₀ s) (SpSL.p s) (SpSL.R s) (SpSL.κR s)
      (SpSL.S′ s) (SpSL.eqT s) (SpSL.eqI s) (SpSL.eqO s)
  ; sp-wk = wk
  ; sp-unseal = unseal
  ; sp-seal = sealS
  }
  where
  wk : ∀ {k m n m′ n′} {w : World k m n} {w′ : World k m′ n′}
    (e : w′ ⊒ w) {α T EI EO}
    → SpSL k w α T EI EO
    → SpSL k w′ (wkFin (leL e) α) (wkTy (leL e) T)
        (wkEntry (leL e) (leR e) EI) (wkEntry (leL e) (leR e) EO)
  wk {m′ = m′} e {α} (spsl T₀ p R κR S′ refl refl refl) =
    spsl T₀ (≼-trans p (leL e)) R κR (wkTy (leR e) S′)
      (wkTy-trans p (leL e) T₀)
      (cong (λ ℓ → sem (＇ wkFin (leL e) α) (wkTy (leR e) S′)
                     (SealedL ℓ T₀ R) (SealedL-kripke ℓ T₀ κR))
        (sym (lvl-wk (leL e) α)))
      refl

  unseal : ∀ {k m n} {w : World (suc k) m n} {α T EI EO V V′}
    → SpSL (suc k) w α T EI EO → var k w EI V V′
    → ∃ₚ[ U ∈ Term m ] (V ≐ U ↓ seal α T ∧ top k ⌊ w ⌋ EO U V′)
  unseal {k = k} (spsl T₀ p R κR S′ refl refl refl) h
    with unsealSL T₀ p h
  unseal {k = k} (spsl T₀ p R κR S′ refl refl refl) h
    | U , (eq , t) = U , (eq , top-topS k t)

  sealS : ∀ {k m n} {w : World (suc k) m n} {α T EI EO W W′}
    → SpSL (suc k) w α T EI EO → top k ⌊ w ⌋ EO W W′
    → var k w EI (W ↓ seal α T) W′
  sealS {k = k} {α = α} {W = W} (spsl T₀ p R κR S′ refl refl refl) t =
    base (α , (p , (W , (refl , (refl , (refl , topS-top k t))))))
