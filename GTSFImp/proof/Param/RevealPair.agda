{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.RevealPair (res : Resizing) where

-- File Charter:
--   * The two-sided reveal and conceal of a name pair, for `Λ` and the
--     casts that allocate on both sides (notes/parametricity.md,
--     Section 6): a name pair (α, α′) of the world, created at the types
--     T₀, T₀′ with relation R, read by `nameE α α′`, is revealed to
--     `sem T T′ R` by the left lemma with the pair kit `kitP` (to the
--     middle entry `MidE`, payload on the left, still sealed on the
--     right), then by the right lemma with `kitSR`.
--   * `rev2ℰ`, `conc2ℰ`: the variable at position 0, every other
--     position's types free of α, α′.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)

open import Types
open import Conversion
open import CastTerms hiding (subst)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Pairs res
open import proof.Param.Compat res using (nameE; nameE-wk)
open import proof.Param.RevealSyntax res
open import proof.Param.RevealKit res
open import proof.Param.Reveal res using (revLℰ; concLℰ; cv; mc)
open import proof.Param.RevealR res
open import proof.LR.ConvSyntax using (⟪_⟫↑; ⟪_⟫↓; ↑-pk; ↓-pk)

open Resizing.Resizing res

private
  variable
    Δ k m n m₀ n₀ : ℕ

------------------------------------------------------------------------
-- The pair kit
------------------------------------------------------------------------

-- the left payload, the right still sealed at α′
MidE : (T : Ty m) (α′ : Fin n) (T₀′ : Ty n₀) (R : SemRel) → Kripke R
  → Entry m n
MidE {n = n} T α′ T₀′ R κ =
  sem T (＇ α′) (SealedR (lvl n α′) T₀′ R)
    (SealedR-kripke (lvl n α′) T₀′ κ)

record SpP (k : ℕ) {m n : ℕ} (w : World k m n) (α : Fin m) (T : Ty m)
    (EI EO : Entry m n) : Set₁ where
  constructor spp
  field
    {m₀′ n₀′} : ℕ
    α′ : Fin n
    T₀ : Ty m₀′
    T₀′ : Ty n₀′
    p : m₀′ ≼ m
    q : n₀′ ≼ n
    R : SemRel
    κR : Kripke R
    eqT : T ≡ wkTy p T₀
    eqI : EI ≡ nameE α α′
    eqO : EO ≡ MidE T α′ T₀′ R κR
    pin : PairIn w α α′
      (restrictS (PairRel T₀ T₀′ R) (PairRel-kripke T₀ T₀′ κR) k)

mkTop : ∀ k {w : World k m n} {α′ : Fin n} {T₀′ : Ty n₀} (q : n₀ ≼ n)
  {R : SemRel} {κ : Kripke R} {T U U′}
  → topS R k w T (wkTy q T₀′) U U′
  → top k w (MidE T α′ T₀′ R κ) U (U′ ↓ seal α′ (wkTy q T₀′))
mkTop zero q t = tt
mkTop (suc k) {α′ = α′} q {U′ = U′} t =
  base (α′ , (q , (U′ , (refl , (refl , (refl , t))))))

getTop : ∀ k {w : World k m n} {α′ : Fin n} {T₀′ : Ty n₀} (q : n₀ ≼ n)
  {R : SemRel} {κ : Kripke R} {T U U′}
  → top k w (MidE T α′ T₀′ R κ) U (U′ ↓ seal α′ (wkTy q T₀′))
  → topS R k w T (wkTy q T₀′) U U′
getTop zero q t = tt
getTop (suc k) {w} {T₀′ = T₀′} q {R} t
  with unsealSR {k = k} {w = w} T₀′ q {R = R} t
getTop (suc k) {w} {T₀′ = T₀′} q {R} t | U′ , (refl , c) = c

kitP : KitL
kitP = record
  { Sp = SpP
  ; sp-down = downP
  ; sp-wk = wk
  ; sp-unseal = unsealK
  ; sp-seal = sealK
  }
  where
  downP : ∀ {k m n} {w : World (suc k) m n} {α T EI EO}
    → SpP (suc k) w α T EI EO → SpP k ⌊ w ⌋ α T EI EO
  downP {w = w} (spp α′ T₀ T₀′ p q R κR eqT eqI eqO pin) =
    spp α′ T₀ T₀′ p q R κR eqT eqI eqO (PairIn-⌊⌋ {w = w} pin)

  wk : ∀ {k m n m′ n′} {w : World k m n} {w′ : World k m′ n′}
    (e : w′ ⊒ w) {α T EI EO}
    → SpP k w α T EI EO
    → SpP k w′ (wkFin (leL e) α) (wkTy (leL e) T)
        (wkEntry (leL e) (leR e) EI) (wkEntry (leL e) (leR e) EO)
  wk e {α} (spp α′ T₀ T₀′ p q R κR refl refl refl pin) =
    spp (wkFin (leR e) α′) T₀ T₀′ (≼-trans p (leL e))
      (≼-trans q (leR e)) R κR (wkTy-trans p (leL e) T₀)
      (nameE-wk (leL e) (leR e) α α′)
      (cong (λ ℓ → sem (wkTy (leL e) (wkTy p T₀)) (＇ wkFin (leR e) α′)
                     (SealedR ℓ T₀′ R) (SealedR-kripke ℓ T₀′ κR))
        (sym (lvl-wk (leR e) α′)))
      (PairIn-wk e pin)

  unsealK : ∀ {k m n} {w : World (suc k) m n} {α T EI EO V V′}
    → SpP (suc k) w α T EI EO → var k w EI V V′
    → ∃ₚ[ U ∈ Term m ] (V ≐ U ↓ seal α T ∧ top k ⌊ w ⌋ EO U V′)
  unsealK {k = k} {w = w} {α} (spp α′ T₀ T₀′ p q R κR refl refl refl pin)
      h with Close-var h
  unsealK {k = k} {w = w} {α} (spp α′ T₀ T₀′ p q R κR refl refl refl pin)
      h | α , (α′ , (l , (l′ , (refl , (refl , sd)))))
    with Sealed-use {S = PairRel T₀ T₀′ R}
      {κ = PairRel-kripke T₀ T₀′ κR} pin sd
  unsealK {k = k} {w = w} {α} (spp α′ T₀ T₀′ p q R κR refl refl refl pin)
      h | α , (α′ , (l , (l′ , (refl , (refl , sd)))))
    | seal-view _ U refl , (seal-view _ U′ refl ,
        (p₁ , (q₁ , (refl , (refl , t))))) with ≼-unique p₁ p
  unsealK {k = k} {w = w} {α} (spp α′ T₀ T₀′ p q R κR refl refl refl pin)
      h | α , (α′ , (l , (l′ , (refl , (refl , sd)))))
    | seal-view _ U refl , (seal-view _ U′ refl ,
        (p₁ , (q₁ , (refl , (refl , t))))) | refl =
    U , (refl , mkTop k {α′ = α′} {T₀′ = T₀′} q₁ {R = R} {κ = κR} t)

  sealK : ∀ {k m n} {w : World (suc k) m n} {α T EI EO W W′}
    → SpP (suc k) w α T EI EO → var k w EO W W′ → top k ⌊ w ⌋ EO W W′
    → var k w EI (W ↓ seal α T) W′
  sealK {k = k} {w = w} {α = α} {W = W}
      (spp α′ T₀ T₀′ p q R κR refl refl refl pin) h t
    with unsealSR {k = k} {w = w} T₀′ q {R = R} h
  sealK {k = k} {w = w} {α = α} {W = W}
      (spp α′ T₀ T₀′ p q R κR refl refl refl pin) h t
    | U′ , (refl , c) =
    base (α , (α′ , (refl , (refl , (refl , (refl ,
      Sealed-make {S = PairRel T₀ T₀′ R} {κ = PairRel-kripke T₀ T₀′ κR}
        pin (p , (q , (refl , (refl ,
          getTop k {T₀′ = T₀′} q {R = R} {κ = κR} t))))))))))

------------------------------------------------------------------------
-- The two-sided reveal and conceal at position 0
------------------------------------------------------------------------

module _ {k m n} {w : World k m n} (ρ : Interp Δ m n) {α : Fin m}
  {α′ : Fin n} {T₀ : Ty m₀} {T₀′ : Ty n₀} (p : m₀ ≼ m) (q : n₀ ≼ n)
  {R : SemRel} (κ : Kripke R)
  (pin : PairIn w α α′
    (restrictS (PairRel T₀ T₀′ R) (PairRel-kripke T₀ T₀′ κ) k))
  (fT : α ∉ᵗ wkTy p T₀) (fT′ : α′ ∉ᵗ wkTy q T₀′)
  (fL : ∀ X → α ∉ᵗ σL ρ X) (fR : ∀ X → α′ ∉ᵗ σR ρ X)
  where

  private
    TL = wkTy p T₀
    TR = wkTy q T₀′
    EM = MidE TL α′ T₀′ R κ
    EO = sem TL TR R κ

    sL : SetupL (nameE α α′ ∷ ρ) (EM ∷ ρ) zero α TL
    sL = record
      { atI = refl ; atO = refl ; sameR = sR ; other = oth
      ; freshT = fT ; fresh = fr }
      where
      sR : ∀ X → σR (nameE α α′ ∷ ρ) X ≡ σR (EM ∷ ρ) X
      sR zero = refl
      sR (suc X) = refl
      oth : ∀ X → X ≢ zero → lookup (nameE α α′ ∷ ρ) X ≡ lookup (EM ∷ ρ) X
      oth zero ne = ⊥-elim (ne refl)
      oth (suc X) ne = refl
      fr : ∀ X → X ≢ zero → α ∉ᵗ σL (nameE α α′ ∷ ρ) X
      fr zero ne = ⊥-elim (ne refl)
      fr (suc X) ne = fL X

    sR′ : SetupR (EM ∷ ρ) (EO ∷ ρ) zero α′ TR
    sR′ = record
      { atI = refl ; atO = refl ; sameL = sL′ ; other = oth
      ; freshT = fT′ ; fresh = fr }
      where
      sL′ : ∀ X → σL (EM ∷ ρ) X ≡ σL (EO ∷ ρ) X
      sL′ zero = refl
      sL′ (suc X) = refl
      oth : ∀ X → X ≢ zero → lookup (EM ∷ ρ) X ≡ lookup (EO ∷ ρ) X
      oth zero ne = ⊥-elim (ne refl)
      oth (suc X) ne = refl
      fr : ∀ X → X ≢ zero → α′ ∉ᵗ σR (EM ∷ ρ) X
      fr zero ne = ⊥-elim (ne refl)
      fr (suc X) ne = fR X

    spL : SpP k w α TL (nameE α α′) EM
    spL = spp α′ T₀ T₀′ p q R κ refl refl refl pin

    spR : SpSR k w α′ TR EM EO
    spR = spsr T₀′ q R κ TL refl refl refl

    -- the middle's right types are the name pair's
    σR-mid : ∀ (B : Ty (suc Δ))
      → substᵗ (σR (EM ∷ ρ)) B ≡ substᵗ (σR (nameE α α′ ∷ ρ)) B
    σR-mid B = substᵗ-cong B pt
      where
      pt : ∀ X → σR (EM ∷ ρ) X ≡ σR (nameE α α′ ∷ ρ) X
      pt zero = refl
      pt (suc X) = refl

  rev2ℰ : (B : Ty (suc Δ)) {M : Term m} {M′ : Term n}
    → ℰ k w (nameE α α′ ∷ ρ) B M M′
    → ℰ k w (EO ∷ ρ) B
        (M ↑ 〖 α , TL ↑ substᵗ (σL (nameE α α′ ∷ ρ)) B 〗)
        (M′ ↑ 〖 α′ , TR ↑ substᵗ (σR (nameE α α′ ∷ ρ)) B 〗)
  rev2ℰ B h =
    ℰ-cong refl refl
      (↑-pk (cong (λ S → ⟪ 〖 α′ , TR ↑ S 〗 ⟫↑) (σR-mid B)))
      (revRℰ kitSR k sR′ spR B (revLℰ kitP k sL spL B h))

  conc2ℰ : (B : Ty (suc Δ)) {M : Term m} {M′ : Term n}
    → ℰ k w (EO ∷ ρ) B M M′
    → ℰ k w (nameE α α′ ∷ ρ) B
        (M ↓ makeConceal α TL (substᵗ (σL (nameE α α′ ∷ ρ)) B))
        (M′ ↓ makeConceal α′ TR (substᵗ (σR (nameE α α′ ∷ ρ)) B))
  conc2ℰ B h =
    ℰ-cong refl refl
      (↓-pk (cong (λ S → ⟪ makeConceal α′ TR S ⟫↓) (σR-mid B)))
      (concLℰ kitP k sL spL B (concRℰ kitSR k sR′ spR B h))
