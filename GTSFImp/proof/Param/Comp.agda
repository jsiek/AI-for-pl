{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Comp (res : Resizing) where

-- File Charter:
--   * Compositionality of the parametricity relation
--     (notes/parametricity.md, Sections 6 and 8): reading the bound
--     variable of B semantically, as `sem (σL ρ A) (σR ρ A) (RA ρ A)`,
--     relates the same values as reading B [ A ] under ρ.
--   * `RA ρ A` is `𝒱⟦A⟧ρ` as a semantic relation: it records the
--     representation types and that the terms are values, and reads the
--     relation under ρ weakened to the current stores.  The closure
--     lemma (`wrapL𝒱`, `wrapR𝒱`) shows that `Close` adds nothing to it.
--   * General form: a substitution σ is sound from ρ′ to ρ (`SubstOK`)
--     if it agrees on the variables' types and relations, in every
--     weakening; then `𝒱` and `ℰ` at B under ρ′ are `𝒱` and `ℰ` at
--     `substᵗ σ B` under ρ (`𝒱-subst`, `ℰ-subst`).

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans)

open import Types
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Compat res using (∥wk-value∥)
open import proof.Param.RevealSyntax res using (σL-wk; σR-wk; subst-wkL;
  subst-wkR)
open import proof.Param.Reveal res using (𝒱-lookup; 𝒱-base; 𝒱-★)
open import proof.Param.Ren res using (_⇔_; mkPt; 𝒱-ren; ValE)
open import proof.Param.Closure res using (wrapL𝒱; IdStep-ty)
open import proof.Param.ClosureR res using (wrapR𝒱)
open import proof.LR.SubstLemma using (substᵗ-∘)

open Resizing.Resizing res

private
  variable
    Δ Δ′ m n m′ n′ : ℕ

------------------------------------------------------------------------
-- Sound substitutions
------------------------------------------------------------------------

⇔-trans : ∀ {P Q S : Prop} → (P ⇔ Q) → (Q ⇔ S) → (P ⇔ S)
⇔-trans a b = (λ x → fst b (fst a x)) , (λ x → snd a (snd b x))

⇔-cong : ∀ {k m₁ n₁} {w : World k m₁ n₁} {ρ₁ ρ₂ : Interp Δ m₁ n₁}
  {ρ₃ ρ₄ : Interp Δ′ m₁ n₁} {A B V V′}
  → ρ₁ ≡ ρ₂ → ρ₃ ≡ ρ₄
  → (𝒱 k w ρ₁ A V V′ ⇔ 𝒱 k w ρ₃ B V V′)
  → (𝒱 k w ρ₂ A V V′ ⇔ 𝒱 k w ρ₄ B V V′)
⇔-cong refl refl h = h

-- σ sends ρ′'s variables to types that ρ reads alike
record SubstOK (σ : Δ′ ⇒ˢ Δ) (ρ′ : Interp Δ′ m n) (ρ : Interp Δ m n)
    : Set₁ where
  field
    okL : ∀ X → σL ρ′ X ≡ substᵗ (σL ρ) (σ X)
    okR : ∀ X → σR ρ′ X ≡ substᵗ (σR ρ) (σ X)
    okV : ∀ X k {m₁ n₁} (p : m ≼ m₁) (q : n ≼ n₁) (w : World k m₁ n₁)
      {V V′} → Value V → Value V′
      → 𝒱 k w (wkᴵ p q ρ′) (＇ X) V V′ ⇔ 𝒱 k w (wkᴵ p q ρ) (σ X) V V′

open SubstOK public

OK-wk : ∀ {σ : Δ′ ⇒ˢ Δ} {ρ′ : Interp Δ′ m n} {ρ : Interp Δ m n}
  (p : m ≼ m′) (q : n ≼ n′)
  → SubstOK σ ρ′ ρ → SubstOK σ (wkᴵ p q ρ′) (wkᴵ p q ρ)
OK-wk {σ = σ} {ρ′} {ρ} p q ok = record
  { okL = λ X → trans (σL-wk p q ρ′ X)
      (trans (cong (wkTy p) (okL ok X)) (sym (subst-wkL p q ρ (σ X))))
  ; okR = λ X → trans (σR-wk p q ρ′ X)
      (trans (cong (wkTy q) (okR ok X)) (sym (subst-wkR p q ρ (σ X))))
  ; okV = λ X k p′ q′ w v v′ →
      ⇔-cong (sym (wkᴵ-trans p p′ q q′ ρ′)) (sym (wkᴵ-trans p p′ q q′ ρ))
        (okV ok X k (≼-trans p p′) (≼-trans q q′) w v v′)
  }

OK-ext : ∀ {σ : Δ′ ⇒ˢ Δ} {ρ′ : Interp Δ′ m n} {ρ : Interp Δ m n}
  (E : Entry m n) → SubstOK σ ρ′ ρ → SubstOK (extsᵗ σ) (E ∷ ρ′) (E ∷ ρ)
OK-ext {σ = σ} {ρ′} {ρ} E ok = record { okL = eL ; okR = eR ; okV = eV }
  where
  eL : ∀ X → σL (E ∷ ρ′) X ≡ substᵗ (σL (E ∷ ρ)) (extsᵗ σ X)
  eL zero = refl
  eL (suc X) =
    trans (okL ok X)
      (sym (trans (substᵗ-rename (σL (E ∷ ρ)) suc (σ X))
        (substᵗ-cong (σ X) (λ Y → refl))))
  eR : ∀ X → σR (E ∷ ρ′) X ≡ substᵗ (σR (E ∷ ρ)) (extsᵗ σ X)
  eR zero = refl
  eR (suc X) =
    trans (okR ok X)
      (sym (trans (substᵗ-rename (σR (E ∷ ρ)) suc (σ X))
        (substᵗ-cong (σ X) (λ Y → refl))))
  eV : ∀ X k {m₁ n₁} (p : _ ≼ m₁) (q : _ ≼ n₁) (w : World k m₁ n₁)
    {V V′} → Value V → Value V′
    → 𝒱 k w (wkᴵ p q (E ∷ ρ′)) (＇ X) V V′
      ⇔ 𝒱 k w (wkᴵ p q (E ∷ ρ)) (extsᵗ σ X) V V′
  eV zero k p q w v v′ =
    𝒱-lookup k _ _ zero zero refl , 𝒱-lookup k _ _ zero zero refl
  eV (suc X) k p q w v v′ =
    ⇔-trans
      (𝒱-lookup k _ _ (suc X) X refl , 𝒱-lookup k _ _ X (suc X) refl)
      (⇔-trans (okV ok X k p q w v v′)
        (𝒱-ren k suc (mkPt (λ Y → refl)) (σ X)))

OK-step : ∀ {m₁} {σ : Δ′ ⇒ˢ Δ} {ρ′ : Interp Δ′ m n} {ρ : Interp Δ m n}
  (χ : StoreChange m m₁)
  → SubstOK σ ρ′ ρ → SubstOK σ (stepᴵ χ ρ′) (stepᴵ χ ρ)
OK-step keep ok = ok
OK-step (bind A) ok = OK-wk (≼-step ≼-refl) ≼-refl ok

-- the ∀ clause's annotations
annOK : ∀ {σ : Δ′ ⇒ˢ Δ} {ρ′ : Interp Δ′ m n} {ρ : Interp Δ m n}
  → SubstOK σ ρ′ ρ → (B : Ty (suc Δ′))
  → substᵗ (extsᵗ (σL ρ′)) B
    ≡ substᵗ (extsᵗ (σL ρ)) (substᵗ (extsᵗ σ) B)
annOK {σ = σ} {ρ′} {ρ} eq B =
  sym (trans (substᵗ-∘ (extsᵗ (σL ρ)) (extsᵗ σ) B) (substᵗ-cong B pt))
  where
  pt : ∀ X → substᵗ (extsᵗ (σL ρ)) (extsᵗ σ X) ≡ extsᵗ (σL ρ′) X
  pt zero = refl
  pt (suc X) = trans (substᵗ-shift (σL ρ) (σ X)) (cong ⇑ᵗ (sym (okL eq X)))

annOKR : ∀ {σ : Δ′ ⇒ˢ Δ} {ρ′ : Interp Δ′ m n} {ρ : Interp Δ m n}
  → SubstOK σ ρ′ ρ → (B : Ty (suc Δ′))
  → substᵗ (extsᵗ (σR ρ′)) B
    ≡ substᵗ (extsᵗ (σR ρ)) (substᵗ (extsᵗ σ) B)
annOKR {σ = σ} {ρ′} {ρ} eq B =
  sym (trans (substᵗ-∘ (extsᵗ (σR ρ)) (extsᵗ σ) B) (substᵗ-cong B pt))
  where
  pt : ∀ X → substᵗ (extsᵗ (σR ρ)) (extsᵗ σ X) ≡ extsᵗ (σR ρ′) X
  pt zero = refl
  pt (suc X) = trans (substᵗ-shift (σR ρ) (σ X)) (cong ⇑ᵗ (sym (okR eq X)))

------------------------------------------------------------------------
-- The substitution lemma
------------------------------------------------------------------------

mutual
  𝒱-subst : ∀ k {m n} {w : World k m n} {σ : Δ′ ⇒ˢ Δ}
    {ρ′ : Interp Δ′ m n} {ρ : Interp Δ m n} → SubstOK σ ρ′ ρ
    → (B : Ty Δ′) → ∀ {V V′} → Value V → Value V′
    → 𝒱 k w ρ′ B V V′ ⇔ 𝒱 k w ρ (substᵗ σ B) V V′
  𝒱-subst zero ok B v v′ = (λ h → tt) , (λ h → tt)
  𝒱-subst (suc k) {σ = σ} {ρ′} {ρ} ok (＇ X) v v′ =
    ⇔-cong {A = ＇ X} {B = σ X} (wkᴵ-refl ρ′) (wkᴵ-refl ρ)
      (okV ok X (suc k) ≼-refl ≼-refl _ v v′)
  𝒱-subst (suc k) ok (‵ ι) v v′ = 𝒱-base (suc k) ι , 𝒱-base (suc k) ι
  𝒱-subst (suc k) ok ★ v v′ = 𝒱-★ (suc k) , 𝒱-★ (suc k)
  𝒱-subst (suc k) {σ = σ} {ρ′} {ρ} ok (A ⇒ B) v v′ =
    (λ h → fst (𝒱-subst k ok (A ⇒ B) v v′) (fst h)
      , up (λ {_} {_} w′ e W W′ u u′ hW →
          fst (ℰ-subst (suc k) (OK-wk (leL e) (leR e) ok) B)
            (down (snd h) w′ e W W′ u u′
              (snd (𝒱-subst (suc k) (OK-wk (leL e) (leR e) ok) A u u′)
                hW))))
    , (λ h → snd (𝒱-subst k ok (A ⇒ B) v v′) (fst h)
      , up (λ {_} {_} w′ e W W′ u u′ hW →
          snd (ℰ-subst (suc k) (OK-wk (leL e) (leR e) ok) B)
            (down (snd h) w′ e W W′ u u′
              (fst (𝒱-subst (suc k) (OK-wk (leL e) (leR e) ok) A u u′)
                hW))))
  𝒱-subst (suc k) {σ = σ} {ρ′} {ρ} ok (`∀ B) {V} {V′} v v′ =
    (λ h → fst (𝒱-subst k ok (`∀ B) v v′) (fst h)
      , up (λ {_} {_} w′ e T T′ R κ →
          ℰ-cong refl
            (cong (λ C → wkTm (leL e) V ⦂∀ C [ T ])
              (annOK (OK-wk (leL e) (leR e) ok) B))
            (cong (λ C → wkTm (leR e) V′ ⦂∀ C [ T′ ])
              (annOKR (OK-wk (leL e) (leR e) ok) B))
            (fst (ℰ-subst (suc k)
                   (OK-ext (sem T T′ R κ) (OK-wk (leL e) (leR e) ok)) B)
              (down (snd h) w′ e T T′ R κ))))
    , (λ h → snd (𝒱-subst k ok (`∀ B) v v′) (fst h)
      , up (λ {_} {_} w′ e T T′ R κ →
          snd (ℰ-subst (suc k)
                 (OK-ext (sem T T′ R κ) (OK-wk (leL e) (leR e) ok)) B)
            (ℰ-cong refl
              (cong (λ C → wkTm (leL e) V ⦂∀ C [ T ])
                (sym (annOK (OK-wk (leL e) (leR e) ok) B)))
              (cong (λ C → wkTm (leR e) V′ ⦂∀ C [ T′ ])
                (sym (annOKR (OK-wk (leL e) (leR e) ok) B)))
              (down (snd h) w′ e T T′ R κ))))

  ℰ-subst : ∀ k {m n} {w : World k m n} {σ : Δ′ ⇒ˢ Δ}
    {ρ′ : Interp Δ′ m n} {ρ : Interp Δ m n} → SubstOK σ ρ′ ρ
    → (B : Ty Δ′) → ∀ {M M′}
    → ℰ k w ρ′ B M M′ ⇔ ℰ k w ρ (substᵗ σ B) M M′
  ℰ-subst zero ok B = (λ h → tt) , (λ h → tt)
  ℰ-subst (suc k) {w = w} {σ} {ρ′} {ρ} ok B {M} {M′} =
    (λ h → (λ v → up (valF v (down (fst h v))))
      , fst (snd h)
      , (λ χ M₁ s →
          fst (ℰ-subst k (OK-step χ ok) B) (snd (snd h) χ M₁ s)))
    , (λ h → (λ v → up (valB v (down (fst h v))))
      , fst (snd h)
      , (λ χ M₁ s →
          snd (ℰ-subst k (OK-step χ ok) B) (snd (snd h) χ M₁ s)))
    where
    valF : Value M → ValE k w ρ′ B M M′ → ValE k w ρ (substᵗ σ B) M M′
    valF v (n′ , (χs , (V′ , (w′ , (e , (r , (∣ v′ ∣ , h))))))) =
      n′ , (χs , (V′ , (w′ , (e , (r , (∣ v′ ∣ ,
        fst (𝒱-subst (suc k) (OK-wk (leL e) (leR e) ok) B v v′) h))))))
    valB : Value M → ValE k w ρ (substᵗ σ B) M M′ → ValE k w ρ′ B M M′
    valB v (n′ , (χs , (V′ , (w′ , (e , (r , (∣ v′ ∣ , h))))))) =
      n′ , (χs , (V′ , (w′ , (e , (r , (∣ v′ ∣ ,
        snd (𝒱-subst (suc k) (OK-wk (leL e) (leR e) ok) B v v′) h))))))

------------------------------------------------------------------------
-- 𝒱⟦A⟧ρ as a semantic relation
------------------------------------------------------------------------

RA : (ρ : Interp Δ m n) (A : Ty Δ) → SemRel
RA {m = m} {n} ρ A k {m₁} {n₁} w T T′ V V′ =
  ∃ₚ[ p ∈ m ≼ m₁ ] ∃ₚ[ q ∈ n ≼ n₁ ]
    (T ≐ wkTy p (substᵗ (σL ρ) A) ∧ T′ ≐ wkTy q (substᵗ (σR ρ) A)
     ∧ ∥ Value V ∥ ∧ ∥ Value V′ ∥ ∧ 𝒱 k w (wkᴵ p q ρ) A V V′)

RA-kripke : (ρ : Interp Δ m n) (A : Ty Δ) → Kripke (RA ρ A)
RA-kripke ρ A k e (p , (q , (refl , (refl , (u , (u′ , h)))))) =
  ≼-trans p (leL e) , (≼-trans q (leR e) ,
    (≡-≐ (wkTy-trans p (leL e) _) refl ,
      (≡-≐ (wkTy-trans q (leR e) _) refl ,
        (∥wk-value∥ (leL e) u , (∥wk-value∥ (leR e) u′ ,
          𝒱-cong (wkᴵ-trans p (leL e) q (leR e) ρ) refl refl
            (mono𝒱 k e (wkᴵ p q ρ) A h))))))

-- the entry reading a variable as 𝒱⟦A⟧ρ
EA : (ρ : Interp Δ m n) (A : Ty Δ) → Entry m n
EA ρ A = sem (substᵗ (σL ρ) A) (substᵗ (σR ρ) A) (RA ρ A) (RA-kripke ρ A)

IdStep-value : ∀ {T : Ty m} {V W} → IdStep T V W → Value V → Value W
IdStep-value (id-↦ eq rc rd) v = v 《 fun 》
IdStep-value (id-∀ eq rc) v = v 《 all 》
IdStep-value (id-↦↑ eq c d) v = v ↑ fun
IdStep-value (id-∀↑ eq c) v = v ↑ all
IdStep-value (id-↦↓ eq c d) v = v ↓ fun
IdStep-value (id-∀↓ eq c) v = v ↓ all

-- Close adds nothing to 𝒱⟦A⟧ρ
fromClose : ∀ k {m₁ n₁} (ρ : Interp Δ m n) (A : Ty Δ) (p : m ≼ m₁)
  (q : n ≼ n₁) {w : World (suc k) m₁ n₁} {V V′}
  → Close (wkTy p (substᵗ (σL ρ) A)) (wkTy q (substᵗ (σR ρ) A))
      (RA ρ A (suc k) w (wkTy p (substᵗ (σL ρ) A))
        (wkTy q (substᵗ (σR ρ) A))) V V′
  → (∥ Value V ∥ ∧ ∥ Value V′ ∥) ∧ 𝒱 (suc k) w (wkᴵ p q ρ) A V V′
fromClose k ρ A p q
    (base (p′ , (q′ , (e₁ , (e₂ , (u , (u′ , h))))))) =
  (u , u′)
  , 𝒱-cong (wkᴵ-≡ p′ p q′ q ρ) refl refl h
fromClose k ρ A p q (wrapL st c) with fromClose k ρ A p q c
fromClose k ρ A p q (wrapL st c) | (∣ u ∣ , u′) , h with u′
fromClose k ρ A p q (wrapL st c) | (∣ u ∣ , u′) , h | ∣ v′ ∣ =
  (∣ IdStep-value st u ∣ , ∣ v′ ∣)
  , wrapL𝒱 (suc k) (wkᴵ p q ρ) A
      (IdStep-ty (sym (subst-wkL p q ρ A)) st) u v′ h
fromClose k ρ A p q (wrapR st c) with fromClose k ρ A p q c
fromClose k ρ A p q (wrapR st c) | (∣ u ∣ , u′) , h with u′
fromClose k ρ A p q (wrapR st c) | (∣ u ∣ , u′) , h | ∣ v′ ∣ =
  (∣ u ∣ , ∣ IdStep-value st v′ ∣)
  , wrapR𝒱 (suc k) (wkᴵ p q ρ) A
      (IdStep-ty (sym (subst-wkR p q ρ A)) st) u v′ h

-- the variable read as 𝒱⟦A⟧ρ is A
varA : ∀ k {m₁ n₁} (ρ : Interp Δ m n) (A : Ty Δ) (p : m ≼ m₁)
  (q : n ≼ n₁) (w : World k m₁ n₁) {V V′} → Value V → Value V′
  → 𝒱 k w (wkᴵ p q (EA ρ A ∷ ρ)) (＇ zero) V V′
    ⇔ 𝒱 k w (wkᴵ p q ρ) A V V′
varA zero ρ A p q w v v′ = (λ h → tt) , (λ h → tt)
varA (suc k) ρ A p q w v v′ =
  (λ h → snd (fromClose k ρ A p q (snd h)))
  , (λ h → snd (varA k ρ A p q ⌊ w ⌋ v v′) (𝒱-down A h)
      , base (p , (q , (refl , (refl , (∣ v ∣ , (∣ v′ ∣ , h)))))))

OK-single : (ρ : Interp Δ m n) (A : Ty Δ)
  → SubstOK (singleSubᵗ A) (EA ρ A ∷ ρ) ρ
OK-single ρ A = record { okL = eL ; okR = eR ; okV = eV }
  where
  eL : ∀ X → σL (EA ρ A ∷ ρ) X ≡ substᵗ (σL ρ) (singleSubᵗ A X)
  eL zero = refl
  eL (suc X) = refl
  eR : ∀ X → σR (EA ρ A ∷ ρ) X ≡ substᵗ (σR ρ) (singleSubᵗ A X)
  eR zero = refl
  eR (suc X) = refl
  eV : ∀ X k {m₁ n₁} (p : _ ≼ m₁) (q : _ ≼ n₁) (w : World k m₁ n₁)
    {V V′} → Value V → Value V′
    → 𝒱 k w (wkᴵ p q (EA ρ A ∷ ρ)) (＇ X) V V′
      ⇔ 𝒱 k w (wkᴵ p q ρ) (singleSubᵗ A X) V V′
  eV zero k p q w v v′ = varA k ρ A p q w v v′
  eV (suc X) k p q w v v′ =
    𝒱-lookup k _ _ (suc X) X refl , 𝒱-lookup k _ _ X (suc X) refl

-- compositionality
ℰ-comp : ∀ k {w : World k m n} (ρ : Interp Δ m n) (A : Ty Δ)
  (B : Ty (suc Δ)) {M M′}
  → ℰ k w (ρ ,ᴵ EA ρ A) B M M′ → ℰ k w ρ (B [ A ]ᵗ) M M′
ℰ-comp k ρ A B = fst (ℰ-subst k (OK-single ρ A) B)
