{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Ren (res : Resizing) where

-- File Charter:
--   * Type renaming of the parametricity relation
--     (notes/parametricity.md, Section 8, step 1): if ρ reads every
--     variable X as ρ′ reads π X, then `𝒱` and `ℰ` at A under ρ are
--     `𝒱` and `ℰ` at `renameᵗ π A` under ρ′ (`𝒱-ren`, `ℰ-ren`, both
--     directions).  Used for the `Λ` body, whose term context is `⇑ᶜ Γ`.

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup; map)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans)

open import Types
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res using (substₚ; ℰ-cong)

open Resizing.Resizing res

private
  variable
    Δ Δ′ m n m′ n′ : ℕ

infix 1 _⇔_

_⇔_ : Prop → Prop → Prop
P ⇔ Q = (P → Q) ∧ (Q → P)

-- ρ reads X as ρ′ reads π X (a record, so that ρ and ρ′ are inferred)
record Pt (π : Δ ⇒ʳ Δ′) (ρ : Interp Δ m n) (ρ′ : Interp Δ′ m n) : Set₁ where
  constructor mkPt
  field at : ∀ X → lookup ρ X ≡ lookup ρ′ (π X)

open Pt public

Pt-wk : (π : Δ ⇒ʳ Δ′) {ρ : Interp Δ m n} {ρ′ : Interp Δ′ m n}
  (p : m ≼ m′) (q : n ≼ n′)
  → Pt π ρ ρ′ → Pt π (wkᴵ p q ρ) (wkᴵ p q ρ′)
Pt-wk π {ρ} {ρ′} p q pt = mkPt (λ X →
  trans (lookup-map X (wkEntry p q) ρ)
    (trans (cong (wkEntry p q) (at pt X))
      (sym (lookup-map (π X) (wkEntry p q) ρ′))))

Pt-step : ∀ {m₁} (π : Δ ⇒ʳ Δ′) {ρ : Interp Δ m n} {ρ′ : Interp Δ′ m n}
  (χ : StoreChange m m₁)
  → Pt π ρ ρ′ → Pt π (stepᴵ χ ρ) (stepᴵ χ ρ′)
Pt-step π keep pt = pt
Pt-step π (bind A) pt = Pt-wk π (≼-step ≼-refl) ≼-refl pt

Pt-ext : (π : Δ ⇒ʳ Δ′) {ρ : Interp Δ m n} {ρ′ : Interp Δ′ m n}
  (E : Entry m n) → Pt π ρ ρ′ → Pt (extᵗ π) (E ∷ ρ) (E ∷ ρ′)
Pt-ext π E pt = mkPt f
  where
  f : ∀ X → _
  f zero = refl
  f (suc X) = at pt X

-- the type annotations of the ∀ clause
annL : (π : Δ ⇒ʳ Δ′) {ρ : Interp Δ m n} {ρ′ : Interp Δ′ m n}
  → Pt π ρ ρ′ → (B : Ty (suc Δ))
  → substᵗ (extsᵗ (σL ρ)) B
    ≡ substᵗ (extsᵗ (σL ρ′)) (renameᵗ (extᵗ π) B)
annL π {ρ} {ρ′} pt B =
  trans (substᵗ-cong B f)
    (sym (substᵗ-rename (extsᵗ (σL ρ′)) (extᵗ π) B))
  where
  f : ∀ X → extsᵗ (σL ρ) X ≡ extsᵗ (σL ρ′) (extᵗ π X)
  f zero = refl
  f (suc X) = cong (λ E → renameᵗ suc (entryL E)) (at pt X)

annR : (π : Δ ⇒ʳ Δ′) {ρ : Interp Δ m n} {ρ′ : Interp Δ′ m n}
  → Pt π ρ ρ′ → (B : Ty (suc Δ))
  → substᵗ (extsᵗ (σR ρ)) B
    ≡ substᵗ (extsᵗ (σR ρ′)) (renameᵗ (extᵗ π) B)
annR π {ρ} {ρ′} pt B =
  trans (substᵗ-cong B f)
    (sym (substᵗ-rename (extsᵗ (σR ρ′)) (extᵗ π) B))
  where
  f : ∀ X → extsᵗ (σR ρ) X ≡ extsᵗ (σR ρ′) (extᵗ π X)
  f zero = refl
  f (suc X) = cong (λ E → renameᵗ suc (entryR E)) (at pt X)

-- the value case of ℰ, before resizing
ValE : ∀ {Δ} k → World (suc k) m n → Interp Δ m n → Ty Δ
  → Term m → Term n → Prop₁
ValE {m = m} {n = n} k w ρ A M M′ =
  ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ] ∃ₚ[ V′ ∈ Term n′ ]
  ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
    (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥ ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e) A M V′)

mutual
  𝒱-ren : ∀ k {w : World k m n} (π : Δ ⇒ʳ Δ′) {ρ : Interp Δ m n}
    {ρ′ : Interp Δ′ m n} → Pt π ρ ρ′ → (A : Ty Δ) → ∀ {V V′}
    → 𝒱 k w ρ A V V′ ⇔ 𝒱 k w ρ′ (renameᵗ π A) V V′
  𝒱-ren zero π pt A = (λ h → tt) , (λ h → tt)
  𝒱-ren (suc k) π pt (‵ ι) =
    (λ h → fst (𝒱-ren k π pt (‵ ι)) (fst h) , snd h)
    , (λ h → snd (𝒱-ren k π pt (‵ ι)) (fst h) , snd h)
  𝒱-ren (suc k) π pt ★ =
    (λ h → fst (𝒱-ren k π pt ★) (fst h) , snd h)
    , (λ h → snd (𝒱-ren k π pt ★) (fst h) , snd h)
  𝒱-ren (suc k) {w} π pt (＇ X) =
    (λ h → fst (𝒱-ren k π pt (＇ X)) (fst h)
      , substₚ (λ E → var k w E _ _) (at pt X) (snd h))
    , (λ h → snd (𝒱-ren k π pt (＇ X)) (fst h)
      , substₚ (λ E → var k w E _ _) (sym (at pt X)) (snd h))
  𝒱-ren (suc k) π {ρ} {ρ′} pt (A ⇒ B) =
    (λ h → fst (𝒱-ren k π pt (A ⇒ B)) (fst h)
      , up (λ {_} {_} w′ e W W′ v v′ hW →
          fst (ℰ-ren (suc k) π (pe e) B)
            (down (snd h) w′ e W W′ v v′
              (snd (𝒱-ren (suc k) π (pe e) A) hW))))
    , (λ h → snd (𝒱-ren k π pt (A ⇒ B)) (fst h)
      , up (λ {_} {_} w′ e W W′ v v′ hW →
          snd (ℰ-ren (suc k) π (pe e) B)
            (down (snd h) w′ e W W′ v v′
              (fst (𝒱-ren (suc k) π (pe e) A) hW))))
    where
    pe : ∀ {E} {m′ n′} {w′ : WorldOf E m′ n′} {w : WorldOf E _ _}
      (e : w′ ⊒ w) → Pt π (ρ ↑ᴵ e) (ρ′ ↑ᴵ e)
    pe e = Pt-wk π (leL e) (leR e) pt
  𝒱-ren (suc k) π {ρ} {ρ′} pt (`∀ B) {V} {V′} =
    (λ h → fst (𝒱-ren k π pt (`∀ B)) (fst h)
      , up (λ {_} {_} w′ e T T′ R κ →
          ℰ-cong refl
            (cong (λ C → wkTm (leL e) V ⦂∀ C [ T ]) (annL π (pe e) B))
            (cong (λ C → wkTm (leR e) V′ ⦂∀ C [ T′ ]) (annR π (pe e) B))
            (fst (ℰ-ren (suc k) (extᵗ π) (Pt-ext π _ (pe e)) B)
              (down (snd h) w′ e T T′ R κ))))
    , (λ h → snd (𝒱-ren k π pt (`∀ B)) (fst h)
      , up (λ {_} {_} w′ e T T′ R κ →
          snd (ℰ-ren (suc k) (extᵗ π) (Pt-ext π _ (pe e)) B)
            (ℰ-cong refl
              (cong (λ C → wkTm (leL e) V ⦂∀ C [ T ])
                (sym (annL π (pe e) B)))
              (cong (λ C → wkTm (leR e) V′ ⦂∀ C [ T′ ])
                (sym (annR π (pe e) B)))
              (down (snd h) w′ e T T′ R κ))))
    where
    pe : ∀ {E} {m′ n′} {w′ : WorldOf E m′ n′} {w : WorldOf E _ _}
      (e : w′ ⊒ w) → Pt π (ρ ↑ᴵ e) (ρ′ ↑ᴵ e)
    pe e = Pt-wk π (leL e) (leR e) pt

  ℰ-ren : ∀ k {w : World k m n} (π : Δ ⇒ʳ Δ′) {ρ : Interp Δ m n}
    {ρ′ : Interp Δ′ m n} → Pt π ρ ρ′ → (A : Ty Δ) → ∀ {M M′}
    → ℰ k w ρ A M M′ ⇔ ℰ k w ρ′ (renameᵗ π A) M M′
  ℰ-ren zero π pt A = (λ h → tt) , (λ h → tt)
  ℰ-ren (suc k) {w} π {ρ} {ρ′} pt A {M} {M′} =
    (λ h → (λ v → up (valF (down (fst h v))))
      , fst (snd h)
      , (λ χ M₁ s →
          fst (ℰ-ren k π (Pt-step π χ pt) A) (snd (snd h) χ M₁ s)))
    , (λ h → (λ v → up (valB (down (fst h v))))
      , fst (snd h)
      , (λ χ M₁ s →
          snd (ℰ-ren k π (Pt-step π χ pt) A) (snd (snd h) χ M₁ s)))
    where
    pe : ∀ {n′} {w′ : World (suc k) _ n′} (e : w′ ⊒ w)
      → Pt π (ρ ↑ᴵ e) (ρ′ ↑ᴵ e)
    pe e = Pt-wk π (leL e) (leR e) pt
    valF : ValE k w ρ A M M′ → ValE k w ρ′ (renameᵗ π A) M M′
    valF (n′ , (χs , (V′ , (w′ , (e , (r , (v , h))))))) =
      n′ , (χs , (V′ , (w′ , (e , (r , (v ,
        fst (𝒱-ren (suc k) π (pe e) A) h))))))
    valB : ValE k w ρ′ (renameᵗ π A) M M′ → ValE k w ρ A M M′
    valB (n′ , (χs , (V′ , (w′ , (e , (r , (v , h))))))) =
      n′ , (χs , (V′ , (w′ , (e , (r , (v ,
        snd (𝒱-ren (suc k) π (pe e) A) h))))))
