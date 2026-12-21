module experiments.sil.SIL1Proofs where

-- File Charter:
--   * An experiment (notes/sil-experiment.md): a slice of the DGG proofs
--     over the relation of `SIL1Relation`, to compare with
--     `proof.LR.Monotone`, `proof.LR.InterpProps` and
--     `proof.LR.Expression`.
--   * Downward closure in the stage is free (`𝒱-down`, `ℰ-down`); the
--     original proves it clause by clause (`𝒱-down` and the `-down`
--     lemmas of `proof.LR.Monotone`).
--   * The generic expression lemmas: `ℰᵍ-map`, `ℰᵍ-blame`, `ℰᵍ-value`.
--   * World monotonicity of the function clause (`funRel-mono`), over
--     the same helpers as the original's (`proof.LR.InterpProps`),
--     taken as module parameters: they are not ported.
--   * Proofs read a formula at a stage (`⟦_⟧`), its recursive
--     predicate read as the fixpoint.

open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong; subst₂)

open import Data.Unit.Polymorphic renaming (tt to ttᵖ)
open import StepIndexedLogic using (Setᵒ; #; down; tz; μᵒ; _ˢ)

open import Types
open import CastTerms using (Term; Value; blame; renameᵗᵐ; _·_)
open import Reduction using ([]; ↠-refl)
open import proof.TermRename using (renameᵗᵐ-∘)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.WorldProps using (stepExt; ⊒-refl; ⊒-trans)
open import proof.LR.Steps using (none)
open import experiments.sil.SIL1Relation

-- a formula at stage n
⟦_⟧ : Pre → ℕ → Set
⟦ P ⟧ n = # (# P (μᵒ body , ttᵖ)) n

------------------------------------------------------------------------
-- Downward closure: free
------------------------------------------------------------------------

𝒱-down : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w δ Vl Vr
  → ∀ {n k} → k ≤ n → # (𝒱 d p w δ Vl Vr) n → # (𝒱 d p w δ Vl Vr) k
𝒱-down d p w δ Vl Vr k≤n r = down (𝒱 d p w δ Vl Vr) _ r _ k≤n

ℰ-down : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w δ Ml Mr
  → ∀ {n k} → k ≤ n → # (ℰ d p w δ Ml Mr) n → # (ℰ d p w δ Ml Mr) k
ℰ-down d p w δ Ml Mr k≤n r = down (ℰ d p w δ Ml Mr) _ r _ k≤n

------------------------------------------------------------------------
-- Pure facts and later
------------------------------------------------------------------------

-- a pure fact holds at every stage (trivially at stage 0)
ˢ-intro : ∀ {S : Set} n → S → ⟦ S ˢ ⟧ n
ˢ-intro zero s = _
ˢ-intro (suc n) s = s

ˢ-map : ∀ {S T : Set} → (S → T) → ∀ n → ⟦ S ˢ ⟧ n → ⟦ T ˢ ⟧ n
ˢ-map f zero s = _
ˢ-map f (suc n) s = f s

▷ⁿ-map : ∀ k {P Q : Pre} → (∀ n → ⟦ P ⟧ n → ⟦ Q ⟧ n)
  → ∀ n → ⟦ ▷ⁿ k P ⟧ n → ⟦ ▷ⁿ k Q ⟧ n
▷ⁿ-map zero f n r = f n r
▷ⁿ-map (suc k) f zero r = _
▷ⁿ-map (suc k) f (suc n) r = ▷ⁿ-map k f n r

------------------------------------------------------------------------
-- The generic expression closure
------------------------------------------------------------------------

ℰᵍ-map : ∀ d w {𝒲 𝒲′ : VRel w}
  → (∀ k {w′} (e : w′ ⊒ w) V V′ n → ⟦ 𝒲 k e V V′ ⟧ n → ⟦ 𝒲′ k e V V′ ⟧ n)
  → ∀ {Ml Mr} n → ⟦ ℰᵍ d w 𝒲 Ml Mr ⟧ n → ⟦ ℰᵍ d w 𝒲′ Ml Mr ⟧ n
ℰᵍ-map d w {𝒲′ = 𝒲′} f {Ml} {Mr} zero r =
  tz (# (ℰᵍ d w 𝒲′ Ml Mr) (μᵒ body , ttᵖ))
ℰᵍ-map ≺ w f (suc n) (inj₁ r) = inj₁ r
ℰᵍ-map ≺ w f (suc n) (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map ≺ w f (suc n) (inj₂ (inj₂ (just r , dn , just a , v))) =
  inj₂ (inj₂ (just r , dn , just a , f _ _ _ _ (suc n) v))
ℰᵍ-map ≺ w f (suc n) (inj₂ (inj₂ (just r , dn , nothing , ())))
ℰᵍ-map ≺ w f (suc n) (inj₂ (inj₂ (nothing , ())))
ℰᵍ-map ≻ w f (suc n) (inj₁ r) = inj₁ r
ℰᵍ-map ≻ w f (suc n) (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map ≻ w f (suc n) (inj₂ (inj₂ (just r , dn , just a , v))) =
  inj₂ (inj₂ (just r , dn , just a , f _ _ _ _ (suc n) v))
ℰᵍ-map ≻ w f (suc n) (inj₂ (inj₂ (just r , dn , nothing , ())))
ℰᵍ-map ≻ w f (suc n) (inj₂ (inj₂ (nothing , ())))

ℰᵍ-blame : ∀ d w {𝒲 : VRel w} {Mr} n → ⟦ ℰᵍ d w 𝒲 blame Mr ⟧ n
ℰᵍ-blame ≺ w n = inj₂ (inj₁ (ˢ-intro n (zero , _ , [] , none)))
ℰᵍ-blame ≻ w n = inj₂ (inj₁ (ˢ-intro n (_ , [] , ↠-refl)))

ℰᵍ-value : ∀ d w {𝒲 : VRel w} {Vl Vr} → Value Vl → Value Vr → ∀ n
  → ⟦ 𝒲 zero (stepExt {w = w} [] [] (done refl) (tag w)
                (tags≡ (⊒-refl w))) Vl Vr ⟧ n
  → ⟦ ℰᵍ d w 𝒲 Vl Vr ⟧ n
ℰᵍ-value ≺ w vl vr n r =
  inj₂ (inj₂ (just (run zero [] _ [] _) ,
    ˢ-intro n (none , ↠-refl , vl , vr) ,
    just (arrival (done refl) (tag w) (tags≡ (⊒-refl w))) , r))
ℰᵍ-value ≻ w vl vr n r =
  inj₂ (inj₂ (just (run zero [] _ [] _) ,
    ˢ-intro n (↠-refl , none , vl , vr) ,
    just (arrival (done refl) (tag w) (tags≡ (⊒-refl w))) , r))

------------------------------------------------------------------------
-- World monotonicity of the function clause
------------------------------------------------------------------------

infix 4 _≈ᴵ_

record _≈ᴵ_ {Δ Δ′ ΘL ΘR} (δ δ′ : Interp Δ Δ′ ΘL ΘR) : Set where
  field
    δl≡ : ∀ X → δl δ X ≡ δl δ′ X
    δr≡ : ∀ Y → δr δ Y ≡ δr δ′ Y
    leaf≡ : ∀ X → leaf δ X ≡ leaf δ′ X

-- the helpers the original proves in proof.LR.InterpProps
module FunMono
  (≈ᴵ-sym : ∀ {Δ Δ′ ΘL ΘR} {δ δ′ : Interp Δ Δ′ ΘL ΘR}
    → δ ≈ᴵ δ′ → δ′ ≈ᴵ δ)
  (↑ᴵ-resp : ∀ {Δ Δ′} {w w′ : World} {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    → δ ≈ᴵ δ′ → (e : w′ ⊒ w) → δ ↑ᴵ e ≈ᴵ δ′ ↑ᴵ e)
  (↑ᴵ-trans : ∀ {Δ Δ′} {w w′ w″ : World}
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (e′ : w″ ⊒ w′) (e : w′ ⊒ w)
    → (δ ↑ᴵ e) ↑ᴵ e′ ≈ᴵ δ ↑ᴵ ⊒-trans e′ e)
  (pre𝒱-resp : ∀ f d {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} → δ ≈ᴵ δ′
    → ∀ {V V′} n → ⟦ pre𝒱 f d p w δ V V′ ⟧ n → ⟦ pre𝒱 f d p w δ′ V V′ ⟧ n)
  (Typedᴿ-resp : ∀ {Δ Δ′} {w : World} {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (A′ : Ty Δ′) {V} → δ ≈ᴵ δ′
    → Typedᴿ w (substᵗ (δr δ) A′) V → Typedᴿ w (substᵗ (δr δ′) A′) V)
  where

  funRel-mono : ∀ f d {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′}
      (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′) {w w′} (e : w′ ⊒ w)
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr} n
    → ⟦ funRel f d p q w δ Vl Vr ⟧ n
    → ⟦ funRel f d p q w′ (δ ↑ᴵ e)
          (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr) ⟧ n
  funRel-mono f d {A′ = A′} p q e {δ} {Vl} {Vr} n F (w″ , e′) Wl Wr
      j le v j′ le′ a j″ le″ t =
    subst₂ (λ M M′ → ⟦ ℰᵍ d w″ 𝒲 M M′ ⟧ j″)
      (cong (_· Wl) (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
      (cong (_· Wr) (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
      (ℰᵍ-map d w″
        (λ k e″ V V′ → ▷ⁿ-map k (pre𝒱-resp f d q _
          (↑ᴵ-resp (≈ᴵ-sym (↑ᴵ-trans δ e′ e)) e″)))
        j″
        (F (w″ , ⊒-trans e′ e) Wl Wr j le v j′ le′
          (pre𝒱-resp f d p w″ (↑ᴵ-trans δ e′ e) j′ a) j″ le″
          (ˢ-map (Typedᴿ-resp A′ (↑ᴵ-trans δ e′ e)) j″ t)))
    where
    𝒲 : VRel w″
    𝒲 k e″ Ul Ur = ▷ⁿ k (pre𝒱 f d q _ (((δ ↑ᴵ e) ↑ᴵ e′) ↑ᴵ e″) Ul Ur)
