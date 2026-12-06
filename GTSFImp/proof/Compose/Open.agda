{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Compose.Open (res : Resizing) where

-- File Charter:
--   * The composition of the two relations for open terms
--     (notes/merged-relation.md, Section 8).
--   * `both`: a cast-precision derivation `Φ ∣ γ ⊢ M ⊑ M′` gives the
--     graduality judgment `Φ ∣ γ ⊨ M ⊑ M′` (`proof.LR.Fundamental`) and,
--     through the right typing that judgment carries (`typedR`), the
--     parametricity judgment `Sem (rightCtx γ) M′ B` for the middle
--     (`proof.Param.Fundamental`).
--   * A middle closing `(ηM, σM)` is shared when it is the right closing
--     of a graduality instance (`ηM` into the world's right store,
--     `FundI`, `𝒢`) and a closing of a parametricity instance (`Paired`,
--     `𝒢`) with the same store, the same embedding and the same values.
--     The two conditions are about different worlds (the graduality
--     world's right store is the parametricity world's left store) and
--     share only the store, the embedding and the values; they are
--     hypotheses here.
--   * `open-forward`: at a shared middle closing, if the closed left
--     term returns, the closed middle returns (graduality, `≺`), and the
--     right closing of M′ returns a value related to the middle's at
--     every stage (parametricity, `adequateG`).
--   * `open-backward`: with the middle as the parametricity instance's
--     right closing, if the left closing of M′ returns, the middle
--     returns a related value, and the closed M returns or blames
--     (graduality, `≻`).
--   * `midRun`, `leftRes`: the observations of `proof/LR/`'s `ℰ` in any
--     world (`proof.LR.Guarantee` reads them in the initial world only).

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_; proj₁;
  proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Types
open import Consistency using (_↪ᵗ_)
open import CastTerms using (Term; Subst; Value; blame)
open import Reduction using (StoreChanges; _—↠[_]_)
open import proof.LR.Precision using (Corr; _⊢_⊑_)
open import proof.LR.CastPrecision using (PrecCtx; _∣_⊢_⊑_⦂_⊑_∶_)
open import proof.LR.World using (World; ΔL; ΔR; storeR)
open import proof.LR.Relation using (Dir; ≺; ≻; Interp; ℰ)
open import proof.LR.Semantic using (_∣_⊨_⊑_⦂_⊑_∶_; FundI; close; run;
  typedR; rightCtx)
import proof.LR.Semantic as LS
import proof.LR.Fundamental as LF
open import proof.LR.Guarantee using (↠→^; valBlame; longer)
open import proof.LR.Steps using (steps→↠)
open import proof.Reduction.Determinism using (value-run-stops)
open import Resizing hiding (Resizing)
import ParamWorld as PW
import ParamRelation res as PR
open import proof.Param.Compat res using (Sem; Paired; ρᴺ)
import proof.Param.Compat res as PC
import proof.Param.Fundamental res as PF
open import proof.Compose.Adequacy res using (ArrivesG; adequateG)

------------------------------------------------------------------------
-- Both judgments from one precision derivation
------------------------------------------------------------------------

record Both {Δ Δ′} (Φ : Corr Δ Δ′) (γ : PrecCtx Φ) (M : Term Δ)
    (M′ : Term Δ′) (A : Ty Δ) (B : Ty Δ′) (p : Φ ⊢ A ⊑ B) : Set₁ where
  field
    grad : Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ p
    param : Sem (rightCtx γ) M′ B

open Both public

both : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {M M′ A B p}
  → Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p → Both Φ γ M M′ A B p
both d = record
  { grad = LF.fundamental d
  ; param = PF.fundamental (typedR (LF.fundamental d)) }

------------------------------------------------------------------------
-- Observations of the graduality relation, in any world
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {A : Ty Δ} {B : Ty Δ′} {p : Φ ⊢ A ⊑ B}
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {L : Term (ΔL w)} {R : Term (storeR w)} where

  -- the left returns: so does the right
  midRun : (∀ n → ℰ ≺ n p w δ L R)
    → ∀ {Θ} {χs : StoreChanges (ΔL w) Θ} {V : Term Θ}
    → L —↠[ χs ] V → Value V
    → ∃[ Θ′ ] Σ[ χs′ ∈ StoreChanges (storeR w) Θ′ ] ∃[ V′ ]
        ((R —↠[ χs′ ] V′) × Value V′)
  midRun E r v with ↠→^ r
  ... | k , rc with E (k + suc zero)
  ... | inj₁ (_ , _ , _ , ss) =
    ⊥-elim (longer k zero (value-run-stops rc v ss))
  ... | inj₂ (inj₁ (_ , _ , _ , _ , ss)) = ⊥-elim (valBlame rc v ss)
  ... | inj₂ (inj₂ (_ , _ , _ , _ , _ , _ , ΘR′ , χsR , Vr , _ , _ , sr ,
        _ , vr , _)) = ΘR′ , χsR , Vr , sr , vr

  -- the right returns: the left returns or blames
  leftRes : (∀ n → ℰ ≻ n p w δ L R)
    → ∀ {Θ} {χs : StoreChanges (storeR w) Θ} {V′ : Term Θ}
    → R —↠[ χs ] V′ → Value V′
    → (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ V ]
         ((L —↠[ χsᴸ ] V) × Value V))
      ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] (L —↠[ χsᴸ ] blame))
  leftRes E r v with ↠→^ r
  ... | k , rc with E (k + suc zero)
  ... | inj₁ (_ , _ , _ , ss) =
    ⊥-elim (longer k zero (value-run-stops rc v ss))
  ... | inj₂ (inj₁ b) = inj₂ b
  ... | inj₂ (inj₂ (_ , _ , _ , ΔL′ , χsL , Vl , _ , _ , _ , _ , sl , _ ,
        vl , _)) = inj₁ (ΔL′ , χsL , Vl , sl , vl)

------------------------------------------------------------------------
-- The composite, open terms
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {M : Term Δ}
    {M′ : Term Δ′} {A : Ty Δ} {B : Ty Δ′} {p : Φ ⊢ A ⊑ B}
    (d : Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    -- a graduality instance: M closed by (ηL, σL), M′ by (ηM, σM)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ′ ↪ᵗ storeR w)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (fi : FundI Φ w ηL ηM δ)
    (σL : Subst (ΔL w)) (σM : Subst (storeR w))
    {n₀ : ℕ} (wP : ∀ k → PW.World k (storeR w) n₀) (ηN : Δ′ ↪ᵗ n₀)
    (σN : Subst n₀) where

  private
    E : ∀ dir n → LS.𝒢 dir n γ w δ σL σM
      → ℰ dir n p w δ (close ηL σL M) (close ηM σM M′)
    E dir n g = run (grad (both d)) dir n w ηL ηM δ fi σL σM g

  -- the left returns: the middle returns, and M′ closed by (ηN, σN)
  -- returns a value related to the middle's at every stage
  open-forward : (∀ n → LS.𝒢 ≺ n γ w δ σL σM)
    → (∀ k → Paired (wP k) ηM ηN)
    → (∀ k → PC.𝒢 k (wP k) (ρᴺ ηM ηN) (rightCtx γ) σM σN)
    → ∀ {Θ} {χs : StoreChanges (ΔL w) Θ} {V : Term Θ}
    → close ηL σL M —↠[ χs ] V → Value V
    → ∃ₚ[ Θ′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges (storeR w) Θ′ ]
        ∃ₚ[ V′ ∈ Term Θ′ ]
          (∥ close ηM σM M′ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ (∀ k → ArrivesG k (ρᴺ ηM ηN) B V′ (close ηN σN M′)))
  open-forward g pr gP r v with midRun (λ n → E ≺ n (g n)) r v
  ... | Θ′ , χs′ , V′ , r′ , v′ =
    Θ′ , χs′ , V′ , ∣ r′ ∣ , ∣ v′ ∣ ,
      adequateG {w = wP}
        (λ k → param (both d) k (wP k) ηM ηN σM σN (pr k) (gP k)) r′ v′

  -- the left closing of M′ returns: the middle returns a related value
  -- at every stage, and the closed M returns or blames
  open-backward : (∀ n → LS.𝒢 ≻ n γ w δ σL σM)
    → (wQ : ∀ k → PW.World k n₀ (storeR w))
    → (∀ k → Paired (wQ k) ηN ηM)
    → (∀ k → PC.𝒢 k (wQ k) (ρᴺ ηN ηM) (rightCtx γ) σN σM)
    → ∀ {Θ} {χs : StoreChanges n₀ Θ} {W : Term Θ}
    → close ηN σN M′ —↠[ χs ] W → Value W
    → (∀ k → ArrivesG k (ρᴺ ηN ηM) B W (close ηM σM M′))
      ∧ ∥ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ V ]
             ((close ηL σL M —↠[ χsᴸ ] V) × Value V))
          ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ]
               (close ηL σL M —↠[ χsᴸ ] blame)) ∥
  open-backward g wQ pr gP {W = W} r v = arr , left (arr 0)
    where
    arr = adequateG {w = wQ}
      (λ k → param (both d) k (wQ k) ηN ηM σN σM (pr k) (gP k)) r v

    left : ArrivesG 0 (ρᴺ ηN ηM) B W (close ηM σM M′)
      → ∥ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ V ]
             ((close ηL σL M —↠[ χsᴸ ] V) × Value V))
          ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ]
               (close ηL σL M —↠[ χsᴸ ] blame)) ∥
    left (_ , _ , _ , ∣ r′ ∣ , ∣ v′ ∣ , _) =
      ∣ leftRes (λ n → E ≻ n (g n)) r′ v′ ∣
