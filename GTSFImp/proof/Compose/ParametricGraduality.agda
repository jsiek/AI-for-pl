{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Compose.ParametricGraduality (res : Resizing) where

-- File Charter:
--   * The composition of the two relations on main
--     (notes/merged-relation.md, Section 7): a more precise program M,
--     a less precise middle M′ related to it by the gradual guarantee,
--     and any N related to the middle by the parametricity relation.
--   * `forward`: if M returns, the middle returns (guarantee, part 1)
--     and N returns a value related to the middle's at every stage
--     (`proof.Compose.Adequacy`).
--   * `backward`: if N returns, the middle returns a related value
--     (parametricity with the sides swapped), and M returns or blames
--     (guarantee, part 3, at the middle's run).
--   * `cross-k`: the instance for ∀X. ∀Y. X ⇒ Y ⇒ X at different type
--     arguments and precisions: if `F [ℕ⇒ℕ] [ℕ] g 3` returns, then
--     `F′ [𝔹⇒𝔹] [★] g′ 3` returns g′'s compiled argument up to identity
--     wrappers; the middle is `F′ [ℕ⇒ℕ] [★] g 3`.

open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_; proj₁;
  proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Types
open import Primitives using (κℕ)
import Imprecision as I
open import Consistency using (∼★-ι-instance)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import CastTerms using (Term; Value; blame; ƛ_; `_; _《_》; $;
  Inert)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Elaborate using (compileᴱ)
open import CompileTyping using (compileᴱ-⊢-closed)
open import GradualGuarantee using (dynamic-gradual-guarantee)
open import FreeTheorems using (free-k-rel)
open import CrossPrograms
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Compose.Adequacy res
-- the open-term composite (proof.Compose.Open, .Diag, .Refl, .ValInv,
-- .Factor, .FactorDyn) has no public statement yet; it is checked
-- through these imports
import proof.Compose.Diag
import proof.Compose.Refl
import proof.Compose.Factor
import proof.Compose.FactorDyn
-- parametricity over runtime stores (proof.Param.Fundamental and its
-- examples; notes/merged-relation.md, Section 17), likewise
import proof.Param.RuntimeExamples
-- the general right cast alone (proof.LR.CastInductionR, `castLemmaR`,
-- for the composite's entries at ⇒ and ∀ types; notes/merged-relation.md,
-- Section 16.3), likewise
import proof.LR.CastInductionR
-- graduality over runtime stores (notes/merged-relation.md, Section 16.2),
-- likewise
import proof.LR.RuntimeExamples

open Resizing.Resizing res

------------------------------------------------------------------------
-- The general composition, closed programs
------------------------------------------------------------------------

module _ {μ : I.ImpEnv 0} {M M′ : GTerm 0} {A B : Ty 0}
    {p : μ I.⊢ A ⊑ B}
    (prec : μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    (M⊢ : 0 ∣ [] ⊢ M ⦂ A) (M′⊢ : 0 ∣ [] ⊢ M′ ⦂ B)
    {Δ : ℕ} {ρ : Interp Δ 0 0} {C : Ty Δ} {N : Term 0} where

  private
    dgg = dynamic-gradual-guarantee prec M⊢ M′⊢

  forward : (∀ k → ℰ k ∅ʷ ρ C (compileᴱ M′⊢) N)
    → ∀ {m} {χs : StoreChanges 0 m} {V : Term m}
    → compileᴱ M⊢ —↠[ χs ] V → Value V
    → ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ] ∃ₚ[ V′ ∈ Term m′ ]
        (∥ compileᴱ M′⊢ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
         ∧ (∀ k → Arrives k ρ C V′ N))
  forward h r v with proj₁ dgg _ _ r v
  ... | m′ , χs′ , V′ , r′ , v′ , _ =
    m′ , χs′ , V′ , ∣ r′ ∣ , ∣ v′ ∣ , adequateK h r′ v′

  backward : (∀ k → ℰ k ∅ʷ ρ C N (compileᴱ M′⊢))
    → ∀ {n} {χs : StoreChanges 0 n} {W : Term n}
    → N —↠[ χs ] W → Value W
    → (∀ k → Arrives k ρ C W (compileᴱ M′⊢))
      ∧ ∥ (∃[ m ] Σ[ χsᴸ ∈ StoreChanges 0 m ] ∃[ V ]
             ((compileᴱ M⊢ —↠[ χsᴸ ] V) × Value V))
          ⊎ (∃[ m ] Σ[ χsᴸ ∈ StoreChanges 0 m ]
               (compileᴱ M⊢ —↠[ χsᴸ ] blame)) ∥
  backward h {W = W} r v = arr , left (arr 0)
    where
    arr = adequateK h r v

    left : Arrives 0 ρ C W (compileᴱ M′⊢)
      → ∥ (∃[ m ] Σ[ χsᴸ ∈ StoreChanges 0 m ] ∃[ V ]
             ((compileᴱ M⊢ —↠[ χsᴸ ] V) × Value V))
          ⊎ (∃[ m ] Σ[ χsᴸ ∈ StoreChanges 0 m ]
               (compileᴱ M⊢ —↠[ χsᴸ ] blame)) ∥
    left (n₁ , χs′ , V′ , ∣ r′ ∣ , ∣ v′ ∣ , _)
        with proj₁ (proj₂ (proj₂ dgg)) V′ χs′ r′ v′
    ... | inj₁ (m , χsᴸ , V , rl , vl , _) = ∣ inj₁ (m , χsᴸ , V , rl , vl) ∣
    ... | inj₂ b = ∣ inj₂ b ∣

------------------------------------------------------------------------
-- ∀X. ∀Y. X ⇒ Y ⇒ X across precisions and instantiations
------------------------------------------------------------------------

-- the two compiled arguments, and nothing about the second ones
Args : Term 0 → Term 0 → Prop
Args V V′ = V ≐ argᶜ `ℕ ∧ V′ ≐ argᶜ `𝔹

Any : Term 0 → Term 0 → Prop
Any V V′ = ⊤ₚ

cross-k : ∀ {F F′ : GTerm 0}
  → I.idᵐ ∣ [] ⊢ᴳ F ⊑ F′ ⦂ KAll ⊑ KAll ∶ reflK
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ KAll) (F′⊢ : 0 ∣ [] ⊢ F′ ⦂ KAll)
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → compileᴱ (leftK⊢ F⊢) —↠[ χs ] W → Value W
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
      (∥ compileᴱ (dynK⊢ `𝔹 F′⊢) —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ ∥ IdWrap (wkTy (0≼ n₁) 𝔹⇒𝔹) (wkTm (0≼ n₁) (argᶜ `𝔹)) W′ ∥)
cross-k F⊑ F⊢ F′⊢ r v
    with proj₁ (dynamic-gradual-guarantee (leftK⊑ F⊑) (leftK⊢ F⊢)
                 (dynK⊢ `ℕ F′⊢)) _ _ r v
... | m′ , χs′ , V′ , r′ , v′ , _ =
  pick (free-k-rel res Args Any (compileᴱ-⊢-closed F′⊢)
    ((ƛ (` 0)) 《 fun 》) (($ (κℕ 3)) 《 inj 》)
    ((ƛ (` 0)) 《 fun 》) (($ (κℕ 3)) 《 inj 》)
    (refl , refl) tt r′ v′)
  where
  open Inert

  pick : ∀ {X}
    → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs″ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
        (∥ X —↠[ χs″ ] W′ ∥ ∧ ∥ Value W′ ∥
         ∧ ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V″ ∈ Term 0 ]
             (Args V V″
              ∧ ∥ IdWrap (wkTy (0≼ m′) ℕ⇒ℕ) (wkTm (0≼ m′) V) V′ ∥
              ∧ ∥ IdWrap (wkTy (0≼ n₁) 𝔹⇒𝔹) (wkTm (0≼ n₁) V″) W′ ∥))
    → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs″ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
        (∥ X —↠[ χs″ ] W′ ∥ ∧ ∥ Value W′ ∥
         ∧ ∥ IdWrap (wkTy (0≼ n₁) 𝔹⇒𝔹) (wkTm (0≼ n₁) (argᶜ `𝔹)) W′ ∥)
  pick (n₁ , χs″ , W′ , rr , vv , (V , V″ , ((_ , refl) , _ , iw))) =
    n₁ , χs″ , W′ , rr , vv , iw
