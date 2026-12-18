module proof.LR.Guarantee where

-- File Charter:
--   * The dynamic gradual guarantee for closed programs
--     (notes/logrel-dgg.md, Sections 1, 6.8; step 5), in three pieces:
--     compilation preserves precision (`proof.LR.Meta`), the
--     fundamental lemma at the closed instance (`closedℰ`), and
--     adequacy (`proof.LR.Adequacy`).
--   * The closed instance (`closedℰ`): at Φ = [], γ = [], the initial
--     world w₀ and the empty interpretation, `FundI` and `𝒢` are vacuous
--     and closing is the identity; so related closed programs are in
--     `ℰ d n` for both directions and every stage.

open import Data.List using ([])
open import Data.Nat using (zero)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; trans; subst)

open import Types
open import Consistency using (empty)
import Imprecision as I
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import CastTerms using (Term; renameᵗᵐ; `_)
open import ObservationalPrecision using (_⊑ᵒᵇˢ_⦂_⊑_)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Semantic
open import Elaborate using (compileᴱ)
open import proof.LR.Meta using (elaboration-preserves-precision)
open import proof.LR.CompatSubst using (subst-id)
open import proof.LR.Fundamental using (fundamental)
open import proof.LR.Adequacy using (w₀; adequacy)


------------------------------------------------------------------------
-- The closed instance
------------------------------------------------------------------------

fund₀ : FundI [] w₀ empty empty closedI
ent fund₀ ()
δl≡ fund₀ ()
δr≡ fund₀ ()
leaf≡ fund₀ ()
tagP fund₀ ()
tagO fund₀ ()
entL fund₀ ()
rsealP fund₀ ()
noOrphan fund₀ ()

𝒢₀ : ∀ d n → 𝒢 d n ([] {A = PrecEntry []}) w₀ closedI `_ `_
𝒢₀ d n ()

close₀ : (M : Term zero) → close empty `_ M ≡ M
close₀ M = trans (subst-id `_ (λ x → refl) (renameᵗᵐ empty M))
  (renameᵗᵐ-id M)

closedℰ : ∀ {M M′ A B} {q : [] ⊢ A ⊑ B}
  → [] ∣ [] ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ q → ∀ d n → ℰ d n q w₀ closedI M M′
closedℰ {M} {M′} {q = q} M⊑ d n =
  subst₂′ (_∣_⊨_⊑_⦂_⊑_∶_.run (fundamental M⊑) d n w₀ empty empty closedI
    fund₀ `_ `_ (𝒢₀ d n))
  where
  subst₂′ : ℰ d n q w₀ closedI (close empty `_ M) (close empty `_ M′)
    → ℰ d n q w₀ closedI M M′
  subst₂′ r = subst (λ N′ → ℰ d n q w₀ closedI M N′) (close₀ M′)
    (subst (λ N → ℰ d n q w₀ closedI N (close empty `_ M′)) (close₀ M) r)

------------------------------------------------------------------------
-- The guarantee
------------------------------------------------------------------------

-- the dynamic gradual guarantee: closed programs related by source
-- precision, compiled from any typing derivations
dgg : ∀ {μ : I.ImpEnv zero} {M M′ : GTerm zero} {A B : Ty zero}
    {p : μ I.⊢ A ⊑ B}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p
  → (M⊢ : zero ∣ [] ⊢ M ⦂ A) (M′⊢ : zero ∣ [] ⊢ M′ ⦂ B)
  → compileᴱ M⊢ ⊑ᵒᵇˢ compileᴱ M′⊢ ⦂ A ⊑ B
dgg M⊑ M⊢ M′⊢ with elaboration-preserves-precision M⊑ M⊢ M′⊢
dgg M⊑ M⊢ M′⊢ | q , L⊑ = adequacy (closedℰ L⊑)
