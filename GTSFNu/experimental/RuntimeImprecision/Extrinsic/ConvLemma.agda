module experimental.RuntimeImprecision.Extrinsic.ConvLemma where

-- File Charter:
--   * `proof.LR.ConvLemma` over runtime imprecision: the definitions there
--     that depend on worlds or interpretations.  The others are imported.

open import Data.Fin using (suc; zero)
open import Data.Nat using (suc; zero)
import Data.List
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl;
  subst; sym; trans)
open import Types
open import Consistency
  using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; toRenameᵗ-∘)
  renaming (keep to keepᵗ)
open import proof.TypeInTermSubst using (renameᵗ-wk-eq)
open import proof.ImprecisionConsistency using (renameᵗ-injective;
  toRenameᵗ-injective)
open import Coercion
open import TyStore using () renaming (_∋_⦂_ to _∋Σ_⦂_)
open import CastTerms using (_⟨_⟩)
import CastTerms as CT
open import proof.LR.Precision
open import proof.LR.ConvSyntax
open import proof.LR.Relation using (_•ˢ_)
open import proof.LR.Monotone using (CohE-ty)
open import Data.Vec using (Vec; lookup; map)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

-- a store substitution along an extension
_↑ˢ_ : ∀ {Δ′} {w w′ : World} → Δ′ ⇒ˢ storeR w → w′ ⊒ w
  → Δ′ ⇒ˢ storeR w′
(σ ↑ˢ e) Y = renameᵗ (toRenameᵗ (ρS e)) (σ Y)

-- a store type along an extension, embedded in the scope
coh-ty : ∀ {w w′ : World} (e : w′ ⊒ w) (T : Ty (storeR w))
  → renameᵗ (toRenameᵗ (ρR e)) (renameᵗ (toRenameᵗ (ιʷ w)) T)
    ≡ renameᵗ (toRenameᵗ (ιʷ w′)) (renameᵗ (toRenameᵗ (ρS e)) T)
coh-ty e T = CohE-ty (coh e) T

-- σ gives the store preimage of the right type B under the scope
-- substitution of the right types Bs (an interpretation's `rights`).  Only
-- the right type at hand needs one: an interpretation's other right types
-- may name reserved scope variables.
record PreB {Δ′} (w : World) (Bs : Vec (Ty (ΔR w)) Δ′)
    (σ : Δ′ ⇒ˢ storeR w) (B : Ty Δ′) : Set where
  constructor preB
  field
    pre≡ : substᵗ (lookup Bs) B ≡ renameᵗ (toRenameᵗ (ιʷ w)) (substᵗ σ B)

open PreB public

PreB-↑ : ∀ {Δ′} {w w′ : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ B}
  → PreB w Bs σ B → (e : w′ ⊒ w)
  → PreB w′ (map (renameᵗ (toRenameᵗ (ρR e))) Bs) (σ ↑ˢ e) B
pre≡ (PreB-↑ {w′ = w′} {Bs} {σ} {B} h e) =
  trans (sym (ren-rights (ρR e) Bs B))
    (trans (cong (renameᵗ (toRenameᵗ (ρR e))) (pre≡ h))
      (trans (coh-ty e (substᵗ σ B))
        (cong (renameᵗ (toRenameᵗ (ιʷ w′)))
          (renameᵗ-subst (toRenameᵗ (ρS e)) σ B))))

------------------------------------------------------------------------
-- The right's conversions keep right terms typed
------------------------------------------------------------------------

-- a typed term's store type is the preimage PreB gives
pre-typed : ∀ {Δ′} {w : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ B V}
  → PreB w Bs σ B → Typedᴿ w (substᵗ (lookup Bs) B) V
  → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ substᵗ σ B
pre-typed {w = w} {V = V} pb (typedᴿ T₀ eq t) =
  subst (λ A → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ A)
    (sym (renameᵗ-injective (toRenameᵗ-injective (ιʷ w))
      (trans (sym (pre≡ pb)) eq)))
    t

-- a body's types, after the shift to a new left name
open-wk : ∀ {Θ} (σ : Δ ⇒ˢ Θ) (A : Ty (suc Δ))
  → substᵗ ((＇ zero) •ˢ (λ Z → renameᵗ (toRenameᵗ wk↪ᵗ) (σ Z))) A
    ≡ substᵗ (extsᵗ σ) A

open-wk σ A = substᵗ-cong A pw
  where
  pw : ∀ Z → ((＇ zero) •ˢ (λ Z′ → renameᵗ (toRenameᵗ wk↪ᵗ) (σ Z′))) Z
    ≡ extsᵗ σ Z
  pw zero = refl
  pw (suc Z) = renameᵗ-wk-eq (σ Z)
