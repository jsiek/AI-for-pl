module proof.LR.ConvLemma where

-- File Charter:
--   * Helpers for the reveal and the conceal (`proof.LR.Reveal`,
--     `proof.LR.RevealSubst`): the right store's types and the right
--     conversion at them.
--   * `PreB`: a right type at hand has a preimage in the store.  The
--     right's conversions, terms and the types it runs at are in the
--     world's right store; the interpretations' right types are in the
--     scope.
--   * `RCΣ`: the right store binds the right's converted variable to its
--     representation, which types a converted function's argument when it
--     is converted back.
--   * How a right conversion (`RConv`) renames, and what it does to a type
--     (`replaceRC`), under binders and at new names.

import Data.List
open import Data.Product using (_,_; Σ-syntax; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; subst; sym;
  trans; _≢_; refl; cong₂)
open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; toRenameᵗ-∘)
  renaming (keep to keepᵗ)
open import proof.ImprecisionConsistency using (renameᵗ-injective;
  toRenameᵗ-injective)
open import Coercion
open import TyStore using () renaming (_∋_⦂_ to _∋Σ_⦂_)
open import CastTerms using (_⟨_⟩; Term; Value)
import CastTerms as CT
open import Data.Vec using (Vec; lookup; map)
open import Data.Fin using (zero; suc)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import proof.TypeInTermSubst using (toRename-id-eq; toRename-wk-eq;
  renameᵗ-wk-eq)
open import Reduction using (_—→_; β-id)
open import proof.LR.Precision
open import proof.LR.ConvSyntax
open import proof.LR.Monotone using (CohE-ty)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.StoreSteps using (stay; renameTy-id)
open import proof.LR.ConvBase using (RConv; renRConv; RSpot; revM; conM; _—→?_;
  stay; step)

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

-- a type the conversion leaves alone: the conversion is absent, or the
-- type is `★` or another store variable
RId : ∀ {Θ} → RConv Θ → Ty Θ → Set
RId {Θ} nothing T′ = ⊤
RId {Θ} (just (α′ , R′)) T′ =
  T′ ≡ ★ ⊎ Σ[ γ′ ∈ TyVar Θ ] (T′ ≡ ＇ γ′ × γ′ ≢ α′)

RId-ren : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) (rc : RConv Θ) {T} → RId rc T
  → RId (renRConv ρ rc) (renameᵗ (toRenameᵗ ρ) T)
RId-ren ρ nothing tt = tt
RId-ren ρ (just (α′ , R)) (inj₁ refl) = inj₁ refl
RId-ren ρ (just (α′ , R)) (inj₂ (γ′ , refl , ne)) =
  inj₂ (toRenameᵗ ρ γ′ , refl , λ eq → ne (toRenameᵗ-injective ρ eq))

-- at such a type, the conversion is an identity step
rstep : ∀ {Θ} (rc : RConv Θ) s′ {T′} → RId rc T′ → ∀ {V : Term Θ}
  → Value V → revM rc s′ T′ V —→? V
rstep nothing tt tt v = stay
rstep (just (α′ , R′)) s′ (inj₁ refl) v = step (β-id v)
rstep (just (α′ , R′)) s′ (inj₂ (γ′ , eq , ne)) {V} v =
  subst (λ M → M —→? V) (sym (⟨⟩-pk (rev-other s′ R′ eq ne)))
    (step (β-id v))

cstep : ∀ {Θ} (rc : RConv Θ) s′ {T′} → RId rc T′ → ∀ {V : Term Θ}
  → Value V → conM rc s′ T′ V —→? V
cstep nothing tt tt v = stay
cstep (just (α′ , R′)) s′ (inj₁ refl) v = step (β-id v)
cstep (just (α′ , R′)) s′ (inj₂ (γ′ , eq , ne)) {V} v =
  subst (λ M → M —→? V) (sym (⟨⟩-pk (con-other s′ R′ eq ne)))
    (step (β-id v))

------------------------------------------------------------------------
-- Store preimages of the right type
------------------------------------------------------------------------

replaceRC : ∀ {Θ} → RConv Θ → Ty Θ → Ty Θ
replaceRC nothing T = T
replaceRC (just (α′ , R)) T = replaceTy α′ R T

∀-inj : ∀ {Θ} {C C′ : Ty (suc Θ)} → `∀ C ≡ `∀ C′ → C ≡ C′
∀-inj refl = refl

-- replacing a variable in a substituted type
replace-substᵗ : ∀ {Δ′ Θ} (α′ : TyVar Θ) (R : Ty Θ) (σs σt : Δ′ ⇒ˢ Θ) B
  → (∀ Y → replaceTy α′ R (σs Y) ≡ σt Y)
  → replaceTy α′ R (substᵗ σs B) ≡ substᵗ σt B
replace-substᵗ α′ R σs σt B ty =
  trans (replaceTy-subst α′ R σs B) (substᵗ-cong B ty)

renRConv-id : ∀ {Θ} (rc : RConv Θ) → renRConv id↪ᵗ rc ≡ rc
renRConv-id nothing = refl
renRConv-id (just (α′ , R′)) =
  cong₂ (λ a b → just (a , b)) (toRename-id-eq α′) (renameTy-id R′)

replaceRC-ren : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) (rc : RConv Θ) T
  → replaceRC (renRConv ρ rc) (renameᵗ (toRenameᵗ ρ) T)
    ≡ renameᵗ (toRenameᵗ ρ) (replaceRC rc T)
replaceRC-ren ρ nothing T = refl
replaceRC-ren ρ (just (α′ , R)) T =
  sym (replaceTy-rename (toRenameᵗ ρ) (toRenameᵗ-injective ρ) α′ R T)

-- the right's conversion under a binder
sucRC : ∀ {Θ} → RConv Θ → RConv (suc Θ)
sucRC nothing = nothing
sucRC (just (α′ , R)) = just (suc α′ , ⇑ᵗ R)

sucRS : ∀ {Θ} (rc : RConv Θ) → RSpot rc → RSpot (sucRC rc)
sucRS nothing tt = tt
sucRS (just c) s′ = sucₛ s′

renRConv-wk : ∀ {Θ} (rc : RConv Θ) → renRConv wk↪ᵗ rc ≡ sucRC rc
renRConv-wk nothing = refl
renRConv-wk (just (α′ , R)) =
  cong₂ (λ a b → just (a , b)) (toRename-wk-eq α′) (renameᵗ-wk-eq R)

-- the new right name is not the right's converted variable
replaceRC-new : ∀ {Θ} (rc : RConv Θ)
  → replaceRC (renRConv wk↪ᵗ rc) (＇ zero) ≡ ＇ zero
replaceRC-new nothing = refl
replaceRC-new (just (α′ , R)) =
  replaceTy-other {X = toRenameᵗ wk↪ᵗ α′} (renameᵗ (toRenameᵗ wk↪ᵗ) R)
    (λ ())

RId-new : ∀ {Θ} (rc : RConv Θ) → RId (renRConv wk↪ᵗ rc) (＇ zero)
RId-new nothing = tt
RId-new (just (α′ , R)) = inj₂ (zero , refl , λ ())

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

-- a term typed at a store type's image in the scope has the store type
un-ι : ∀ {w : World} {T U V}
  → T ≡ renameᵗ (toRenameᵗ (ιʷ w)) U → Typedᴿ w T V
  → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ U
un-ι {w = w} {V = V} eq′ (typedᴿ T₀ eq t) =
  subst (λ A → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ A)
    (renameᵗ-injective (toRenameᵗ-injective (ιʷ w)) (trans (sym eq) eq′)) t

-- a typed term's store type is the preimage PreB gives
pre-typed : ∀ {Δ′} {w : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ B V}
  → PreB w Bs σ B → Typedᴿ w (substᵗ (lookup Bs) B) V
  → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ substᵗ σ B
pre-typed pb = un-ι (pre≡ pb)
