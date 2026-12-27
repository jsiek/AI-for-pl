module experimental.RuntimeImprecision.Extrinsic.TyAppReveal where

-- File Charter:
--   * `proof.LR.TyAppReveal` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Fin using (suc)
open import Data.Nat using (suc)
open import Data.Product using (_,_; _×_; Σ-syntax)
import Data.Vec as Vec
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym;
  trans)
open import Types
open import Consistency using (Env∼; _↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_)
  renaming (keep to keepᵗ)
open import proof.TypeInTermSubst using (toRename-id-eq)
open import proof.ImprecisionConsistency using (renameᵗ-injective;
  toRenameᵗ-injective)
open import Coercion
open import CastTerms using ($; Term; Value; _·_; _•; _⊕[_]_; _⟨_⟩; `_; blame;
  ƛ_; Λ_; ν:=_∙_⟨_⟩)
open import Reduction using (ν-step; ↠-refl; ↠-step)
open import proof.LR.Precision
import proof.LR.Semantic as Sem
open import proof.LR.Steps using (more; none)
open import proof.LR.World using (done; more)
open import proof.LR.Relation using (≺; ≻)
open import proof.LR.WorldProps using (∘↪-idˡ)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  renI-≡; ℰ-resp)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-anti-≺; ℰ-anti-≻)
open import proof.LR.ConvBase using (SealedBy; sealedL; sealedR; sealedR-inv)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

private
  variable
    Δ Δ′ Θ Θ′ : TyCtx

------------------------------------------------------------------------
-- The allocations
------------------------------------------------------------------------

-- the tags of the world with a new left name, along the left store's
-- embedding
okNew : ∀ (w : World) {Δ₁} (ρ : ΔR w ↪ᵗ Δ₁) t (π : ΔL w ↪ᵗ suc (ΔL w))
  → π ≡ wk↪ᵗ
  → ∀ X → newTags w ρ t (toRenameᵗ π X) ≡ renE π ρ (tag w X)
okNew w ρ t π refl X =
  cong (λ Y → renE wk↪ᵗ ρ (tag w Y)) (toRename-id-eq X)

-- only the left allocates: counted in `≺`, not in `≻`
νOnly≺ : ∀ n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (no : NewOnly w)
    (t : Entry (suc (ΔL w)) (ΔR w)) {Tl Vl Mr}
    {μL : Env∼ (suc (ΔL w))} {CL BL} {cL : μL ⊢ CL ⇝ BL}
  → Value Vl
  → ℰ ≺ n p (leftW w t) (δ ↑ᴼ no) ((Vl •) ⟨ cL ⟩) Mr
  → ℰ ≺ (suc n) p w δ (ν:= Tl ∙ Vl ⟨ cL ⟩) Mr
νOnly≺ n p w {δ} no t vl r =
  ℰ-anti-≺ p (more (ν-step vl) none) ↠-refl (done refl)
    (newTags w id↪ᵗ t) (okNew w id↪ᵗ t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≺ n p (leftW w t) (renI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ) r)

νOnly≻ : ∀ n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (no : NewOnly w)
    (t : Entry (suc (ΔL w)) (ΔR w)) {Tl Vl Mr}
    {μL : Env∼ (suc (ΔL w))} {CL BL} {cL : μL ⊢ CL ⇝ BL}
  → Value Vl
  → ℰ ≻ n p (leftW w t) (δ ↑ᴼ no) ((Vl •) ⟨ cL ⟩) Mr
  → ℰ ≻ n p w δ (ν:= Tl ∙ Vl ⟨ cL ⟩) Mr
νOnly≻ n p w {δ} no t vl r =
  ℰ-anti-≻ p (↠-step (ν-step vl) ↠-refl) none (done refl)
    (newTags w id↪ᵗ t) (okNew w id↪ᵗ t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≻ n p (leftW w t) (renI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ) r)

------------------------------------------------------------------------
-- Reading a new name's entry
------------------------------------------------------------------------

-- the left value of an entry is sealed
entrySealL : ∀ {d n} {w : World} {α A D Vl Vr}
  → ℰnt d n w (sealᴸ α A D) Vl Vr → sealedL α A (𝒟 d n w D) Vl Vr
entrySealL {Vl = V ⟨ s ⟩} r = r
entrySealL {Vl = ` x} ()
entrySealL {Vl = ƛ M} ()
entrySealL {Vl = L · M} ()
entrySealL {Vl = Λ M} ()
entrySealL {Vl = ν:= T ∙ L ⟨ c ⟩} ()
entrySealL {Vl = V •} ()
entrySealL {Vl = $ κ} ()
entrySealL {Vl = L ⊕[ op ] M} ()
entrySealL {Vl = blame} ()

-- the right value under a right seal is sealed at the store variable
sealSealR : ∀ {d n} {w : World} {D β B α B₀ Vl Vr}
  → toRenameᵗ (ιʷ w) α ≡ β → renameᵗ (toRenameᵗ (ιʷ w)) B₀ ≡ B
  → 𝒟 d n w (sealᴿ D β B) Vl Vr → sealedR α B₀ (𝒟 d n w D) Vl Vr
sealSealR {w = w} {Vr = W ⟨ _♯_ Y′ R′ ⟩} eα eR ((eY , eR′) , r) =
  (toRenameᵗ-injective (ιʷ w) (trans eY (sym eα)) ,
   renameᵗ-injective (toRenameᵗ-injective (ιʷ w)) (trans eR′ (sym eR))) , r
sealSealR {Vr = W ⟨ id a₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ c₀ ↦ d₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ ∀ᶜ c₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ c₀ ! ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ ？ c₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ ν̅ᶜ_ c₀ h₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ νᶜ_ c₀ h₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ bot-elim ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ bot-intro ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ _♭_ X₀ R₀ ⟩} eα eR (() , r)
sealSealR {Vr = ` x} eα eR ()
sealSealR {Vr = ƛ M} eα eR ()
sealSealR {Vr = L · M} eα eR ()
sealSealR {Vr = Λ M} eα eR ()
sealSealR {Vr = ν:= T ∙ L ⟨ c ⟩} eα eR ()
sealSealR {Vr = V •} eα eR ()
sealSealR {Vr = $ κ} eα eR ()
sealSealR {Vr = L ⊕[ op ] M} eα eR ()
sealSealR {Vr = blame} eα eR ()

-- the right value of a right seal, unsealed
sealᴿ-inv : ∀ d n (w : World) {D β B α B₀ Vl Vr}
  → toRenameᵗ (ιʷ w) α ≡ β → renameᵗ (toRenameᵗ (ιʷ w)) B₀ ≡ B
  → Value Vr → 𝒟 d n w (sealᴿ D β B) Vl Vr
  → Σ[ W ∈ Term (storeR w) ] (SealedBy α B₀ Vr W × 𝒟 d n w D Vl W)
sealᴿ-inv d n w {D} {α = α} {B₀} {Vl} {Vr} eα eR vr r =
  sealedR-inv {α = α} {B₀} {𝒟 d n w D} {Vl} {Vr}
    (sealSealR {d} {n} {w} {D} {α = α} {B₀} {Vl} {Vr} eα eR r)
