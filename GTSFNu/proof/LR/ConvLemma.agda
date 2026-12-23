module proof.LR.ConvLemma where

-- File Charter:
--   * The cases of the conversion lemma (notes/logrel-dgg.md, Section
--     6.9, item 5, and Section 7, "Conversions: design"): a cast by the
--     generated reveal coercion `〖 α , R ↑ B 〗` turns values related
--     with a variable X as a store variable α (sealed values) into
--     values related with X as its representation, and a cast by the
--     generated conceal coercion `makeConceal α R B` turns them back.
--     `ConvMain`, which assembled the induction on the precision
--     derivation from the cases here, is deleted, and no other module
--     uses the cases (notes/overview.md, "The conversion lemma");
--     `RevealSubst` and the cast lemma use the helpers.
--   * Modes: X paired and the right converts too (`m-pair`), only the
--     left converts (`m-left`), X dead (`m-dead`), or no variable is α
--     (`m-none`).
--   * Hypotheses (`ConvI`): X's two entries are tied by `SealI`.  Every
--     other variable is a store variable other than α on the left
--     (`varL`), is not the right's converted variable on the right
--     (`varR`), and has the same entry under both interpretations
--     (`leafO`).  An entry is read on demand, so at another variable
--     the conversion is an identity step.
--   * The right side (Section 7, "Design (W)"): its conversions, terms
--     and the types it runs at are in the world's right store; the
--     interpretations' right types are in the scope, and the hypotheses
--     carry store types `σs`, `σt` for them.  Only the right type at
--     hand needs store preimages (`PreB`), and only where the right
--     converts; where it does not, the two interpretations agree on it
--     (`PreM`).
--   * Typing: a function clause's right arguments are typed, so a
--     converted function converts its typed argument back
--     (`revTyped`, `conTyped`).  This needs the right store to bind
--     the right's converted variable to its representation (`RCΣ`, the
--     field `rcΣ`).
--   * The cases, each with a reveal and a conceal half: variables,
--     functions (`FunConv`), and the three `∀` clauses (`PairConv`,
--     `OnlyConv`, `DeadConv`).  A `∀` clause's body runs after a pure
--     `β-∀•` step on each side that converts, at the clause's new
--     names, where the hypotheses hold by `ConvI-pairW`, `ConvI-onlyW`
--     and `ConvI-deadW`.
--   * The left-only clause's case takes a slack g: the clause's stage
--     may exceed the bound by g (g = 1 for the guarded clause
--     `allOnlyG`, read through `allOnly`).

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _<_; s≤s; z≤n;
  _≤′_; ≤′-refl; ≤′-step; _+_)
open import Data.Nat.Properties using (n≤1+n; ≤-refl; ≤⇒≤′; ≤′⇒≤; ≤-trans;
  ≤-<-trans; <⇒≤)
import Data.List
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; toRenameᵗ-∘)
  renaming (keep to keepᵗ)
open import proof.TypeInTermSubst using (toRename-id-eq; toRename-wk-eq;
  renameᵗᵐ-preserves-Value; renameᵗ-wk-eq)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective;
  renameᵗ-injective)
open import Coercion
open import TyStore using () renaming (_∋_⦂_ to _∋Σ_⦂_)
open import proof.TypeSafety.Preservation using (reveal-valid;
  conceal-valid)
open import CastTerms using (Term; Value; _⟨_⟩; _·_; renameᵗᵐ; _•)
import CastTerms as CT
open import Reduction using (_—→_; β-id; seal-unseal; β-⇒; β-∀•)
open import proof.LR.Frame using (cast)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone
open import proof.LR.Expression
open import proof.LR.SubstLemma using (substᵗ-∘; to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.ConvSyntax
open import proof.LR.ConvBase
open import proof.LR.PrecisionUnique using (↔-unique)

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- Modes
------------------------------------------------------------------------

data CMode {Δ Δ′} (Φ : Corr Δ Δ′) (X : TyVar Δ) (ΘL ΘR : TyCtx) : Set where
  -- X is paired with Y, and the right converts its store variable α′
  m-pair : ∀ {Y} → Φ ∋ X ↔ Y → TyVar ΘR → CMode Φ X ΘL ΘR
  -- only the left converts; X is paired or left-only
  m-left : CMode Φ X ΘL ΘR
  -- X is dead
  m-dead : Φ ∋ X dead → CMode Φ X ΘL ΘR
  -- no variable is the converted one: the representation and the right
  -- side's conversion are given
  m-none : Ty ΘL → RConv ΘR → CMode Φ X ΘL ΘR

module _ {Φ : Corr Δ Δ′} {X : TyVar Δ} where

  -- the left representation
  repM : CMode Φ X ΘL ΘR → (Δ ⇒ˢ ΘL) → Ty ΘL
  repM (m-pair x α′) σ = σ X
  repM m-left σ = σ X
  repM (m-dead x) σ = σ X
  repM (m-none R rc) σ = R

  -- the right side's conversion
  rconv : CMode Φ X ΘL ΘR → (Δ′ ⇒ˢ ΘR) → RConv ΘR
  rconv (m-pair {Y = Y} x α′) σ = just (α′ , σ Y)
  rconv m-left σ = nothing
  rconv (m-dead x) σ = nothing
  rconv (m-none R rc) σ = rc

  -- the variables that are not converted
  Other : CMode Φ X ΘL ΘR → TyVar Δ → Set
  Other (m-pair x α′) Z = Z ≢ X
  Other m-left Z = Z ≢ X
  Other (m-dead x) Z = Z ≢ X
  Other (m-none R rc) Z = ⊤

  CMode-↑ : ∀ {ΘL′ ΘR′} → ΘL ↪ᵗ ΘL′ → ΘR ↪ᵗ ΘR′ → CMode Φ X ΘL ΘR
    → CMode Φ X ΘL′ ΘR′
  CMode-↑ ρL ρR (m-pair x α′) = m-pair x (toRenameᵗ ρR α′)
  CMode-↑ ρL ρR m-left = m-left
  CMode-↑ ρL ρR (m-dead x) = m-dead x
  CMode-↑ ρL ρR (m-none R rc) =
    m-none (renameᵗ (toRenameᵗ ρL) R) (renRConv ρR rc)

  repM-↑ : ∀ {ΘL′ ΘR′} (ρL : ΘL ↪ᵗ ΘL′) (ρR : ΘR ↪ᵗ ΘR′)
      (m : CMode Φ X ΘL ΘR) σ
    → repM (CMode-↑ ρL ρR m) (λ Z → renameᵗ (toRenameᵗ ρL) (σ Z))
      ≡ renameᵗ (toRenameᵗ ρL) (repM m σ)
  repM-↑ ρL ρR (m-pair x α′) σ = refl
  repM-↑ ρL ρR m-left σ = refl
  repM-↑ ρL ρR (m-dead x) σ = refl
  repM-↑ ρL ρR (m-none R rc) σ = refl

  rconv-↑ : ∀ {ΘL′ ΘR′} (ρL : ΘL ↪ᵗ ΘL′) (ρR : ΘR ↪ᵗ ΘR′)
      (m : CMode Φ X ΘL ΘR) σ
    → rconv (CMode-↑ ρL ρR m) (λ Y → renameᵗ (toRenameᵗ ρR) (σ Y))
      ≡ renRConv ρR (rconv m σ)
  rconv-↑ ρL ρR (m-pair x α′) σ = refl
  rconv-↑ ρL ρR m-left σ = refl
  rconv-↑ ρL ρR (m-dead x) σ = refl
  rconv-↑ ρL ρR (m-none R rc) σ = refl

-- under a binder
CMode-pair : ∀ {Φ : Corr Δ Δ′} {X} → CMode Φ X ΘL ΘR
  → CMode (pair Φ) (suc X) ΘL ΘR
CMode-pair (m-pair x α′) = m-pair (↔-pair x) α′
CMode-pair m-left = m-left
CMode-pair (m-dead x) = m-dead (dead-pair x)
CMode-pair (m-none R rc) = m-none R rc

CMode-only : ∀ {Φ : Corr Δ Δ′} {X} → CMode Φ X ΘL ΘR
  → CMode (only Φ) (suc X) ΘL ΘR
CMode-only (m-pair x α′) = m-pair (↔-only x) α′
CMode-only m-left = m-left
CMode-only (m-dead x) = m-dead (dead-only x)
CMode-only (m-none R rc) = m-none R rc

CMode-dead : ∀ {Φ : Corr Δ Δ′} {X} → CMode Φ X ΘL ΘR
  → CMode (dead Φ) (suc X) ΘL ΘR
CMode-dead (m-pair x α′) = m-pair (↔-dead x) α′
CMode-dead m-left = m-left
CMode-dead (m-dead x) = m-dead (dead-dead x)
CMode-dead (m-none R rc) = m-none R rc

-- The conceal's bound: strict when the counted side converts (`ConB`),
-- because the converted variable's seal hypothesis is read below the
-- bound; in mode none no variable is converted, and the bound is not
-- strict.
isNone : ∀ {Φ : Corr Δ Δ′} {X} → CMode Φ X ΘL ΘR → Bool
isNone (m-pair x α′) = false
isNone m-left = false
isNone (m-dead x) = false
isNone (m-none R rc) = true

ConMb : ∀ {Θ} → Dir → Bool → RConv Θ → ℕ → ℕ → Set
ConMb d false rc k N = ConB d rc k N
ConMb d true rc k N = k ≤ N

ConM : ∀ {Φ : Corr Δ Δ′} {X} → Dir → CMode Φ X ΘL ΘR → RConv ΘR → ℕ → ℕ
  → Set
ConM d m rc k N = ConMb d (isNone m) rc k N

ConB-lt : ∀ {Θ} d (rc : RConv Θ) {k N} → k < N → ConB d rc k N
ConB-lt ≺ rc lt = lt
ConB-lt ≻ nothing lt = <⇒≤ lt
ConB-lt ≻ (just c) lt = lt

module _ {Θ} (d : Dir) where

  ConMb-≤ : ∀ b (rc : RConv Θ) {k N} → ConMb d b rc k N → k ≤ N
  ConMb-≤ false rc cb = ConB-≤ d rc cb
  ConMb-≤ true rc cb = cb

  ConMb-down : ∀ b (rc : RConv Θ) {k n N} → k ≤ n → ConMb d b rc n N
    → ConMb d b rc k N
  ConMb-down false rc le cb = ConB-down d rc le cb
  ConMb-down true rc le cb = ≤-trans le cb

  ConMb-lt : ∀ b (rc : RConv Θ) {k N} → k < N → ConMb d b rc k N
  ConMb-lt false rc lt = ConB-lt d rc lt
  ConMb-lt true rc lt = <⇒≤ lt

  ConB→ConMb : ∀ b (rc : RConv Θ) {k N} → ConB d rc k N
    → ConMb d b rc k N
  ConB→ConMb false rc cb = cb
  ConB→ConMb true rc cb = ConB-≤ d rc cb

-- in `≺` the bound does not depend on the right side
ConMb-≺ : ∀ {Θ Θ′} b (rc : RConv Θ) (rc′ : RConv Θ′) {k N}
  → ConMb ≺ b rc k N → ConMb ≺ b rc′ k N
ConMb-≺ false rc rc′ cb = cb
ConMb-≺ true rc rc′ cb = cb

-- one stage down, any right side
ConMb-pred : ∀ {Θ Θ′} d b (rc : RConv Θ) (rc′ : RConv Θ′) {k N}
  → ConMb d b rc (suc k) N → ConMb d b rc′ k N
ConMb-pred d true rc rc′ cb = ≤-trans (n≤1+n _) cb
ConMb-pred ≺ false rc rc′ cb = ≤-<-trans (n≤1+n _) cb
ConMb-pred ≻ false nothing rc′ cb = ConB-lt ≻ rc′ cb
ConMb-pred ≻ false (just c) rc′ cb =
  ConB-lt ≻ rc′ (≤-<-trans (n≤1+n _) cb)

-- moving a conceal's bound to another right side
ConMb-ren : ∀ {Θ Θ′} d b (ρ : Θ ↪ᵗ Θ′) (rc : RConv Θ) {k N}
  → ConMb d b rc k N → ConMb d b (renRConv ρ rc) k N
ConMb-ren d false ρ rc cb = ConB-ren d ρ rc cb
ConMb-ren d true ρ rc cb = cb

ConMb-cast : ∀ {Θ Θ′} d b {k N} → ConMb {Θ} d b nothing k N
  → ConMb {Θ′} d b nothing k N
ConMb-cast ≺ false cb = cb
ConMb-cast ≻ false cb = cb
ConMb-cast d true cb = cb

module _ {Φ : Corr Δ Δ′} {X : TyVar Δ} where

  isNone-↑ : ∀ {ΘL′ ΘR′} (ρL : ΘL ↪ᵗ ΘL′) (ρR : ΘR ↪ᵗ ΘR′)
      (m : CMode Φ X ΘL ΘR) → isNone (CMode-↑ ρL ρR m) ≡ isNone m
  isNone-↑ ρL ρR (m-pair x α′) = refl
  isNone-↑ ρL ρR m-left = refl
  isNone-↑ ρL ρR (m-dead x) = refl
  isNone-↑ ρL ρR (m-none R rc) = refl

  isNone-pair : (m : CMode Φ X ΘL ΘR) → isNone (CMode-pair m) ≡ isNone m
  isNone-pair (m-pair x α′) = refl
  isNone-pair m-left = refl
  isNone-pair (m-dead x) = refl
  isNone-pair (m-none R rc) = refl

  isNone-only : (m : CMode Φ X ΘL ΘR) → isNone (CMode-only m) ≡ isNone m
  isNone-only (m-pair x α′) = refl
  isNone-only m-left = refl
  isNone-only (m-dead x) = refl
  isNone-only (m-none R rc) = refl

  isNone-dead : (m : CMode Φ X ΘL ΘR) → isNone (CMode-dead m) ≡ isNone m
  isNone-dead (m-pair x α′) = refl
  isNone-dead m-left = refl
  isNone-dead (m-dead x) = refl
  isNone-dead (m-none R rc) = refl

  -- the bound of a mode moved to a future, at a lower stage
  ConM-↑ : ∀ d {ΘL′ ΘR′} (ρL : ΘL ↪ᵗ ΘL′) (ρR : ΘR ↪ᵗ ΘR′)
      (m : CMode Φ X ΘL ΘR) {rc rc′} → rc′ ≡ renRConv ρR rc
    → ∀ {k n N} → k ≤ n → ConM d m rc n N
    → ConM d (CMode-↑ ρL ρR m) rc′ k N
  ConM-↑ d ρL ρR m {rc} eq le cb =
    subst (λ b → ConMb d b _ _ _) (sym (isNone-↑ ρL ρR m))
      (subst (λ c → ConMb d (isNone m) c _ _) (sym eq)
        (ConMb-ren d (isNone m) ρR rc
          (ConMb-down d (isNone m) rc le cb)))


------------------------------------------------------------------------
-- The right side's conversion
------------------------------------------------------------------------

-- the right store binds the right's converted variable to its
-- representation
RCΣ : (w : World) → RConv (storeR w) → Set
RCΣ w nothing = ⊤
RCΣ w (just (α′ , R)) = ΣR w ∋Σ α′ ⦂ R

RCΣ-ren : ∀ {w w′ : World} (e : w′ ⊒ w) (rc : RConv (storeR w))
  → RCΣ w rc → RCΣ w′ (renRConv (ρS e) rc)
RCΣ-ren e nothing tt = tt
RCΣ-ren e (just (α′ , R)) x = ΣR⊒ e x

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

-- a store type in the scope
ιT : (w : World) → Ty (storeR w) → Ty (ΔR w)
ιT w = renameᵗ (toRenameᵗ (ιʷ w))

------------------------------------------------------------------------
-- Store preimages of the right type
------------------------------------------------------------------------

replaceRC : ∀ {Θ} → RConv Θ → Ty Θ → Ty Θ
replaceRC nothing T = T
replaceRC (just (α′ , R)) T = replaceTy α′ R T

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
-- substitution ρ (an interpretation's `δr`).  Only the right type at
-- hand needs one: an interpretation's other right types may name
-- reserved scope variables.
record PreB {Δ′} (w : World) (ρ : Δ′ ⇒ˢ ΔR w) (σ : Δ′ ⇒ˢ storeR w)
    (B : Ty Δ′) : Set where
  constructor preB
  field
    pre≡ : substᵗ ρ B ≡ renameᵗ (toRenameᵗ (ιʷ w)) (substᵗ σ B)

open PreB public

-- for both interpretations of the hypotheses
record PreS {Δ Δ′} (w : World) (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w))
    (σs σt : Δ′ ⇒ˢ storeR w) (B : Ty Δ′) : Set where
  constructor _,ᵖ_
  field
    pS : PreB w (δr δs) σs B
    pT : PreB w (δr δt) σt B

open PreS public

PreB-↑ : ∀ {Δ′} {w w′ : World} {ρ : Δ′ ⇒ˢ ΔR w} {σ B}
  → PreB w ρ σ B → (e : w′ ⊒ w)
  → PreB w′ (λ Y → renameᵗ (toRenameᵗ (ρR e)) (ρ Y)) (σ ↑ˢ e) B
pre≡ (PreB-↑ {w′ = w′} {ρ} {σ} {B} h e) =
  trans (sym (renameᵗ-subst (toRenameᵗ (ρR e)) ρ B))
    (trans (cong (renameᵗ (toRenameᵗ (ρR e))) (pre≡ h))
      (trans (coh-ty e (substᵗ σ B))
        (cong (renameᵗ (toRenameᵗ (ιʷ w′)))
          (renameᵗ-subst (toRenameᵗ (ρS e)) σ B))))

PreS-↑ : ∀ {Δ Δ′} {w w′ : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt B}
  → PreS w δs δt σs σt B → (e : w′ ⊒ w)
  → PreS w′ (δs ↑ᴵ e) (δt ↑ᴵ e) (σs ↑ˢ e) (σt ↑ˢ e) B
PreS-↑ (ps ,ᵖ pt) e = PreB-↑ ps e ,ᵖ PreB-↑ pt e

module _ {Δ′} {w : World} {ρ : Δ′ ⇒ˢ ΔR w} {σ : Δ′ ⇒ˢ storeR w} where

  private
    ⇒-inj₁ : ∀ {Θ} {A A′ B B′ : Ty Θ} → A ⇒ B ≡ A′ ⇒ B′ → A ≡ A′
    ⇒-inj₁ refl = refl
    ⇒-inj₂ : ∀ {Θ} {A A′ B B′ : Ty Θ} → A ⇒ B ≡ A′ ⇒ B′ → B ≡ B′
    ⇒-inj₂ refl = refl

  PreB-⇒₁ : ∀ {A B} → PreB w ρ σ (A ⇒ B) → PreB w ρ σ A
  pre≡ (PreB-⇒₁ h) = ⇒-inj₁ (pre≡ h)

  PreB-⇒₂ : ∀ {A B} → PreB w ρ σ (A ⇒ B) → PreB w ρ σ B
  pre≡ (PreB-⇒₂ h) = ⇒-inj₂ (pre≡ h)

  -- the body of a `∀` type, under the store substitution
  PreB-body : ∀ B → PreB w ρ σ (`∀ B)
    → substᵗ (extsᵗ ρ) B
      ≡ renameᵗ (toRenameᵗ (keepᵗ (ιʷ w))) (substᵗ (extsᵗ σ) B)
  PreB-body B h =
    trans (∀-inj (pre≡ h)) (renameᵗ-cong (substᵗ (extsᵗ σ) B) keep-ext)
    where
    ∀-inj : ∀ {Θ} {C C′ : Ty (suc Θ)} → `∀ C ≡ `∀ C′ → C ≡ C′
    ∀-inj refl = refl
    keep-ext : ∀ X → extᵗ (toRenameᵗ (ιʷ w)) X
      ≡ toRenameᵗ (keepᵗ (ιʷ w)) X
    keep-ext zero = refl
    keep-ext (suc X) = refl

  -- the body of a `∀` type, its variable at a store type T′
  PreB-ext : ∀ B → PreB w ρ σ (`∀ B) → (T′ : Ty (storeR w))
    → PreB w (renameᵗ (toRenameᵗ (ιʷ w)) T′ •ˢ ρ) (T′ •ˢ σ) B
  pre≡ (PreB-ext B h T′) =
    trans (sym (open-ext ρ (renameᵗ ι T′)))
      (trans (cong (substᵗ (singleSubᵗ (renameᵗ ι T′))) (PreB-body B h))
        (trans (substᵗ-rename (singleSubᵗ (renameᵗ ι T′))
                 (toRenameᵗ (keepᵗ (ιʷ w))) C)
          (trans (substᵗ-cong C pw)
            (trans (sym (renameᵗ-subst ι (singleSubᵗ T′) C))
              (cong (renameᵗ ι) (open-ext σ T′))))))
    where
    ι = toRenameᵗ (ιʷ w)
    C = substᵗ (extsᵗ σ) B
    open-ext : ∀ {Θ} (τ : Δ′ ⇒ˢ Θ) (U : Ty Θ)
      → substᵗ (singleSubᵗ U) (substᵗ (extsᵗ τ) B) ≡ substᵗ (U •ˢ τ) B
    open-ext τ U = trans (substᵗ-∘ (singleSubᵗ U) (extsᵗ τ) B)
      (substᵗ-cong B λ { zero → refl ; (suc Y) → shift-openᵗ (τ Y) U })
    pw : ∀ X → singleSubᵗ (renameᵗ ι T′) (toRenameᵗ (keepᵗ (ιʷ w)) X)
      ≡ renameᵗ ι (singleSubᵗ T′ X)
    pw zero = refl
    pw (suc X) = refl

module _ {Δ Δ′} {w : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt : Δ′ ⇒ˢ storeR w} where

  PreS-⇒₁ : ∀ {A B} → PreS w δs δt σs σt (A ⇒ B) → PreS w δs δt σs σt A
  PreS-⇒₁ (ps ,ᵖ pt) = PreB-⇒₁ ps ,ᵖ PreB-⇒₁ pt

  PreS-⇒₂ : ∀ {A B} → PreS w δs δt σs σt (A ⇒ B) → PreS w δs δt σs σt B
  PreS-⇒₂ (ps ,ᵖ pt) = PreB-⇒₂ ps ,ᵖ PreB-⇒₂ pt

∀-inj : ∀ {Θ} {C C′ : Ty (suc Θ)} → `∀ C ≡ `∀ C′ → C ≡ C′
∀-inj refl = refl

-- two scope substitutions agree on the right type B, in a future and
-- under a binder at T
module _ {Δ′ Θ} {ρs ρt : Δ′ ⇒ˢ Θ} where

  Agree-↑ : ∀ {Θ′} (π : Θ ⇒ʳ Θ′) B → substᵗ ρs B ≡ substᵗ ρt B
    → substᵗ (λ Y → renameᵗ π (ρs Y)) B ≡ substᵗ (λ Y → renameᵗ π (ρt Y)) B
  Agree-↑ π B a =
    trans (sym (renameᵗ-subst π ρs B))
      (trans (cong (renameᵗ π) a) (renameᵗ-subst π ρt B))

  Agree-ext : ∀ B → substᵗ ρs (`∀ B) ≡ substᵗ ρt (`∀ B) → ∀ T
    → substᵗ (T •ˢ ρs) B ≡ substᵗ (T •ˢ ρt) B
  Agree-ext B a T =
    trans (sym (open-ext ρs))
      (trans (cong (substᵗ (singleSubᵗ T)) (∀-inj a)) (open-ext ρt))
    where
    open-ext : ∀ (τ : Δ′ ⇒ˢ Θ)
      → substᵗ (singleSubᵗ T) (substᵗ (extsᵗ τ) B) ≡ substᵗ (T •ˢ τ) B
    open-ext τ = trans (substᵗ-∘ (singleSubᵗ T) (extsᵗ τ) B)
      (substᵗ-cong B λ { zero → refl ; (suc Y) → shift-openᵗ (τ Y) T })

-- what the lemma's right side needs of the right type B: when the
-- right does not convert, the two interpretations agree on B; when it
-- converts, B has store preimages under both
record PreM {Δ Δ′} (w : World) (rc : RConv (storeR w))
    (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)) (σs σt : Δ′ ⇒ˢ storeR w)
    (B : Ty Δ′) : Set where
  field
    pNo : rc ≡ nothing → substᵗ (δr δs) B ≡ substᵗ (δr δt) B
    pJust : ∀ {c} → rc ≡ just c → PreS w δs δt σs σt B

open PreM public

module _ {Δ Δ′} {w : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt : Δ′ ⇒ˢ storeR w} {B : Ty Δ′} where

  PreM-just : ∀ {rc c} → rc ≡ just c → PreS w δs δt σs σt B
    → PreM w rc δs δt σs σt B
  pNo (PreM-just refl ps) ()
  pJust (PreM-just eq ps) eq′ = ps

  PreM-nothing : ∀ {rc} → rc ≡ nothing
    → substᵗ (δr δs) B ≡ substᵗ (δr δt) B → PreM w rc δs δt σs σt B
  pNo (PreM-nothing eq a) eq′ = a
  pJust (PreM-nothing refl a) ()

  -- interpretations with the same right types
  PreM-re : ∀ {rc Δ₁} {δs′ δt′ : Interp Δ₁ Δ′ (ΔL w) (ΔR w)}
    → δr δs′ ≡ δr δs → δr δt′ ≡ δr δt → PreM w rc δs δt σs σt B
    → PreM w rc δs′ δt′ σs σt B
  pNo (PreM-re es et h) eq =
    subst₂ (λ a b → substᵗ a B ≡ substᵗ b B) (sym es) (sym et) (pNo h eq)
  pJust (PreM-re es et h) eq =
    subst (λ a → PreB w a σs B) (sym es) (pS (pJust h eq)) ,ᵖ
    subst (λ a → PreB w a σt B) (sym et) (pT (pJust h eq))

PreM-↑ : ∀ {Δ Δ′} {w w′ : World} {rc} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt B}
  → PreM w rc δs δt σs σt B → (e : w′ ⊒ w) → ∀ {rc′}
  → rc′ ≡ renRConv (ρS e) rc
  → PreM w′ rc′ (δs ↑ᴵ e) (δt ↑ᴵ e) (σs ↑ˢ e) (σt ↑ˢ e) B
pNo (PreM-↑ {rc = nothing} {B = B} h e eq) eq′ =
  Agree-↑ (toRenameᵗ (ρR e)) B (pNo h refl)
pNo (PreM-↑ {rc = just c} h e refl) ()
pJust (PreM-↑ {rc = nothing} h e refl) ()
pJust (PreM-↑ {rc = just c} h e eq) eq′ = PreS-↑ (pJust h refl) e

module _ {Δ Δ′} {w : World} {rc : RConv (storeR w)}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt : Δ′ ⇒ˢ storeR w} where

  private
    ⇒-inj₁ : ∀ {Θ} {A A′ B B′ : Ty Θ} → A ⇒ B ≡ A′ ⇒ B′ → A ≡ A′
    ⇒-inj₁ refl = refl
    ⇒-inj₂ : ∀ {Θ} {A A′ B B′ : Ty Θ} → A ⇒ B ≡ A′ ⇒ B′ → B ≡ B′
    ⇒-inj₂ refl = refl

  PreM-⇒₁ : ∀ {A B} → PreM w rc δs δt σs σt (A ⇒ B)
    → PreM w rc δs δt σs σt A
  pNo (PreM-⇒₁ h) eq = ⇒-inj₁ (pNo h eq)
  pJust (PreM-⇒₁ h) eq = PreS-⇒₁ (pJust h eq)

  PreM-⇒₂ : ∀ {A B} → PreM w rc δs δt σs σt (A ⇒ B)
    → PreM w rc δs δt σs σt B
  pNo (PreM-⇒₂ h) eq = ⇒-inj₂ (pNo h eq)
  pJust (PreM-⇒₂ h) eq = PreS-⇒₂ (pJust h eq)

------------------------------------------------------------------------
-- The right's conversions keep right terms typed
------------------------------------------------------------------------

-- a typed term's store type is the preimage PreB gives
pre-typed : ∀ {Δ′} {w : World} {ρ : Δ′ ⇒ˢ ΔR w} {σ B V}
  → PreB w ρ σ B → Typedᴿ w (substᵗ ρ B) V
  → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ substᵗ σ B
pre-typed {w = w} {V = V} pb (typedᴿ T₀ eq t) =
  subst (λ A → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ A)
    (sym (renameᵗ-injective (toRenameᵗ-injective (ιʷ w))
      (trans (sym (pre≡ pb)) eq)))
    t

-- replacing a variable in a substituted type
replace-substᵗ : ∀ {Δ′ Θ} (α′ : TyVar Θ) (R : Ty Θ) (σs σt : Δ′ ⇒ˢ Θ) B
  → (∀ Y → replaceTy α′ R (σs Y) ≡ σt Y)
  → replaceTy α′ R (substᵗ σs B) ≡ substᵗ σt B
replace-substᵗ α′ R σs σt B ty =
  trans (replaceTy-subst α′ R σs B) (substᵗ-cong B ty)

module _ {Δ Δ′} {w : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt : Δ′ ⇒ˢ storeR w} where

  revTyped : ∀ (rc : RConv (storeR w)) s′ B {V} → RCΣ w rc
    → (∀ Y → replaceRC rc (σs Y) ≡ σt Y) → PreM w rc δs δt σs σt B
    → Typedᴿ w (substᵗ (δr δs) B) V
    → Typedᴿ w (substᵗ (δr δt) B) (revM rc s′ (substᵗ σs B) V)
  revTyped nothing tt B rs ty pm t = Typedᴿ-≡ (pNo pm refl) t
  revTyped (just (α′ , R)) s′ B {V} rs ty pm t =
    typedᴿ (substᵗ σt B) (pre≡ (pT ps))
      (subst (λ A → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩
                      CT.⊢ V ⟨ rev s′ R (substᵗ σs B) ⟩ ⦂ A)
        (replace-substᵗ α′ R σs σt B ty)
        (CT.⊢⟨⟩ (pre-typed (pS ps) t) (rev s′ R (substᵗ σs B))
          (reveal-valid {μ = spotᵐ s′} (substᵗ σs B) ⦃ spot‼ s′ ⦄ rs)))
    where
    ps = pJust pm refl

  conTyped : ∀ (rc : RConv (storeR w)) s′ B {V} → RCΣ w rc
    → (∀ Y → replaceRC rc (σs Y) ≡ σt Y) → PreM w rc δs δt σs σt B
    → Typedᴿ w (substᵗ (δr δt) B) V
    → Typedᴿ w (substᵗ (δr δs) B) (conM rc s′ (substᵗ σs B) V)
  conTyped nothing tt B rs ty pm t = Typedᴿ-≡ (sym (pNo pm refl)) t
  conTyped (just (α′ , R)) s′ B {V} rs ty pm t =
    typedᴿ (substᵗ σs B) (pre≡ (pS ps))
      (CT.⊢⟨⟩
        (subst (λ A → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ A)
          (sym (replace-substᵗ α′ R σs σt B ty))
          (pre-typed (pT ps) t))
        (con s′ R (substᵗ σs B))
        (conceal-valid {μ = spotᵐ s′} (substᵗ σs B) ⦃ spot‼ s′ ⦄ rs))
    where
    ps = pJust pm refl

  -- where the right does not convert
  noTypedR : ∀ B {V} → PreM w nothing δs δt σs σt B
    → Typedᴿ w (substᵗ (δr δs) B) V → Typedᴿ w (substᵗ (δr δt) B) V
  noTypedR B pm t = Typedᴿ-≡ (pNo pm refl) t

  noTypedC : ∀ B {V} → PreM w nothing δs δt σs σt B
    → Typedᴿ w (substᵗ (δr δt) B) V → Typedᴿ w (substᵗ (δr δs) B) V
  noTypedC B pm t = Typedᴿ-≡ (sym (pNo pm refl)) t

↑ˢ-trans : ∀ {Δ′} {w w′ w″ : World} (σ : Δ′ ⇒ˢ storeR w) (e′ : w″ ⊒ w′)
    (e : w′ ⊒ w) Y
  → ((σ ↑ˢ e) ↑ˢ e′) Y ≡ (σ ↑ˢ ⊒-trans e′ e) Y
↑ˢ-trans σ e′ e Y = renameTy-∘ (ρS e′) (ρS e) (σ Y)


-- the body of a `∀` right type, its variable at a store type T′
PreM-body : ∀ {Δ Δ′} {w : World} {rc rc₁ : RConv (storeR w)}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt B} {T : Ty (ΔL w)}
    {l : Entry (ΔL w) (ΔR w)}
  → PreM w rc δs δt σs σt (`∀ B) → rc₁ ≡ rc → (T′ : Ty (storeR w))
  → PreM w rc₁ (extPairI T (ιT w T′) l δs) (extPairI T (ιT w T′) l δt)
      (T′ •ˢ σs) (T′ •ˢ σt) B
pNo (PreM-body {w = w} {B = B} h refl T′) eq =
  Agree-ext B (pNo h eq) (ιT w T′)
pJust (PreM-body {B = B} h refl T′) eq =
  PreB-ext B (pS (pJust h eq)) T′ ,ᵖ PreB-ext B (pT (pJust h eq)) T′

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} where

  -- the converted variable's types under the source substitutions (the
  -- left one, and the right store one)
  SelfI : ∀ {ΘL ΘR} → CMode Φ X ΘL ΘR → TyVar ΘL
    → (Δ ⇒ˢ ΘL) → (Δ′ ⇒ˢ ΘR) → Set
  SelfI (m-pair {Y = Y} x α′) α σl σs = σl X ≡ ＇ α × σs Y ≡ ＇ α′
  SelfI m-left α σl σs = σl X ≡ ＇ α
  SelfI (m-dead x) α σl σs = σl X ≡ ＇ α
  SelfI (m-none R rc) α σl σs = ⊤

  -- X's entries, in every future: the converted side's entry (δs)
  -- holds of sealed values whose contents the target entry (δt)
  -- relates; the right seals at the store type σt Y
  SealI : Dir → ℕ → (w : World) → CMode Φ X (ΔL w) (storeR w)
    → TyVar (ΔL w) → (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w))
    → Δ′ ⇒ˢ storeR w → Set₁
  SealI d N w (m-pair {Y = Y} x α′) α δs δt σt =
    (∀ {w′} (e : w′ ⊒ w) {k} → 0 < k → k ≤ N → ∀ {Vl Vr}
       → entry d k w′ (leaf (δs ↑ᴵ e) X) Vl Vr
       → sealedL (toRenameᵗ (ρL e) α) (δl (δt ↑ᴵ e) X)
           (sealedR (toRenameᵗ (ρS e) α′) ((σt ↑ˢ e) Y)
             (entry d (pred k) w′ (leaf (δt ↑ᴵ e) X))) Vl Vr)
    × (∀ {w′} (e : w′ ⊒ w) {k} → 0 < k → k < N
       → (s : Spot (toRenameᵗ (ρL e) α)) (s′ : Spot (toRenameᵗ (ρS e) α′))
       → ∀ {Wl Wr} → entry d k w′ (leaf (δt ↑ᴵ e) X) Wl Wr
       → entry d k w′ (leaf (δs ↑ᴵ e) X)
           (Wl ⟨ sealᶜ s (δl (δt ↑ᴵ e) X) ⟩)
           (Wr ⟨ sealᶜ s′ ((σt ↑ˢ e) Y) ⟩))
  SealI d N w m-left α δs δt σt =
    (∀ {w′} (e : w′ ⊒ w) {k} → 0 < k → k ≤ N → ∀ {Vl Vr}
       → entry d k w′ (leaf (δs ↑ᴵ e) X) Vl Vr
       → sealedL (toRenameᵗ (ρL e) α) (δl (δt ↑ᴵ e) X)
           (entry d (onlyStage d k) w′ (leaf (δt ↑ᴵ e) X)) Vl Vr)
    × (∀ {w′} (e : w′ ⊒ w) {k} → 0 < k → onlyBelow d k N
       → (s : Spot (toRenameᵗ (ρL e) α))
       → ∀ {Wl Vr} → entry d k w′ (leaf (δt ↑ᴵ e) X) Wl Vr
       → entry d k w′ (leaf (δs ↑ᴵ e) X)
           (Wl ⟨ sealᶜ s (δl (δt ↑ᴵ e) X) ⟩) Vr)
  SealI d N w (m-dead x) α δs δt σt = ⊤₁
  SealI d N w (m-none R rc) α δs δt σt = ⊤₁

  -- σs, σt: the store preimages of δs's and δt's right types
  record ConvI (d : Dir) (N : ℕ) (w : World)
      (m : CMode Φ X (ΔL w) (storeR w)) (α : TyVar (ΔL w))
      (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w))
      (σs σt : Δ′ ⇒ˢ storeR w) : Set₁ where
    field
      selfI : SelfI m α (δl δs) σs
      tyL : ∀ Z → replaceTy α (repM m (δl δt)) (δl δs Z) ≡ δl δt Z
      tyR : ∀ Y′ → replaceRC (rconv m σt) (σs Y′) ≡ σt Y′
      rcΣ : RCΣ w (rconv m σt)
      leafO : ∀ Z → Other m Z → leaf δs Z ≡ leaf δt Z
      varL : ∀ Z → Other m Z → RId (just (α , repM m (δl δt))) (δl δs Z)
      varR : ∀ {Z Y′} → Φ ∋ Z ↔ Y′ → Other m Z
        → RId (rconv m σt) (σs Y′)
      sealI : SealI d N w m α δs δt σt

  open ConvI public

------------------------------------------------------------------------
-- Equations on conversions and right sides
------------------------------------------------------------------------

-- a generated coercion at a spot moved along a variable equation
⟨rev⟩-≡ : ∀ {Θ} {V : Term Θ} {α α′ : TyVar Θ} (eq : α ≡ α′)
    (s : Spot α′) {R R′ T T′}
  → R ≡ R′ → T ≡ T′ → V ⟨ rev (moveₛ (sym eq) s) R T ⟩ ≡ V ⟨ rev s R′ T′ ⟩
⟨rev⟩-≡ refl s refl refl = refl

⟨con⟩-≡ : ∀ {Θ} {V : Term Θ} {α α′ : TyVar Θ} (eq : α ≡ α′)
    (s : Spot α′) {R R′ T T′}
  → R ≡ R′ → T ≡ T′ → V ⟨ con (moveₛ (sym eq) s) R T ⟩ ≡ V ⟨ con s R′ T′ ⟩
⟨con⟩-≡ refl s refl refl = refl

⟨seal⟩-≡ : ∀ {Θ} {V : Term Θ} {α α′ : TyVar Θ} (eq : α ≡ α′)
    (s : Spot α′) {R R′}
  → R ≡ R′ → V ⟨ sealᶜ (moveₛ (sym eq) s) R ⟩ ≡ V ⟨ sealᶜ s R′ ⟩
⟨seal⟩-≡ refl s refl = refl

-- the same, renamed
⟨rev⟩-ren : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) {V : Term Θ′} {α α′ : TyVar Θ}
    (eq : α ≡ α′) (s : Spot α′) {R R′ T T′}
  → R ≡ R′ → T ≡ T′
  → V ⟨ renameᵐ⇝ ρ (rev (moveₛ (sym eq) s) R T) ⟩
    ≡ V ⟨ renameᵐ⇝ ρ (rev s R′ T′) ⟩
⟨rev⟩-ren ρ refl s refl refl = refl

⟨con⟩-ren : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) {V : Term Θ′} {α α′ : TyVar Θ}
    (eq : α ≡ α′) (s : Spot α′) {R R′ T T′}
  → R ≡ R′ → T ≡ T′
  → V ⟨ renameᵐ⇝ ρ (con (moveₛ (sym eq) s) R T) ⟩
    ≡ V ⟨ renameᵐ⇝ ρ (con s R′ T′) ⟩
⟨con⟩-ren ρ refl s refl refl = refl

revM-≡ : ∀ {Θ} {V : Term Θ} {rc rc′ : RConv Θ} (eq : rc ≡ rc′)
    (s′ : RSpot rc′) {T T′}
  → T ≡ T′ → revM rc (subst RSpot (sym eq) s′) T V ≡ revM rc′ s′ T′ V
revM-≡ refl s′ refl = refl

conM-≡ : ∀ {Θ} {V : Term Θ} {rc rc′ : RConv Θ} (eq : rc ≡ rc′)
    (s′ : RSpot rc′) {T T′}
  → T ≡ T′ → conM rc (subst RSpot (sym eq) s′) T V ≡ conM rc′ s′ T′ V
conM-≡ refl s′ refl = refl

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

Other-↑ : ∀ {Φ : Corr Δ Δ′} {X} {ΘL′ ΘR′} (ρL : ΘL ↪ᵗ ΘL′)
    (ρR : ΘR ↪ᵗ ΘR′) (m : CMode Φ X ΘL ΘR) Z
  → Other (CMode-↑ ρL ρR m) Z → Other m Z
Other-↑ ρL ρR (m-pair x α′) Z o = o
Other-↑ ρL ρR m-left Z o = o
Other-↑ ρL ρR (m-dead x) Z o = o
Other-↑ ρL ρR (m-none R rc) Z o = tt

------------------------------------------------------------------------
-- The hypotheses move to future worlds
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d : Dir} {N : ℕ}
    {w w′ : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt : Δ′ ⇒ˢ storeR w} (e : w′ ⊒ w) where

  private
    ρl = toRenameᵗ (ρL e)
    ρs = toRenameᵗ (ρS e)

  SelfI-↑ : ∀ (m : CMode Φ X (ΔL w) (storeR w)) α → SelfI m α (δl δs) σs
    → SelfI (CMode-↑ (ρL e) (ρS e) m) (ρl α) (δl (δs ↑ᴵ e)) (σs ↑ˢ e)
  SelfI-↑ (m-pair x α′) α (a , b) = cong (renameᵗ ρl) a , cong (renameᵗ ρs) b
  SelfI-↑ m-left α a = cong (renameᵗ ρl) a
  SelfI-↑ (m-dead x) α a = cong (renameᵗ ρl) a
  SelfI-↑ (m-none R rc) α a = tt

  SealI-↑ : ∀ (m : CMode Φ X (ΔL w) (storeR w)) α
    → SealI d N w m α δs δt σt
    → SealI d N w′ (CMode-↑ (ρL e) (ρS e) m) (ρl α) (δs ↑ᴵ e) (δt ↑ᴵ e)
        (σt ↑ˢ e)
  SealI-↑ (m-pair {Y = Y} x α′) α (hrev , hcon) = rev′ , con′
    where
    rev′ : ∀ {w″} (e′ : w″ ⊒ w′) {k} → 0 < k → k ≤ N → ∀ {Vl Vr}
      → entry d k w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X) Vl Vr
      → sealedL (toRenameᵗ (ρL e′) (ρl α)) (δl ((δt ↑ᴵ e) ↑ᴵ e′) X)
          (sealedR (toRenameᵗ (ρS e′) (ρs α′)) (((σt ↑ˢ e) ↑ˢ e′) Y)
            (entry d (pred k) w″ (leaf ((δt ↑ᴵ e) ↑ᴵ e′) X))) Vl Vr
    rev′ {w″} e′ {k} pos le r =
      sealedL-map (toRenameᵗ-∘ (ρL e′) (ρL e) α)
        (sym (δl≡ (↑ᴵ-trans δt e′ e) X))
        (sealedR-map (toRenameᵗ-∘ (ρS e′) (ρS e) α′)
          (sym (↑ˢ-trans σt e′ e Y))
          (entry-≡ d (pred k) w″ (sym (leaf≡ (↑ᴵ-trans δt e′ e) X))))
        (hrev (⊒-trans e′ e) pos le
          (entry-≡ d k w″ (leaf≡ (↑ᴵ-trans δs e′ e) X) r))
    con′ : ∀ {w″} (e′ : w″ ⊒ w′) {k} → 0 < k → k < N
      → (s : Spot (toRenameᵗ (ρL e′) (ρl α)))
        (s′ : Spot (toRenameᵗ (ρS e′) (ρs α′)))
      → ∀ {Wl Wr} → entry d k w″ (leaf ((δt ↑ᴵ e) ↑ᴵ e′) X) Wl Wr
      → entry d k w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X)
          (Wl ⟨ sealᶜ s (δl ((δt ↑ᴵ e) ↑ᴵ e′) X) ⟩)
          (Wr ⟨ sealᶜ s′ (((σt ↑ˢ e) ↑ˢ e′) Y) ⟩)
    con′ {w″} e′ {k} pos lt s s′ {Wl} {Wr} r =
      entry-≡ d k w″ (sym (leaf≡ (↑ᴵ-trans δs e′ e) X))
        (subst₂ (entry d k w″ (leaf (δs ↑ᴵ ⊒-trans e′ e) X))
          (⟨seal⟩-≡ (toRenameᵗ-∘ (ρL e′) (ρL e) α) s
            (sym (δl≡ (↑ᴵ-trans δt e′ e) X)))
          (⟨seal⟩-≡ (toRenameᵗ-∘ (ρS e′) (ρS e) α′) s′
            (sym (↑ˢ-trans σt e′ e Y)))
          (hcon (⊒-trans e′ e) pos lt
            (moveₛ (sym (toRenameᵗ-∘ (ρL e′) (ρL e) α)) s)
            (moveₛ (sym (toRenameᵗ-∘ (ρS e′) (ρS e) α′)) s′)
            (entry-≡ d k w″ (leaf≡ (↑ᴵ-trans δt e′ e) X) r)))
  SealI-↑ m-left α (hrev , hcon) = rev′ , con′
    where
    rev′ : ∀ {w″} (e′ : w″ ⊒ w′) {k} → 0 < k → k ≤ N → ∀ {Vl Vr}
      → entry d k w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X) Vl Vr
      → sealedL (toRenameᵗ (ρL e′) (ρl α)) (δl ((δt ↑ᴵ e) ↑ᴵ e′) X)
          (entry d (onlyStage d k) w″ (leaf ((δt ↑ᴵ e) ↑ᴵ e′) X)) Vl Vr
    rev′ {w″} e′ {k} pos le r =
      sealedL-map (toRenameᵗ-∘ (ρL e′) (ρL e) α)
        (sym (δl≡ (↑ᴵ-trans δt e′ e) X))
        (entry-≡ d (onlyStage d k) w″
          (sym (leaf≡ (↑ᴵ-trans δt e′ e) X)))
        (hrev (⊒-trans e′ e) pos le
          (entry-≡ d k w″ (leaf≡ (↑ᴵ-trans δs e′ e) X) r))
    con′ : ∀ {w″} (e′ : w″ ⊒ w′) {k} → 0 < k → onlyBelow d k N
      → (s : Spot (toRenameᵗ (ρL e′) (ρl α)))
      → ∀ {Wl Vr} → entry d k w″ (leaf ((δt ↑ᴵ e) ↑ᴵ e′) X) Wl Vr
      → entry d k w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X)
          (Wl ⟨ sealᶜ s (δl ((δt ↑ᴵ e) ↑ᴵ e′) X) ⟩) Vr
    con′ {w″} e′ {k} pos lt s {Wl} {Vr} r =
      entry-≡ d k w″ (sym (leaf≡ (↑ᴵ-trans δs e′ e) X))
        (subst (λ V → entry d k w″ (leaf (δs ↑ᴵ ⊒-trans e′ e) X) V Vr)
          (⟨seal⟩-≡ (toRenameᵗ-∘ (ρL e′) (ρL e) α) s
            (sym (δl≡ (↑ᴵ-trans δt e′ e) X)))
          (hcon (⊒-trans e′ e) pos lt
            (moveₛ (sym (toRenameᵗ-∘ (ρL e′) (ρL e) α)) s)
            (entry-≡ d k w″ (leaf≡ (↑ᴵ-trans δt e′ e) X) r)))
  SealI-↑ (m-dead x) α h = tt
  SealI-↑ (m-none R rc) α h = tt

  ConvI-↑ : ∀ {m : CMode Φ X (ΔL w) (storeR w)} {α}
    → ConvI d N w m α δs δt σs σt
    → ConvI d N w′ (CMode-↑ (ρL e) (ρS e) m) (ρl α) (δs ↑ᴵ e) (δt ↑ᴵ e)
        (σs ↑ˢ e) (σt ↑ˢ e)
  selfI (ConvI-↑ {m = m} {α} h) = SelfI-↑ m α (selfI h)
  tyL (ConvI-↑ {m = m} {α} h) Z =
    trans (cong (λ R → replaceTy (ρl α) R (renameᵗ ρl (δl δs Z)))
            (repM-↑ (ρL e) (ρS e) m (δl δt)))
      (trans (sym (replaceTy-rename ρl (toRenameᵗ-injective (ρL e)) α
               (repM m (δl δt)) (δl δs Z)))
        (cong (renameᵗ ρl) (tyL h Z)))
  tyR (ConvI-↑ {m = m} h) Y′ =
    trans (cong (λ c → replaceRC c (renameᵗ ρs (σs Y′)))
            (rconv-↑ (ρL e) (ρS e) m σt))
      (trans (replaceRC-ren (ρS e) (rconv m σt) (σs Y′))
        (cong (renameᵗ ρs) (tyR h Y′)))
  rcΣ (ConvI-↑ {m = m} h) =
    subst (RCΣ w′) (sym (rconv-↑ (ρL e) (ρS e) m σt))
      (RCΣ-ren e (rconv m σt) (rcΣ h))
  leafO (ConvI-↑ {m = m} h) Z o =
    cong (renameEntry (ρL e) (ρR e))
      (leafO h Z (Other-↑ (ρL e) (ρS e) m Z o))
  varL (ConvI-↑ {m = m} {α} h) Z o =
    RId-ren (ρL e) (just (α , repM m (δl δt)))
      (varL h Z (Other-↑ (ρL e) (ρS e) m Z o))
  varR (ConvI-↑ {m = m} h) {Z} {Y′} z o =
    subst (λ rc → RId rc ((σs ↑ˢ e) Y′))
      (sym (rconv-↑ (ρL e) (ρS e) m σt))
      (RId-ren (ρS e) (rconv m σt)
        (varR h z (Other-↑ (ρL e) (ρS e) m Z o)))
  sealI (ConvI-↑ {m = m} {α} h) = SealI-↑ m α (sealI h)

------------------------------------------------------------------------
-- Modes under binders
------------------------------------------------------------------------

module _ {Φ : Corr Δ Δ′} {X : TyVar Δ} where

  repM-pair : ∀ (m : CMode Φ X ΘL ΘR) σ T
    → repM (CMode-pair m) (T •ˢ σ) ≡ repM m σ
  repM-pair (m-pair x α′) σ T = refl
  repM-pair m-left σ T = refl
  repM-pair (m-dead x) σ T = refl
  repM-pair (m-none R rc) σ T = refl

  repM-only : ∀ (m : CMode Φ X ΘL ΘR) σ T
    → repM (CMode-only m) (T •ˢ σ) ≡ repM m σ
  repM-only (m-pair x α′) σ T = refl
  repM-only m-left σ T = refl
  repM-only (m-dead x) σ T = refl
  repM-only (m-none R rc) σ T = refl

  repM-dead : ∀ (m : CMode Φ X ΘL ΘR) σ T
    → repM (CMode-dead m) (T •ˢ σ) ≡ repM m σ
  repM-dead (m-pair x α′) σ T = refl
  repM-dead m-left σ T = refl
  repM-dead (m-dead x) σ T = refl
  repM-dead (m-none R rc) σ T = refl

  rconv-pair : ∀ (m : CMode Φ X ΘL ΘR) σ T′
    → rconv (CMode-pair m) (T′ •ˢ σ) ≡ rconv m σ
  rconv-pair (m-pair x α′) σ T′ = refl
  rconv-pair m-left σ T′ = refl
  rconv-pair (m-dead x) σ T′ = refl
  rconv-pair (m-none R rc) σ T′ = refl

  rconv-only : ∀ (m : CMode Φ X ΘL ΘR) σ
    → rconv (CMode-only m) σ ≡ rconv m σ
  rconv-only (m-pair x α′) σ = refl
  rconv-only m-left σ = refl
  rconv-only (m-dead x) σ = refl
  rconv-only (m-none R rc) σ = refl

  rconv-dead : ∀ (m : CMode Φ X ΘL ΘR) σ
    → rconv (CMode-dead m) σ ≡ rconv m σ
  rconv-dead (m-pair x α′) σ = refl
  rconv-dead m-left σ = refl
  rconv-dead (m-dead x) σ = refl
  rconv-dead (m-none R rc) σ = refl

  Other-pair : ∀ (m : CMode Φ X ΘL ΘR) Z
    → Other (CMode-pair m) (suc Z) → Other m Z
  Other-pair (m-pair x α′) Z o = λ eq → o (cong suc eq)
  Other-pair m-left Z o = λ eq → o (cong suc eq)
  Other-pair (m-dead x) Z o = λ eq → o (cong suc eq)
  Other-pair (m-none R rc) Z o = tt

  Other-only : ∀ (m : CMode Φ X ΘL ΘR) Z
    → Other (CMode-only m) (suc Z) → Other m Z
  Other-only (m-pair x α′) Z o = λ eq → o (cong suc eq)
  Other-only m-left Z o = λ eq → o (cong suc eq)
  Other-only (m-dead x) Z o = λ eq → o (cong suc eq)
  Other-only (m-none R rc) Z o = tt

  Other-dead : ∀ (m : CMode Φ X ΘL ΘR) Z
    → Other (CMode-dead m) (suc Z) → Other m Z
  Other-dead (m-pair x α′) Z o = λ eq → o (cong suc eq)
  Other-dead m-left Z o = λ eq → o (cong suc eq)
  Other-dead (m-dead x) Z o = λ eq → o (cong suc eq)
  Other-dead (m-none R rc) Z o = tt

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d : Dir} {N : ℕ}
    {w : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {α : TyVar (ΔL w)}
    {σt : Δ′ ⇒ˢ storeR w} {T : Ty (ΔL w)} {l : Entry (ΔL w) (ΔR w)} where

  SealI-pair : ∀ (m : CMode Φ X (ΔL w) (storeR w)) {T′ T₀}
    → SealI d N w m α δs δt σt
    → SealI d N w (CMode-pair m) α (extPairI T T′ l δs) (extPairI T T′ l δt)
        (T₀ •ˢ σt)
  SealI-pair (m-pair x α′) h = h
  SealI-pair m-left h = h
  SealI-pair (m-dead x) h = h
  SealI-pair (m-none R rc) h = h

  SealI-only : ∀ (m : CMode Φ X (ΔL w) (storeR w))
    → SealI d N w m α δs δt σt
    → SealI d N w (CMode-only m) α (extOnlyI T l δs) (extOnlyI T l δt) σt
  SealI-only (m-pair x α′) h = h
  SealI-only m-left h = h
  SealI-only (m-dead x) h = h
  SealI-only (m-none R rc) h = h

  SealI-dead : ∀ (m : CMode Φ X (ΔL w) (storeR w))
    → SealI d N w m α δs δt σt
    → SealI d N w (CMode-dead m) α (extOnlyI T l δs) (extOnlyI T l δt) σt
  SealI-dead (m-pair x α′) h = h
  SealI-dead m-left h = h
  SealI-dead (m-dead x) h = h
  SealI-dead (m-none R rc) h = h


SelfI-pair : ∀ {Φ : Corr Δ Δ′} {X} (m : CMode Φ X ΘL ΘR) {α}
    {σl : Δ ⇒ˢ ΘL} {σs : Δ′ ⇒ˢ ΘR} {T T′}
  → SelfI m α σl σs → SelfI (CMode-pair m) α (T •ˢ σl) (T′ •ˢ σs)
SelfI-pair (m-pair x α′) h = h
SelfI-pair m-left h = h
SelfI-pair (m-dead x) h = h
SelfI-pair (m-none R rc) h = h

SelfI-only : ∀ {Φ : Corr Δ Δ′} {X} (m : CMode Φ X ΘL ΘR) {α}
    {σl : Δ ⇒ˢ ΘL} {σs : Δ′ ⇒ˢ ΘR} {T}
  → SelfI m α σl σs → SelfI (CMode-only m) α (T •ˢ σl) σs
SelfI-only (m-pair x α′) h = h
SelfI-only m-left h = h
SelfI-only (m-dead x) h = h
SelfI-only (m-none R rc) h = h

SelfI-dead : ∀ {Φ : Corr Δ Δ′} {X} (m : CMode Φ X ΘL ΘR) {α}
    {σl : Δ ⇒ˢ ΘL} {σs : Δ′ ⇒ˢ ΘR} {T}
  → SelfI m α σl σs → SelfI (CMode-dead m) α (T •ˢ σl) σs

SelfI-dead (m-pair x α′) h = h
SelfI-dead m-left h = h
SelfI-dead (m-dead x) h = h
SelfI-dead (m-none R rc) h = h
------------------------------------------------------------------------
-- The hypotheses under binders
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d : Dir} {N : ℕ}
    {w : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt : Δ′ ⇒ˢ storeR w} {β : TyVar (ΔL w)}
    {l : Entry (ΔL w) (ΔR w)} where

  -- a paired binder: the new variable is the store variable β on the
  -- left, of store type T′ on the right, with the entry l on both
  -- sides
  ConvI-extPair : ∀ {m : CMode Φ X (ΔL w) (storeR w)} {α}
      {T′ : Ty (storeR w)}
    → β ≢ α → replaceRC (rconv m σt) T′ ≡ T′ → RId (rconv m σt) T′
    → ConvI d N w m α δs δt σs σt
    → ConvI d N w (CMode-pair m) α
        (extPairI (＇ β) (ιT w T′) l δs) (extPairI (＇ β) (ιT w T′) l δt)
        (T′ •ˢ σs) (T′ •ˢ σt)
  selfI (ConvI-extPair {m = m} {T′ = T′} ne tr ri h) =
    SelfI-pair m {T = ＇ β} {T′ = T′} (selfI h)
  tyL (ConvI-extPair {m = m} {α} ne tr ri h) zero =
    subst (λ R → replaceTy α R (＇ β) ≡ ＇ β)
      (sym (repM-pair m (δl δt) (＇ β))) (replaceTy-other _ ne)
  tyL (ConvI-extPair {m = m} {α} ne tr ri h) (suc Z) =
    subst (λ R → replaceTy α R (δl δs Z) ≡ δl δt Z)
      (sym (repM-pair m (δl δt) (＇ β))) (tyL h Z)
  tyR (ConvI-extPair {m = m} {T′ = T′} ne tr ri h) zero =
    subst (λ c → replaceRC c T′ ≡ T′) (sym (rconv-pair m σt T′)) tr
  tyR (ConvI-extPair {m = m} {T′ = T′} ne tr ri h) (suc Y′) =
    subst (λ c → replaceRC c (σs Y′) ≡ σt Y′)
      (sym (rconv-pair m σt T′)) (tyR h Y′)
  rcΣ (ConvI-extPair {m = m} {T′ = T′} ne tr ri h) =
    subst (RCΣ w) (sym (rconv-pair m σt T′)) (rcΣ h)
  leafO (ConvI-extPair ne tr ri h) zero o = refl
  leafO (ConvI-extPair {m = m} ne tr ri h) (suc Z) o =
    leafO h Z (Other-pair m Z o)
  varL (ConvI-extPair ne tr ri h) zero o = inj₂ (β , refl , ne)
  varL (ConvI-extPair {m = m} ne tr ri h) (suc Z) o =
    varL h Z (Other-pair m Z o)
  varR (ConvI-extPair {m = m} {T′ = T′} ne tr ri h) ↔-here o =
    subst (λ c → RId c T′) (sym (rconv-pair m σt T′)) ri
  varR (ConvI-extPair {m = m} {T′ = T′} ne tr ri h) {suc Z} {suc Y′}
      (↔-pair z) o =
    subst (λ c → RId c (σs Y′)) (sym (rconv-pair m σt T′))
      (varR h z (Other-pair m Z o))
  sealI (ConvI-extPair {m = m} ne tr ri h) = SealI-pair m (sealI h)

  -- a left-only binder: the new variable is the store variable β
  ConvI-extOnly : ∀ {m : CMode Φ X (ΔL w) (storeR w)} {α}
    → β ≢ α → ConvI d N w m α δs δt σs σt
    → ConvI d N w (CMode-only m) α
        (extOnlyI (＇ β) l δs) (extOnlyI (＇ β) l δt) σs σt
  selfI (ConvI-extOnly {m = m} ne h) = SelfI-only m {T = ＇ β} (selfI h)
  tyL (ConvI-extOnly {m = m} {α} ne h) zero =
    subst (λ R → replaceTy α R (＇ β) ≡ ＇ β)
      (sym (repM-only m (δl δt) (＇ β))) (replaceTy-other _ ne)
  tyL (ConvI-extOnly {m = m} {α} ne h) (suc Z) =
    subst (λ R → replaceTy α R (δl δs Z) ≡ δl δt Z)
      (sym (repM-only m (δl δt) (＇ β))) (tyL h Z)
  tyR (ConvI-extOnly {m = m} ne h) Y′ =
    subst (λ c → replaceRC c (σs Y′) ≡ σt Y′)
      (sym (rconv-only m σt)) (tyR h Y′)
  rcΣ (ConvI-extOnly {m = m} ne h) =
    subst (RCΣ w) (sym (rconv-only m σt)) (rcΣ h)
  leafO (ConvI-extOnly ne h) zero o = refl
  leafO (ConvI-extOnly {m = m} ne h) (suc Z) o =
    leafO h Z (Other-only m Z o)
  varL (ConvI-extOnly ne h) zero o = inj₂ (β , refl , ne)
  varL (ConvI-extOnly {m = m} ne h) (suc Z) o = varL h Z (Other-only m Z o)
  varR (ConvI-extOnly {m = m} ne h) {suc Z} {Y′} (↔-only z) o =
    subst (λ c → RId c (σs Y′)) (sym (rconv-only m σt))
      (varR h z (Other-only m Z o))
  sealI (ConvI-extOnly {m = m} ne h) = SealI-only m (sealI h)

  -- a dead binder: the new variable is the store variable β, whose
  -- entry is never read
  ConvI-extDead : ∀ {m : CMode Φ X (ΔL w) (storeR w)} {α}
    → β ≢ α → ConvI d N w m α δs δt σs σt
    → ConvI d N w (CMode-dead m) α
        (extOnlyI (＇ β) l δs) (extOnlyI (＇ β) l δt) σs σt
  selfI (ConvI-extDead {m = m} ne h) = SelfI-dead m {T = ＇ β} (selfI h)
  tyL (ConvI-extDead {m = m} {α} ne h) zero =
    subst (λ R → replaceTy α R (＇ β) ≡ ＇ β)
      (sym (repM-dead m (δl δt) (＇ β))) (replaceTy-other _ ne)
  tyL (ConvI-extDead {m = m} {α} ne h) (suc Z) =
    subst (λ R → replaceTy α R (δl δs Z) ≡ δl δt Z)
      (sym (repM-dead m (δl δt) (＇ β))) (tyL h Z)
  tyR (ConvI-extDead {m = m} ne h) Y′ =
    subst (λ c → replaceRC c (σs Y′) ≡ σt Y′)
      (sym (rconv-dead m σt)) (tyR h Y′)
  rcΣ (ConvI-extDead {m = m} ne h) =
    subst (RCΣ w) (sym (rconv-dead m σt)) (rcΣ h)
  leafO (ConvI-extDead ne h) zero o = refl
  leafO (ConvI-extDead {m = m} ne h) (suc Z) o =
    leafO h Z (Other-dead m Z o)
  varL (ConvI-extDead ne h) zero o = inj₂ (β , refl , ne)
  varL (ConvI-extDead {m = m} ne h) (suc Z) o = varL h Z (Other-dead m Z o)
  varR (ConvI-extDead {m = m} ne h) {suc Z} {Y′} (↔-dead z) o =
    subst (λ c → RId c (σs Y′)) (sym (rconv-dead m σt))
      (varR h z (Other-dead m Z o))
  sealI (ConvI-extDead {m = m} ne h) = SealI-dead m (sealI h)

------------------------------------------------------------------------
-- The clauses' new names
------------------------------------------------------------------------

-- the bodies' interpretations: the new variable is the new left name,
-- read by the clause's entry
pairI : ∀ {Δ Δ′} {w : World} (np : NewPair w)
  → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Interp (suc Δ) (suc Δ′) (suc (ΔL w)) (ΔRᴺ np)
pairI np δ = extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) (δ ↑ᴾ np)

onlyI : ∀ {Δ Δ′} {w : World} (ow : NewOnly w)
  → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
onlyI ow δ = extOnlyI (＇ zero) (entryᴼ ow) (δ ↑ᴼ ow)

deadI : ∀ {Δ Δ′} {w : World} (np : NewPair w)
  → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔRᴺ np)
deadI np δ = extOnlyI (＇ zero) (entryᴺ np) (δ ↑ᴾ np)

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

-- the right's type application of a converted `∀` value
rightAll : ∀ {Θ} (rc : RConv Θ) s′ {C} {Vr : Term Θ} → Value Vr
  → RStep (sucRC rc) (revM rc s′ (`∀ C) Vr •)
      (revM (sucRC rc) (sucRS rc s′) C (Vr •))
rightAll nothing tt vr = refl
rightAll (just (α′ , R)) s′ vr = β-∀• vr

rightAllC : ∀ {Θ} (rc : RConv Θ) s′ {C} {Vr : Term Θ} → Value Vr
  → RStep (sucRC rc) (conM rc s′ (`∀ C) Vr •)
      (conM (sucRC rc) (sucRS rc s′) C (Vr •))
rightAllC nothing tt vr = refl
rightAllC (just (α′ , R)) s′ vr = β-∀• vr

-- a conceal's bound, in a future and under a binder
module _ {Φ : Corr Δ Δ′} {X : TyVar Δ} (d : Dir) {ΘL′ ΘR′}
    (ρL : ΘL ↪ᵗ ΘL′) (ρR : ΘR ↪ᵗ ΘR′) (m : CMode Φ X ΘL ΘR)
    {rc rc′} (eq : rc′ ≡ renRConv ρR rc) {k n N} (le : k ≤ n)
    (cb : ConM d m rc n N) where

  ConM-pair : ConM d (CMode-pair (CMode-↑ ρL ρR m)) rc′ k N
  ConM-pair =
    subst (λ b → ConMb d b rc′ k N) (sym (isNone-pair (CMode-↑ ρL ρR m)))
      (ConM-↑ d ρL ρR m eq le cb)

  ConM-only : ConM d (CMode-only (CMode-↑ ρL ρR m)) rc′ k N
  ConM-only =
    subst (λ b → ConMb d b rc′ k N) (sym (isNone-only (CMode-↑ ρL ρR m)))
      (ConM-↑ d ρL ρR m eq le cb)

  ConM-dead : ConM d (CMode-dead (CMode-↑ ρL ρR m)) rc′ k N
  ConM-dead =
    subst (λ b → ConMb d b rc′ k N) (sym (isNone-dead (CMode-↑ ρL ρR m)))
      (ConM-↑ d ρL ρR m eq le cb)

-- the hypotheses at a clause's new names
module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d : Dir} {N : ℕ}
    {w : World} {m : CMode Φ X (ΔL w) (storeR w)} {α : TyVar (ΔL w)}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt : Δ′ ⇒ˢ storeR w}
    (h : ConvI d N w m α δs δt σs σt) where

  ConvI-pairW : (np : NewPair w) (t : Tag (suc (ΔL w)) (ΔRᴺ np))
    → ConvI d N (pairW w np t) (CMode-pair (CMode-↑ wk↪ᵗ wk↪ᵗ m))
        (toRenameᵗ wk↪ᵗ α) (pairI np δs) (pairI np δt)
        ((＇ zero) •ˢ (σs ↑ˢ pairW⊒ w np t))
        ((＇ zero) •ˢ (σt ↑ˢ pairW⊒ w np t))
  ConvI-pairW np t =
    ConvI-extPair {β = zero} {l = entryᴺ np} (λ ())
      (subst (λ rc → replaceRC rc (＇ zero) ≡ ＇ zero)
        (sym (rconv-↑ wk↪ᵗ wk↪ᵗ m σt)) (replaceRC-new (rconv m σt)))
      (subst (λ rc → RId rc (＇ zero)) (sym (rconv-↑ wk↪ᵗ wk↪ᵗ m σt))
        (RId-new (rconv m σt)))
      (ConvI-↑ (pairW⊒ w np t) h)

  ConvI-onlyW : (ow : NewOnly w) (t : Tag (suc (ΔL w)) (ΔR w))
    → ConvI d N (onlyW w ow t) (CMode-only (CMode-↑ wk↪ᵗ id↪ᵗ m))
        (toRenameᵗ wk↪ᵗ α) (onlyI ow δs) (onlyI ow δt)
        (σs ↑ˢ onlyW⊒ w ow t) (σt ↑ˢ onlyW⊒ w ow t)
  ConvI-onlyW ow t =
    ConvI-extOnly {β = zero} {l = entryᴼ ow} (λ ())
      (ConvI-↑ (onlyW⊒ w ow t) h)

  ConvI-deadW : (np : NewPair w) (t : Tag (suc (ΔL w)) (ΔRᴺ np))
    → ConvI d N (pairW w np t) (CMode-dead (CMode-↑ wk↪ᵗ wk↪ᵗ m))
        (toRenameᵗ wk↪ᵗ α) (deadI np δs) (deadI np δt)
        (σs ↑ˢ pairW⊒ w np t) (σt ↑ˢ pairW⊒ w np t)
  ConvI-deadW np t =
    ConvI-extDead {β = zero} {l = entryᴺ np} (λ ())
      (ConvI-↑ (pairW⊒ w np t) h)

------------------------------------------------------------------------
-- Another variable: an identity step
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d : Dir} {N : ℕ}
    {w : World} {m : CMode Φ X (ΔL w) (storeR w)} {α : TyVar (ΔL w)}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt : Δ′ ⇒ˢ storeR w}
    (h : ConvI d N w m α δs δt σs σt) where

  otherRevP : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → Other m Z → ∀ k
    → (s : Spot α) (s′ : RSpot (rconv m σt))
    → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k (X⊑Y z) w δs Vl Vr
    → ℰ d k (X⊑Y z) w δt (Vl ⟨ rev s (repM m (δl δt)) (δl δs Z) ⟩)
        (revM (rconv m σt) s′ (σs Y′) Vr)
  otherRevP {Z} z o k s s′ vl vr r =
    ℰ-steps? d k (X⊑Y z) w
      (rstep (just (α , repM m (δl δt))) s (varL h Z o) vl)
      (rstep (rconv m σt) s′ (varR h z o) vr) vl vr
      (to (𝒱-XY d k z w)
        (entry-≡ d k w (leafO h Z o) (from (𝒱-XY d k z w) r)))

  otherConP : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → Other m Z → ∀ k
    → (s : Spot α) (s′ : RSpot (rconv m σt))
    → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d k (X⊑Y z) w δt Wl Wr
    → ℰ d k (X⊑Y z) w δs (Wl ⟨ con s (repM m (δl δt)) (δl δs Z) ⟩)
        (conM (rconv m σt) s′ (σs Y′) Wr)
  otherConP {Z} z o k s s′ wl wr r =
    ℰ-steps? d k (X⊑Y z) w
      (cstep (just (α , repM m (δl δt))) s (varL h Z o) wl)
      (cstep (rconv m σt) s′ (varR h z o) wr) wl wr
      (to (𝒱-XY d k z w)
        (entry-≡ d k w (sym (leafO h Z o)) (from (𝒱-XY d k z w) r)))

  otherRevO : ∀ {Z} (z : Φ ∋ Z only) → Other m Z → ∀ k → (s : Spot α)
    → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k (X⊑★ z) w δs Vl Vr
    → ℰ d k (X⊑★ z) w δt (Vl ⟨ rev s (repM m (δl δt)) (δl δs Z) ⟩) Vr
  otherRevO {Z} z o k s vl vr r =
    ℰ-steps? d k (X⊑★ z) w
      (rstep (just (α , repM m (δl δt))) s (varL h Z o) vl) stay vl vr
      (to (𝒱-X★ d k z w)
        (entry-≡ d k w (leafO h Z o) (from (𝒱-X★ d k z w) r)))

  otherConO : ∀ {Z} (z : Φ ∋ Z only) → Other m Z → ∀ k → (s : Spot α)
    → ∀ {Wl Vr} → Value Wl → Value Vr → 𝒱 d k (X⊑★ z) w δt Wl Vr
    → ℰ d k (X⊑★ z) w δs (Wl ⟨ con s (repM m (δl δt)) (δl δs Z) ⟩) Vr
  otherConO {Z} z o k s wl vr r =
    ℰ-steps? d k (X⊑★ z) w
      (cstep (just (α , repM m (δl δt))) s (varL h Z o) wl) stay wl vr
      (to (𝒱-X★ d k z w)
        (entry-≡ d k w (sym (leafO h Z o)) (from (𝒱-X★ d k z w) r)))

-- X's own entries, now
module NowX {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d : Dir} {N : ℕ}
    {w : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {α : TyVar (ΔL w)}
    {σt : Δ′ ⇒ˢ storeR w} where

  private
    ≈s = ↑ᴵ-refl {w = w} δs
    ≈t = ↑ᴵ-refl {w = w} δt

  pairRev : ∀ {Y} {x : Φ ∋ X ↔ Y} {α′}
    → SealI d N w (m-pair x α′) α δs δt σt → ∀ {k} → 0 < k → k ≤ N
    → ∀ {Vl Vr} → entry d k w (leaf δs X) Vl Vr
    → sealedL α (δl δt X) (sealedR α′ (σt Y)
        (entry d (pred k) w (leaf δt X))) Vl Vr
  pairRev {Y} {α′ = α′} si {k} pos le r =
    sealedL-map (toRename-id-eq α) (δl≡ ≈t X)
      (sealedR-map (toRename-id-eq α′) (renameTy-id (σt Y))
        (entry-≡ d (pred k) w (leaf≡ ≈t X)))
      (proj₁ si (⊒-refl w) pos le
        (entry-≡ d k w (sym (leaf≡ ≈s X)) r))

  pairCon : ∀ {Y} {x : Φ ∋ X ↔ Y} {α′}
    → SealI d N w (m-pair x α′) α δs δt σt → ∀ {k} → 0 < k → k < N
    → (s : Spot α) (s′ : Spot α′)
    → ∀ {Wl Wr} → entry d k w (leaf δt X) Wl Wr
    → entry d k w (leaf δs X)
        (Wl ⟨ sealᶜ s (δl δt X) ⟩) (Wr ⟨ sealᶜ s′ (σt Y) ⟩)
  pairCon {Y} {α′ = α′} si {k} pos lt s s′ {Wl} {Wr} r =
    entry-≡ d k w (leaf≡ ≈s X)
      (subst₂ (entry d k w (leaf (δs ↑ᴵ ⊒-refl w) X))
        (⟨seal⟩-≡ (toRename-id-eq α) s (δl≡ ≈t X))
        (⟨seal⟩-≡ (toRename-id-eq α′) s′ (renameTy-id (σt Y)))
        (proj₂ si (⊒-refl w) pos lt
          (moveₛ (sym (toRename-id-eq α)) s)
          (moveₛ (sym (toRename-id-eq α′)) s′)
          (entry-≡ d k w (sym (leaf≡ ≈t X)) r)))

  leftRev : SealI d N w (m-left {Φ = Φ} {X = X}) α δs δt σt
    → ∀ {k} → 0 < k → k ≤ N
    → ∀ {Vl Vr} → entry d k w (leaf δs X) Vl Vr
    → sealedL α (δl δt X) (entry d (onlyStage d k) w (leaf δt X)) Vl Vr
  leftRev si {k} pos le r =
    sealedL-map (toRename-id-eq α) (δl≡ ≈t X)
      (entry-≡ d (onlyStage d k) w (leaf≡ ≈t X))
      (proj₁ si (⊒-refl w) pos le
        (entry-≡ d k w (sym (leaf≡ ≈s X)) r))

  leftCon : SealI d N w (m-left {Φ = Φ} {X = X}) α δs δt σt
    → ∀ {k} → 0 < k → onlyBelow d k N → (s : Spot α)
    → ∀ {Wl Vr} → entry d k w (leaf δt X) Wl Vr
    → entry d k w (leaf δs X) (Wl ⟨ sealᶜ s (δl δt X) ⟩) Vr
  leftCon si {k} pos lt s {Wl} {Vr} r =
    entry-≡ d k w (leaf≡ ≈s X)
      (subst (λ V → entry d k w (leaf (δs ↑ᴵ ⊒-refl w) X) V Vr)
        (⟨seal⟩-≡ (toRename-id-eq α) s (δl≡ ≈t X))
        (proj₂ si (⊒-refl w) pos lt (moveₛ (sym (toRename-id-eq α)) s)
          (entry-≡ d k w (sym (leaf≡ ≈t X)) r)))

------------------------------------------------------------------------
-- Variables
------------------------------------------------------------------------

-- X itself, left-only, at `★`
rev★-left : ∀ d n {Φ : Corr Δ Δ′} {X} (z : Φ ∋ X only) w {N α δs δt σs σt}
  → ConvI d N w (m-left {Φ = Φ} {X = X}) α δs δt σs σt → (s : Spot α)
  → n ≤ N
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (X⊑★ z) w δs Vl Vr
  → ℰ d n (X⊑★ z) w δt (Vl ⟨ rev s (δl δt X) (δl δs X) ⟩) Vr
rev★-left d zero z w h s le vl vr r = ℰ-zero d (X⊑★ z) w
rev★-left d (suc k) {Φ = Φ} {X = X} z w {N} {α = α} {δs} {δt}
    {σt = σt} h s le vl vr r
    with sealedL-inv
      (NowX.leftRev {Φ = Φ} {X = X} {d = d} {N = N} {w = w} {δs = δs}
        {δt = δt} {α = α} {σt = σt} (sealI h) (s≤s z≤n) le
        (from (𝒱-X★ d (suc k) z w {δ = δs}) r))
rev★-left ≺ (suc k) {Φ = Φ} {X = X} z w {N} {α = α} {δs} {δt}
    {σt = σt} h s le vl vr r
    | W , (μ , m♯ , refl) , r′ =
  ℰ-≡ ≺ (suc k) (X⊑★ z) w δt
    (sym (⟨⟩-pk (rev-self s (δl δt X) (selfI h)))) refl
    (ℰ-stepL ≺ k (X⊑★ z) w
      (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-value ≺ k (X⊑★ z) w (value-sealed vl) vr
        (to (𝒱-X★ ≺ k z w {δ = δt}) r′)))
rev★-left ≻ (suc k) {Φ = Φ} {X = X} z w {N} {α = α} {δs} {δt}
    {σt = σt} h s le vl vr r
    | W , (μ , m♯ , refl) , r′ =
  ℰ-≡ ≻ (suc k) (X⊑★ z) w δt
    (sym (⟨⟩-pk (rev-self s (δl δt X) (selfI h)))) refl
    (ℰ-stepL ≻ (suc k) (X⊑★ z) w
      (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-value ≻ (suc k) (X⊑★ z) w (value-sealed vl) vr
        (to (𝒱-X★ ≻ (suc k) z w {δ = δt}) r′)))

con★-left : ∀ d n {Φ : Corr Δ Δ′} {X} (z : Φ ∋ X only) w {N α δs δt σs σt}
  → ConvI d N w (m-left {Φ = Φ} {X = X}) α δs δt σs σt → (s : Spot α)
  → ConB {storeR w} d nothing n N
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d n (X⊑★ z) w δt Wl Wr
  → ℰ d n (X⊑★ z) w δs (Wl ⟨ con s (δl δt X) (δl δs X) ⟩) Wr
con★-left d zero z w h s cb wl wr r = ℰ-zero d (X⊑★ z) w
con★-left ≺ (suc k) {Φ = Φ} {X = X} z w {N} {α = α} {δs} {δt}
    {σt = σt} h s cb wl wr r =
  ℰ-≡ ≺ (suc k) (X⊑★ z) w δs
    (sym (⟨⟩-pk (con-self s (δl δt X) (selfI h)))) refl
    (ℰ-value ≺ (suc k) (X⊑★ z) w (wl CT.《 CT.seal ⦃ spot‼ s ⦄ 》) wr
      (to (𝒱-X★ ≺ (suc k) z w {δ = δs})
        (NowX.leftCon {Φ = Φ} {X = X} {d = ≺} {N = N} {w = w} {δs = δs}
          {δt = δt} {α = α} {σt = σt} (sealI h) (s≤s z≤n) cb s
          (from (𝒱-X★ ≺ (suc k) z w {δ = δt}) r))))
con★-left ≻ (suc k) {Φ = Φ} {X = X} z w {N} {α = α} {δs} {δt}
    {σt = σt} h s cb wl wr r =
  ℰ-≡ ≻ (suc k) (X⊑★ z) w δs
    (sym (⟨⟩-pk (con-self s (δl δt X) (selfI h)))) refl
    (ℰ-value ≻ (suc k) (X⊑★ z) w (wl CT.《 CT.seal ⦃ spot‼ s ⦄ 》) wr
      (to (𝒱-X★ ≻ (suc k) z w {δ = δs})
        (NowX.leftCon {Φ = Φ} {X = X} {d = ≻} {N = N} {w = w} {δs = δs}
          {δt = δt} {α = α} {σt = σt} (sealI h) (s≤s z≤n) cb s
          (from (𝒱-X★ ≻ (suc k) z w {δ = δt}) r))))

-- a left-only variable, at `★`
rev★-var : ∀ d n {Φ : Corr Δ Δ′} {Z} (z : Φ ∋ Z only) w {X} {N}
    {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
  → ConvI d N w m α δs δt σs σt → (s : Spot α) → n ≤ N
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (X⊑★ z) w δs Vl Vr
  → ℰ d n (X⊑★ z) w δt (Vl ⟨ rev s (repM m (δl δt)) (δl δs Z) ⟩) Vr
rev★-var d n z w {m = m-none R rc} h s le vl vr r =
  otherRevO h z tt n s vl vr r
rev★-var d n {Z = Z} z w {X} {m = m-pair x α′} h s le vl vr r with Z ≟ X
rev★-var d n {Z = Z} z w {X} {m = m-pair x α′} h s le vl vr r | no ne =
  otherRevO h z ne n s vl vr r
rev★-var d n {Z = .X} z w {X} {m = m-pair x α′} h s le vl vr r | yes refl =
  ⊥-elim (↔-only-⊥ x z)
rev★-var d n {Z = Z} z w {X} {m = m-dead x} h s le vl vr r with Z ≟ X
rev★-var d n {Z = Z} z w {X} {m = m-dead x} h s le vl vr r | no ne =
  otherRevO h z ne n s vl vr r
rev★-var d n {Z = .X} z w {X} {m = m-dead x} h s le vl vr r | yes refl =
  ⊥-elim (only-dead-⊥ z x)
rev★-var d n {Z = Z} z w {X} {m = m-left} h s le vl vr r with Z ≟ X
rev★-var d n {Z = Z} z w {X} {m = m-left} h s le vl vr r | no ne =
  otherRevO h z ne n s vl vr r
rev★-var d n {Z = .X} z w {X} {m = m-left} h s le vl vr r | yes refl =
  rev★-left d n z w h s le vl vr r

con★-var : ∀ d n {Φ : Corr Δ Δ′} {Z} (z : Φ ∋ Z only) w {X} {N}
    {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
  → ConvI d N w m α δs δt σs σt → (s : Spot α) → n ≤ N
  → ConM d m nothing n N
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d n (X⊑★ z) w δt Wl Wr
  → ℰ d n (X⊑★ z) w δs (Wl ⟨ con s (repM m (δl δt)) (δl δs Z) ⟩) Wr
con★-var d n z w {m = m-none R rc} h s le cb wl wr r =
  otherConO h z tt n s wl wr r
con★-var d n {Z = Z} z w {X} {m = m-pair x α′} h s le cb wl wr r
    with Z ≟ X
con★-var d n {Z = Z} z w {X} {m = m-pair x α′} h s le cb wl wr r
    | no ne =
  otherConO h z ne n s wl wr r
con★-var d n {Z = .X} z w {X} {m = m-pair x α′} h s le cb wl wr r
    | yes refl =
  ⊥-elim (↔-only-⊥ x z)
con★-var d n {Z = Z} z w {X} {m = m-dead x} h s le cb wl wr r with Z ≟ X
con★-var d n {Z = Z} z w {X} {m = m-dead x} h s le cb wl wr r | no ne =
  otherConO h z ne n s wl wr r
con★-var d n {Z = .X} z w {X} {m = m-dead x} h s le cb wl wr r
    | yes refl =
  ⊥-elim (only-dead-⊥ z x)
con★-var d n {Z = Z} z w {X} {m = m-left} h s le cb wl wr r with Z ≟ X
con★-var d n {Z = Z} z w {X} {m = m-left} h s le cb wl wr r | no ne =
  otherConO h z ne n s wl wr r
con★-var d n {Z = .X} z w {X} {m = m-left} h s le cb wl wr r | yes refl =
  con★-left d n z w h s cb wl wr r

-- X itself, paired, the right converting too
rev-pairX : ∀ d n {Φ : Corr Δ Δ′} {X Y} (x : Φ ∋ X ↔ Y) w
    {N α α′ δs δt σs σt}
  → ConvI d N w (m-pair x α′) α δs δt σs σt → (s : Spot α)
    (s′ : Spot α′) → n ≤ N
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (X⊑Y x) w δs Vl Vr
  → ℰ d n (X⊑Y x) w δt (Vl ⟨ rev s (δl δt X) (δl δs X) ⟩)
      (Vr ⟨ rev s′ (σt Y) (σs Y) ⟩)
rev-pairX d zero x w h s s′ le vl vr r = ℰ-zero d (X⊑Y x) w
rev-pairX d (suc k) {Φ} {X} {Y} x w {N} {α = α} {α′} {δs} {δt}
    {σt = σt} h s s′ le vl vr r
    with sealedL-inv
      (NowX.pairRev {Φ = Φ} {X = X} {d = d} {N = N} {w = w} {δs = δs}
        {δt = δt} {α = α} {σt = σt} {x = x} {α′ = α′} (sealI h) (s≤s z≤n) le
        (from (𝒱-XY d (suc k) x w {δ = δs}) r))
rev-pairX d (suc k) {Φ} {X} {Y} x w {N} {α = α} {α′} {δs} {δt}
    {σt = σt} h s s′ le vl vr r
    | W , (μ , m♯ , refl) , q with sealedR-inv q
rev-pairX ≺ (suc k) {Φ} {X} {Y} x w {N} {α = α} {α′} {δs} {δt}
    {σt = σt} h s s′ le vl vr r
    | W , (μ , m♯ , refl) , q | W′ , (μ′ , m♯′ , refl) , r′ =
  ℰ-≡ ≺ (suc k) (X⊑Y x) w δt
    (sym (⟨⟩-pk (rev-self s (δl δt X) (proj₁ (selfI h)))))
    (sym (⟨⟩-pk (rev-self s′ (σt Y) (proj₂ (selfI h)))))
    (ℰ-stepL ≺ k (X⊑Y x) w
      (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-stepR ≺ k (X⊑Y x) w
        (seal-unseal ⦃ m♯′ ⦄ ⦃ spot‼ s′ ⦄ (value-sealed vr))
        (ℰ-value ≺ k (X⊑Y x) w (value-sealed vl) (value-sealed vr)
          (to (𝒱-XY ≺ k x w {δ = δt}) r′))))
rev-pairX ≻ (suc k) {Φ} {X} {Y} x w {N} {α = α} {α′} {δs} {δt}
    {σt = σt} h s s′ le vl vr r
    | W , (μ , m♯ , refl) , q | W′ , (μ′ , m♯′ , refl) , r′ =
  ℰ-≡ ≻ (suc k) (X⊑Y x) w δt
    (sym (⟨⟩-pk (rev-self s (δl δt X) (proj₁ (selfI h)))))
    (sym (⟨⟩-pk (rev-self s′ (σt Y) (proj₂ (selfI h)))))
    (ℰ-stepL ≻ (suc k) (X⊑Y x) w
      (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-stepR ≻ k (X⊑Y x) w
        (seal-unseal ⦃ m♯′ ⦄ ⦃ spot‼ s′ ⦄ (value-sealed vr))
        (ℰ-value ≻ k (X⊑Y x) w (value-sealed vl) (value-sealed vr)
          (to (𝒱-XY ≻ k x w {δ = δt}) r′))))

con-pairX : ∀ d n {Φ : Corr Δ Δ′} {X Y} (x : Φ ∋ X ↔ Y) w
    {N α α′ δs δt σs σt}
  → ConvI d N w (m-pair x α′) α δs δt σs σt → (s : Spot α)
    (s′ : Spot α′) → n < N
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d n (X⊑Y x) w δt Wl Wr
  → ℰ d n (X⊑Y x) w δs (Wl ⟨ con s (δl δt X) (δl δs X) ⟩)
      (Wr ⟨ con s′ (σt Y) (σs Y) ⟩)
con-pairX d zero x w h s s′ lt wl wr r = ℰ-zero d (X⊑Y x) w
con-pairX d (suc k) {Φ} {X} {Y} x w {N} {α = α} {α′} {δs} {δt}
    {σt = σt} h s s′ lt wl wr r =
  ℰ-≡ d (suc k) (X⊑Y x) w δs
    (sym (⟨⟩-pk (con-self s (δl δt X) (proj₁ (selfI h)))))
    (sym (⟨⟩-pk (con-self s′ (σt Y) (proj₂ (selfI h)))))
    (ℰ-value d (suc k) (X⊑Y x) w (wl CT.《 CT.seal ⦃ spot‼ s ⦄ 》)
      (wr CT.《 CT.seal ⦃ spot‼ s′ ⦄ 》)
      (to (𝒱-XY d (suc k) x w {δ = δs})
        (NowX.pairCon {Φ = Φ} {X = X} {d = d} {N = N} {w = w} {δs = δs}
          {δt = δt} {α = α} {σt = σt} {x = x} {α′ = α′} (sealI h) (s≤s z≤n) lt
          s s′ (from (𝒱-XY d (suc k) x w {δ = δt}) r))))

-- X itself, paired, only the left converting
rev-leftX : ∀ d n {Φ : Corr Δ Δ′} {X Y} (x : Φ ∋ X ↔ Y) w {N α δs δt σs σt}
  → ConvI d N w (m-left {Φ = Φ} {X = X}) α δs δt σs σt → (s : Spot α)
  → n ≤ N
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (X⊑Y x) w δs Vl Vr
  → ℰ d n (X⊑Y x) w δt (Vl ⟨ rev s (δl δt X) (δl δs X) ⟩) Vr
rev-leftX d zero x w h s le vl vr r = ℰ-zero d (X⊑Y x) w
rev-leftX d (suc k) {Φ} {X} {Y} x w {N} {α = α} {δs} {δt}
    {σt = σt} h s le vl vr r
    with sealedL-inv
      (NowX.leftRev {Φ = Φ} {X = X} {d = d} {N = N} {w = w} {δs = δs}
        {δt = δt} {α = α} {σt = σt} (sealI h) (s≤s z≤n) le
        (from (𝒱-XY d (suc k) x w {δ = δs}) r))
rev-leftX ≺ (suc k) {Φ} {X} {Y} x w {N} {α = α} {δs} {δt}
    {σt = σt} h s le vl vr r
    | W , (μ , m♯ , refl) , r′ =
  ℰ-≡ ≺ (suc k) (X⊑Y x) w δt
    (sym (⟨⟩-pk (rev-self s (δl δt X) (selfI h)))) refl
    (ℰ-stepL ≺ k (X⊑Y x) w
      (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-value ≺ k (X⊑Y x) w (value-sealed vl) vr
        (to (𝒱-XY ≺ k x w {δ = δt}) r′)))
rev-leftX ≻ (suc k) {Φ} {X} {Y} x w {N} {α = α} {δs} {δt}
    {σt = σt} h s le vl vr r
    | W , (μ , m♯ , refl) , r′ =
  ℰ-≡ ≻ (suc k) (X⊑Y x) w δt
    (sym (⟨⟩-pk (rev-self s (δl δt X) (selfI h)))) refl
    (ℰ-stepL ≻ (suc k) (X⊑Y x) w
      (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-value ≻ (suc k) (X⊑Y x) w (value-sealed vl) vr
        (to (𝒱-XY ≻ (suc k) x w {δ = δt}) r′)))

con-leftX : ∀ d n {Φ : Corr Δ Δ′} {X Y} (x : Φ ∋ X ↔ Y) w {N α δs δt σs σt}
  → ConvI d N w (m-left {Φ = Φ} {X = X}) α δs δt σs σt → (s : Spot α)
  → ConB {storeR w} d nothing n N
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d n (X⊑Y x) w δt Wl Wr
  → ℰ d n (X⊑Y x) w δs (Wl ⟨ con s (δl δt X) (δl δs X) ⟩) Wr
con-leftX d zero x w h s cb wl wr r = ℰ-zero d (X⊑Y x) w
con-leftX ≺ (suc k) {Φ} {X} {Y} x w {N} {α = α} {δs} {δt}
    {σt = σt} h s cb wl wr r =
  ℰ-≡ ≺ (suc k) (X⊑Y x) w δs
    (sym (⟨⟩-pk (con-self s (δl δt X) (selfI h)))) refl
    (ℰ-value ≺ (suc k) (X⊑Y x) w (wl CT.《 CT.seal ⦃ spot‼ s ⦄ 》) wr
      (to (𝒱-XY ≺ (suc k) x w {δ = δs})
        (NowX.leftCon {Φ = Φ} {X = X} {d = ≺} {N = N} {w = w} {δs = δs}
          {δt = δt} {α = α} {σt = σt} (sealI h) (s≤s z≤n) cb s
          (from (𝒱-XY ≺ (suc k) x w {δ = δt}) r))))
con-leftX ≻ (suc k) {Φ} {X} {Y} x w {N} {α = α} {δs} {δt}
    {σt = σt} h s cb wl wr r =
  ℰ-≡ ≻ (suc k) (X⊑Y x) w δs
    (sym (⟨⟩-pk (con-self s (δl δt X) (selfI h)))) refl
    (ℰ-value ≻ (suc k) (X⊑Y x) w (wl CT.《 CT.seal ⦃ spot‼ s ⦄ 》) wr
      (to (𝒱-XY ≻ (suc k) x w {δ = δs})
        (NowX.leftCon {Φ = Φ} {X = X} {d = ≻} {N = N} {w = w} {δs = δs}
          {δt = δt} {α = α} {σt = σt} (sealI h) (s≤s z≤n) cb s
          (from (𝒱-XY ≻ (suc k) x w {δ = δt}) r))))

-- a paired variable
rev-var : ∀ d n {Φ : Corr Δ Δ′} {Z Y′} (z : Φ ∋ Z ↔ Y′) w {X} {N}
    {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
  → ConvI d N w m α δs δt σs σt
  → (s : Spot α) (s′ : RSpot (rconv m σt)) → n ≤ N
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (X⊑Y z) w δs Vl Vr
  → ℰ d n (X⊑Y z) w δt (Vl ⟨ rev s (repM m (δl δt)) (δl δs Z) ⟩)
      (revM (rconv m σt) s′ (σs Y′) Vr)
rev-var d n z w {m = m-none R rc} h s s′ le vl vr r =
  otherRevP h z tt n s s′ vl vr r
rev-var d n {Z = Z} z w {X} {m = m-pair x α′} h s s′ le vl vr r
    with Z ≟ X
rev-var d n {Z = Z} z w {X} {m = m-pair x α′} h s s′ le vl vr r
    | no ne =
  otherRevP h z ne n s s′ vl vr r
rev-var d n {Z = .X} z w {X} {m = m-pair x α′} h s s′ le vl vr r
    | yes refl with ↔-functional x z
rev-var d n {Z = .X} z w {X} {m = m-pair x α′} h s s′ le vl vr r
    | yes refl | refl with ↔-unique x z
rev-var d n {Z = .X} .x w {X} {m = m-pair x α′} h s s′ le vl vr r
    | yes refl | refl | refl =
  rev-pairX d n x w h s s′ le vl vr r
rev-var d n {Z = Z} z w {X} {m = m-dead x} h s s′ le vl vr r with Z ≟ X
rev-var d n {Z = Z} z w {X} {m = m-dead x} h s s′ le vl vr r | no ne =
  otherRevP h z ne n s s′ vl vr r
rev-var d n {Z = .X} z w {X} {m = m-dead x} h s s′ le vl vr r
    | yes refl =
  ⊥-elim (↔-dead-⊥ z x)
rev-var d n {Z = Z} z w {X} {m = m-left} h s s′ le vl vr r with Z ≟ X
rev-var d n {Z = Z} z w {X} {m = m-left} h s s′ le vl vr r | no ne =
  otherRevP h z ne n s s′ vl vr r
rev-var d n {Z = .X} z w {X} {m = m-left} h s s′ le vl vr r | yes refl =
  rev-leftX d n z w h s le vl vr r

con-var : ∀ d n {Φ : Corr Δ Δ′} {Z Y′} (z : Φ ∋ Z ↔ Y′) w {X} {N}
    {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
  → ConvI d N w m α δs δt σs σt
  → (s : Spot α) (s′ : RSpot (rconv m σt)) → n ≤ N
  → ConM d m (rconv m σt) n N
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d n (X⊑Y z) w δt Wl Wr
  → ℰ d n (X⊑Y z) w δs (Wl ⟨ con s (repM m (δl δt)) (δl δs Z) ⟩)
      (conM (rconv m σt) s′ (σs Y′) Wr)
con-var d n z w {m = m-none R rc} h s s′ le cb wl wr r =
  otherConP h z tt n s s′ wl wr r
con-var d n {Z = Z} z w {X} {m = m-pair x α′} h s s′ le cb wl wr r
    with Z ≟ X
con-var d n {Z = Z} z w {X} {m = m-pair x α′} h s s′ le cb wl wr r
    | no ne =
  otherConP h z ne n s s′ wl wr r
con-var d n {Z = .X} z w {X} {m = m-pair x α′} h s s′ le cb wl wr r
    | yes refl with ↔-functional x z
con-var d n {Z = .X} z w {X} {m = m-pair x α′} h s s′ le cb wl wr r
    | yes refl | refl with ↔-unique x z
con-var ≺ n {Z = .X} .x w {X} {m = m-pair x α′} h s s′ le cb wl wr r
    | yes refl | refl | refl =
  con-pairX ≺ n x w h s s′ cb wl wr r
con-var ≻ n {Z = .X} .x w {X} {m = m-pair x α′} h s s′ le cb wl wr r
    | yes refl | refl | refl =
  con-pairX ≻ n x w h s s′ cb wl wr r
con-var d n {Z = Z} z w {X} {m = m-dead x} h s s′ le cb wl wr r
    with Z ≟ X
con-var d n {Z = Z} z w {X} {m = m-dead x} h s s′ le cb wl wr r
    | no ne =
  otherConP h z ne n s s′ wl wr r
con-var d n {Z = .X} z w {X} {m = m-dead x} h s s′ le cb wl wr r
    | yes refl =
  ⊥-elim (↔-dead-⊥ z x)
con-var d n {Z = Z} z w {X} {m = m-left} h s s′ le cb wl wr r
    with Z ≟ X
con-var d n {Z = Z} z w {X} {m = m-left} h s s′ le cb wl wr r
    | no ne =
  otherConP h z ne n s s′ wl wr r
con-var d n {Z = .X} z w {X} {m = m-left} h s s′ le cb wl wr r
    | yes refl =
  con-leftX d n z w h s cb wl wr r

------------------------------------------------------------------------
-- Functions
------------------------------------------------------------------------

-- the left conversion, renamed into a future
module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {w w′ : World}
    (e : w′ ⊒ w) (m : CMode Φ X (ΔL w) (storeR w)) where

  revRen : ∀ {α} (s : Spot α) (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w))
      (Q : Term (ΔL w′)) C
    → Q ⟨ rev (renₛ (ρL e) s) (repM (CMode-↑ (ρL e) (ρS e) m) (δl (δt ↑ᴵ e)))
            (substᵗ (δl (δs ↑ᴵ e)) C) ⟩
      ≡ Q ⟨ renameᵐ⇝ (ρL e) (rev s (repM m (δl δt)) (substᵗ (δl δs) C)) ⟩
  revRen s δs δt Q C =
    trans (⟨rev⟩-≡ refl (renₛ (ρL e) s) (repM-↑ (ρL e) (ρS e) m (δl δt))
            refl)
      (sym (⟨⟩-pk (rev-ren (ρL e) s (repM m (δl δt)) (δl δs) C)))

  conRen : ∀ {α} (s : Spot α) (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w))
      (Q : Term (ΔL w′)) C
    → Q ⟨ con (renₛ (ρL e) s) (repM (CMode-↑ (ρL e) (ρS e) m) (δl (δt ↑ᴵ e)))
            (substᵗ (δl (δs ↑ᴵ e)) C) ⟩
      ≡ Q ⟨ renameᵐ⇝ (ρL e) (con s (repM m (δl δt)) (substᵗ (δl δs) C)) ⟩
  conRen s δs δt Q C =
    trans (⟨con⟩-≡ refl (renₛ (ρL e) s) (repM-↑ (ρL e) (ρS e) m (δl δt))
            refl)
      (sym (⟨⟩-pk (con-ren (ρL e) s (repM m (δl δt)) (δl δs) C)))

-- the right side's spot, moved to a future along an equation of its
-- conversion
RS-↑ : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) {rc : RConv Θ} {rc′ : RConv Θ′}
  → rc′ ≡ renRConv ρ rc → RSpot rc → RSpot rc′
RS-↑ ρ {rc} eq s′ = subst RSpot (sym eq) (renRS ρ rc s′)

revF-≡ : ∀ {Θ} {rc rc′ : RConv Θ} (eq : rc ≡ rc′) (s′ : RSpot rc′) {T}
  → revFrame rc (subst RSpot (sym eq) s′) T ≡ revFrame rc′ s′ T
revF-≡ refl s′ = refl

conF-≡ : ∀ {Θ} {rc rc′ : RConv Θ} (eq : rc ≡ rc′) (s′ : RSpot rc′) {T}
  → conFrame rc (subst RSpot (sym eq) s′) T ≡ conFrame rc′ s′ T
conF-≡ refl s′ = refl

-- the right conversion, renamed into a future
module _ {Δ′} {w w′ : World} (e : w′ ⊒ w) {rc : RConv (storeR w)}
    {rc′ : RConv (storeR w′)} (eq : rc′ ≡ renRConv (ρS e) rc)
    (s′ : RSpot rc) (σs : Δ′ ⇒ˢ storeR w) (Q : Term (storeR w′)) where

  revM-↑ : ∀ C → revM rc′ (RS-↑ (ρS e) eq s′) (substᵗ (σs ↑ˢ e) C) Q
    ≡ mplug (renameMFrame (ρS e) (revFrame rc s′ (substᵗ σs C))) Q
  revM-↑ C = trans (revM-≡ eq (renRS (ρS e) rc s′) refl)
    (sym (revFrame-ren (ρS e) rc s′ σs C Q))

  conM-↑ : ∀ C → conM rc′ (RS-↑ (ρS e) eq s′) (substᵗ (σs ↑ˢ e) C) Q
    ≡ mplug (renameMFrame (ρS e) (conFrame rc s′ (substᵗ σs C))) Q
  conM-↑ C = trans (conM-≡ eq (renRS (ρS e) rc s′) refl)
    (sym (conFrame-ren (ρS e) rc s′ σs C Q))

-- a value converted, renamed into a future
module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {w w′ : World}
    (e : w′ ⊒ w) (m : CMode Φ X (ΔL w) (storeR w)) {α}
    (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)) (σs : Δ′ ⇒ˢ storeR w)
    (RF : RConv (storeR w)) {RF′ : RConv (storeR w′)}
    (eq : RF′ ≡ renRConv (ρS e) RF) (s : Spot α) (s′ : RSpot RF) where

  revV≡ : ∀ (Vl : Term (ΔL w)) (Vr : Term (storeR w)) C C′
    → (renameᵗᵐ (ρL e) Vl ⟨ rev (renₛ (ρL e) s)
          (repM (CMode-↑ (ρL e) (ρS e) m) (δl (δt ↑ᴵ e)))
          (substᵗ (δl (δs ↑ᴵ e)) C) ⟩
       ≡ renameᵗᵐ (ρL e) (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) C) ⟩))
    × (revM RF′ (RS-↑ (ρS e) eq s′) (substᵗ (σs ↑ˢ e) C′)
         (renameᵗᵐ (ρS e) Vr)
       ≡ renameᵗᵐ (ρS e) (revM RF s′ (substᵗ σs C′) Vr))
  revV≡ Vl Vr C C′ =
    revRen e m s δs δt (renameᵗᵐ (ρL e) Vl) C ,
    trans (revM-≡ eq (renRS (ρS e) RF s′) refl)
      (sym (revM-ren (ρS e) RF s′ σs C′ Vr))

  conV≡ : ∀ (Wl : Term (ΔL w)) (Wr : Term (storeR w)) C C′
    → (renameᵗᵐ (ρL e) Wl ⟨ con (renₛ (ρL e) s)
          (repM (CMode-↑ (ρL e) (ρS e) m) (δl (δt ↑ᴵ e)))
          (substᵗ (δl (δs ↑ᴵ e)) C) ⟩
       ≡ renameᵗᵐ (ρL e) (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) C) ⟩))
    × (conM RF′ (RS-↑ (ρS e) eq s′) (substᵗ (σs ↑ˢ e) C′)
         (renameᵗᵐ (ρS e) Wr)
       ≡ renameᵗᵐ (ρS e) (conM RF s′ (substᵗ σs C′) Wr))
  conV≡ Wl Wr C C′ =
    conRen e m s δs δt (renameᵗᵐ (ρL e) Wl) C ,
    trans (conM-≡ eq (renRS (ρS e) RF s′) refl)
      (sym (conM-ren (ρS e) RF s′ σs C′ Wr))

-- the right side's conversion of a mode, and how it moves to futures:
-- by the mode in the main lemma, none in the lemma at `★`
module FunConv {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} (d : Dir) (N : ℕ)
    {A A′ B B′} (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′)
    (RF : ∀ {ΘL ΘR} → CMode Φ X ΘL ΘR → (Δ′ ⇒ˢ ΘR) → RConv ΘR)
    (RF-↑ : ∀ {ΘL ΘR ΘL′ ΘR′} (ρL : ΘL ↪ᵗ ΘL′) (ρR : ΘR ↪ᵗ ΘR′)
       (m : CMode Φ X ΘL ΘR) σ
       → RF (CMode-↑ ρL ρR m) (λ Y → renameᵗ (toRenameᵗ ρR) (σ Y))
         ≡ renRConv ρR (RF m σ))
    (revp : ∀ {w m α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt A′
       → ∀ {k} → k ≤ N
       → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
       → ℰ d k p w δt (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (revM (RF m σt) s′ (substᵗ σs A′) Vr))
    (conp : ∀ {w m α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt A′
       → ∀ {k} → ConM d m (RF m σt) k N
       → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d k p w δt Wl Wr
       → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (conM (RF m σt) s′ (substᵗ σs A′) Wr))
    (revq : ∀ {w m α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt B′
       → ∀ {k} → k ≤ N
       → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k q w δs Vl Vr
       → ℰ d k q w δt (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) B) ⟩)
           (revM (RF m σt) s′ (substᵗ σs B′) Vr))
    (conq : ∀ {w m α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt B′
       → ∀ {k} → ConM d m (RF m σt) k N
       → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d k q w δt Wl Wr
       → ℰ d k q w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) B) ⟩)
           (conM (RF m σt) s′ (substᵗ σs B′) Wr))
    (revT : ∀ {w m α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt A′
       → ∀ {V} → Typedᴿ w (substᵗ (δr δs) A′) V
       → Typedᴿ w (substᵗ (δr δt) A′)
           (revM (RF m σt) s′ (substᵗ σs A′) V))
    (conT : ∀ {w m α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt A′
       → ∀ {V} → Typedᴿ w (substᵗ (δr δt) A′) V
       → Typedᴿ w (substᵗ (δr δs) A′)
           (conM (RF m σt) s′ (substᵗ σs A′) V))
    where

  private
    -- the right side's spot in a future
    sR : ∀ {w w′} (e : w′ ⊒ w) (m : CMode Φ X (ΔL w) (storeR w)) σt
      → RSpot (RF m σt) → RSpot (RF (CMode-↑ (ρL e) (ρS e) m) (σt ↑ˢ e))
    sR e m σt = RS-↑ (ρS e) (RF-↑ (ρL e) (ρS e) m σt)

  -- a converted function applied, in the world of the function
  rev-at : ∀ {n} w {m α δs δt σs σt}
      (h : ConvI d N w m α δs δt σs σt) (s : Spot α)
      (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt (A′ ⇒ B′) → n ≤ N
    → ∀ {Vl Vr} → Value Vl → Value Vr → funRel d n p q w δs Vl Vr
    → ∀ {Ul Ur} → Value Ul → Value Ur → 𝒱 d n p w δt Ul Ur
    → Typedᴿ w (substᵗ (δr δt) A′) Ur
    → ℰ d n q w δt
        ((Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (A ⇒ B)) ⟩) · Ul)
        (revM (RF m σt) s′ (substᵗ σs (A′ ⇒ B′)) Vr · Ur)
  rev-at w {m} {α} {δs} {δt} {σs} {σt} h s s′ ps le {Vl} {Vr} vl vr f
      {Ul} {Ur} ul ur a tU =
    ℰ-app-steps d q w (RF m σt) le (β-⇒ vl ul)
      (rightApp (RF m σt) s′ vr ur)
      (λ {j} j≤n cb →
        app-core d j p q w vl vr
          (just (cast (rev s (repM m (δl δt)) (substᵗ (δl δs) B))))
          (revFrame (RF m σt) s′ (substᵗ σs B′))
          (conT h (flipRS (RF m σt) s′) (PreM-⇒₁ ps) tU)
          (conp h (flipₛ s) (flipRS (RF m σt) s′) (PreM-⇒₁ ps)
            (ConB→ConMb d (isNone m) (RF m σt) cb)
            ul ur (𝒱-down d j≤n p w a))
          (funRel-down d j≤n p q w f)
          (λ e₂ {k} k≤j {Ql} {Qr} ql qr r →
            ℰᵍ-≡ (revRen e₂ m s δs δt Ql B)
              (revM-↑ e₂ (RF-↑ (ρL e₂) (ρS e₂) m σt) s′ σs Qr B′)
              (revq (ConvI-↑ e₂ h) (renₛ (ρL e₂) s) (sR e₂ m σt s′)
                (PreM-↑ (PreM-⇒₂ ps) e₂ (RF-↑ (ρL e₂) (ρS e₂) m σt))
                (≤-trans k≤j (≤-trans j≤n le)) ql qr r)))

  con-at : ∀ {n} w {m α δs δt σs σt} (h : ConvI d N w m α δs δt σs σt)
      (s : Spot α) (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt (A′ ⇒ B′) → ConM d m (RF m σt) n N
    → ∀ {Wl Wr} → Value Wl → Value Wr → funRel d n p q w δt Wl Wr
    → ∀ {Ul Ur} → Value Ul → Value Ur → 𝒱 d n p w δs Ul Ur
    → Typedᴿ w (substᵗ (δr δs) A′) Ur
    → ℰ d n q w δs
        ((Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (A ⇒ B)) ⟩) · Ul)
        (conM (RF m σt) s′ (substᵗ σs (A′ ⇒ B′)) Wr · Ur)
  con-at w {m} {α} {δs} {δt} {σs} {σt} h s s′ ps cb {Wl} {Wr} wl wr f
      {Ul} {Ur} ul ur a tU =
    ℰ-app-steps d q w (RF m σt) (ConMb-≤ d (isNone m) (RF m σt) cb)
      (β-⇒ wl ul) (rightAppC (RF m σt) s′ wr ur)
      (λ {j} j≤n cb′ →
        app-core d j p q w wl wr
          (just (cast (con s (repM m (δl δt)) (substᵗ (δl δs) B))))
          (conFrame (RF m σt) s′ (substᵗ σs B′))
          (revT h (flipRS (RF m σt) s′) (PreM-⇒₁ ps) tU)
          (revp h (flipₛ s) (flipRS (RF m σt) s′) (PreM-⇒₁ ps)
            (≤-trans j≤n (ConMb-≤ d (isNone m) (RF m σt) cb)) ul ur
            (𝒱-down d j≤n p w a))
          (funRel-down d j≤n p q w f)
          (λ e₂ {k} k≤j {Ql} {Qr} ql qr r →
            ℰᵍ-≡ (conRen e₂ m s δs δt Ql B)
              (conM-↑ e₂ (RF-↑ (ρL e₂) (ρS e₂) m σt) s′ σs Qr B′)
              (conq (ConvI-↑ e₂ h) (renₛ (ρL e₂) s) (sR e₂ m σt s′)
                (PreM-↑ (PreM-⇒₂ ps) e₂ (RF-↑ (ρL e₂) (ρS e₂) m σt))
                (ConM-↑ d (ρL e₂) (ρS e₂) m (RF-↑ (ρL e₂) (ρS e₂) m σt)
                  (≤-trans k≤j j≤n) cb)
                ql qr r)))

  fun-rev : ∀ {n w m α δs δt σs σt} (h : ConvI d N w m α δs δt σs σt)
      (s : Spot α) (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt (A′ ⇒ B′) → n ≤ N
    → ∀ {Vl Vr} → Value Vl → Value Vr → funRel d n p q w δs Vl Vr
    → funRel d n p q w δt
        (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (A ⇒ B)) ⟩)
        (revM (RF m σt) s′ (substᵗ σs (A′ ⇒ B′)) Vr)
  fun-rev {n} {w} {m} {α} {δs} {δt} {σs} {σt} h s s′ ps le {Vl} {Vr} vl vr
      f {w′} e {n′} le′ Ul Ur ul ur a tU =
    ℰᵍ-map d n′ w′ (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) q w″)
      (ℰᵍ-≡ (cong (_· Ul) (proj₁ eqs)) (cong (_· Ur) (proj₂ eqs))
        (rev-at w′ (ConvI-↑ e h) (renₛ (ρL e) s) (sR e m σt s′)
          (PreM-↑ ps e (RF-↑ (ρL e) (ρS e) m σt))
          (≤-trans (≤′⇒≤ le′) le)
          (renameᵗᵐ-preserves-Value (ρL e) vl)
          (renameᵗᵐ-preserves-Value (ρS e) vr)
          (funRel-down d (≤′⇒≤ le′) p q w′ (funRel-mono d n p q e f))
          ul ur (𝒱≤-cast d le′ ≤′-refl p w′ a) tU))
    where
    eqs = revV≡ e m δs δt σs (RF m σt) (RF-↑ (ρL e) (ρS e) m σt) s s′
      Vl Vr (A ⇒ B) (A′ ⇒ B′)

  fun-con : ∀ {n w m α δs δt σs σt} (h : ConvI d N w m α δs δt σs σt)
      (s : Spot α) (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt (A′ ⇒ B′) → ConM d m (RF m σt) n N
    → ∀ {Wl Wr} → Value Wl → Value Wr → funRel d n p q w δt Wl Wr
    → funRel d n p q w δs
        (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (A ⇒ B)) ⟩)
        (conM (RF m σt) s′ (substᵗ σs (A′ ⇒ B′)) Wr)
  fun-con {n} {w} {m} {α} {δs} {δt} {σs} {σt} h s s′ ps cb {Wl} {Wr} wl wr
      f {w′} e {n′} le′ Ul Ur ul ur a tU =
    ℰᵍ-map d n′ w′ (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) q w″)
      (ℰᵍ-≡ (cong (_· Ul) (proj₁ eqs)) (cong (_· Ur) (proj₂ eqs))
        (con-at w′ (ConvI-↑ e h) (renₛ (ρL e) s) (sR e m σt s′)
          (PreM-↑ ps e (RF-↑ (ρL e) (ρS e) m σt))
          (ConM-↑ d (ρL e) (ρS e) m (RF-↑ (ρL e) (ρS e) m σt)
            (≤′⇒≤ le′) cb)
          (renameᵗᵐ-preserves-Value (ρL e) wl)
          (renameᵗᵐ-preserves-Value (ρS e) wr)
          (funRel-down d (≤′⇒≤ le′) p q w′ (funRel-mono d n p q e f))
          ul ur (𝒱≤-cast d le′ ≤′-refl p w′ a) tU))
    where
    eqs = conV≡ e m δs δt σs (RF m σt) (RF-↑ (ρL e) (ρS e) m σt) s s′
      Wl Wr (A ⇒ B) (A′ ⇒ B′)

------------------------------------------------------------------------
-- `∀⊑∀`: both sides instantiate at a new pair of names
------------------------------------------------------------------------

-- the left's type application takes a pure `β-∀•` step, and the right's
-- too where it converts; the bodies are then converted at the new
-- names, by the induction hypotheses
module PairConv (d : Dir) (N : ℕ) {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    (p : pair Φ ⊢ A ⊑ B)
    (revIH : ∀ {w X′} {m : CMode (pair Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) (s′ : RSpot (rconv m σt))
       → PreM w (rconv m σt) δs δt σs σt B → ∀ {k} → k ≤ N
       → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
       → ℰ d k p w δt (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (revM (rconv m σt) s′ (substᵗ σs B) Vr))
    (conIH : ∀ {w X′} {m : CMode (pair Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) (s′ : RSpot (rconv m σt))
       → PreM w (rconv m σt) δs δt σs σt B → ∀ {k}
       → ConM d m (rconv m σt) k N
       → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d k p w δt Wl Wr
       → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (conM (rconv m σt) s′ (substᵗ σs B) Wr))
    where

  -- the clause's body at the new names np, in the clause's world
  module Body {w : World} {X} {m : CMode Φ X (ΔL w) (storeR w)}
      {α δs δt σs σt} (h : ConvI d N w m α δs δt σs σt) (s : Spot α)
      (s′ : RSpot (rconv m σt)) (ps : PreM w (rconv m σt) δs δt σs σt (`∀ B))
      (np : NewPair w) (t : Tag (suc (ΔL w)) (ΔRᴺ np)) where

    private
      w₁ = pairW w np t
      e₁ = pairW⊒ w np t
      m₁ = CMode-pair (CMode-↑ wk↪ᵗ wk↪ᵗ m)
      σs₁ = (＇ zero) •ˢ (σs ↑ˢ e₁)
      σt₁ = (＇ zero) •ˢ (σt ↑ˢ e₁)
      rc = rconv m σt
      R = repM m (δl δt)
      h₁ = ConvI-pairW h np t

      rc≡ : rconv m₁ σt₁ ≡ renRConv wk↪ᵗ rc
      rc≡ = trans (rconv-pair (CMode-↑ wk↪ᵗ wk↪ᵗ m) (σt ↑ˢ e₁) (＇ zero))
        (rconv-↑ wk↪ᵗ wk↪ᵗ m σt)

      rc₁≡ : rconv m₁ σt₁ ≡ sucRC rc
      rc₁≡ = trans rc≡ (renRConv-wk rc)

      -- the body's spots, read at the shifted α
      s₁ : Spot (toRenameᵗ wk↪ᵗ α)
      s₁ = moveₛ (sym (toRename-wk-eq α)) (sucₛ s)

      s₁′ : RSpot (rconv m₁ σt₁)
      s₁′ = subst RSpot (sym rc₁≡) (sucRS rc s′)

      pm₁ : PreM w₁ (rconv m₁ σt₁) (pairI np δs) (pairI np δt) σs₁ σt₁ B
      pm₁ = PreM-body (PreM-↑ ps e₁ refl) rc≡ (＇ zero)

      R≡ : repM m₁ (δl (pairI np δt)) ≡ ⇑ᵗ R
      R≡ = trans (repM-pair (CMode-↑ wk↪ᵗ wk↪ᵗ m) (δl (δt ↑ᴾ np)) (＇ zero))
        (trans (repM-↑ wk↪ᵗ wk↪ᵗ m (δl δt)) (renameᵗ-wk-eq R))

      sR : ∀ {w₂} (e₂ : w₂ ⊒ w₁)
        → RSpot (rconv (CMode-↑ (ρL e₂) (ρS e₂) m₁) (σt₁ ↑ˢ e₂))
      sR e₂ = RS-↑ (ρS e₂) (rconv-↑ (ρL e₂) (ρS e₂) m₁ σt₁) s₁′

    revBody : ∀ {n} → n ≤ N → ∀ {Vl Vr} → Value Vl → Value Vr
      → (∀ {k} → k ≤′ n → ℰ d k p w₁ (pairI np δs) (Vl •) (Vr •))
      → ℰ d n p w₁ (pairI np δt)
          ((Vl ⟨ rev s R (substᵗ (δl δs) (`∀ A)) ⟩) •)
          (revM rc s′ (substᵗ σs (`∀ B)) Vr •)
    revBody {n} le {Vl} {Vr} vl vr body =
      ℰ-app-steps d p w₁ (sucRC rc) ≤-refl (β-∀• vl) (rightAll rc s′ vr)
        (λ {j} j≤n cb →
          ℰ-bind₂ d j p p w₁ {δ₁ = pairI np δs} {δ₂ = pairI np δt}
            (just (cast (rev (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
            (revFrame (sucRC rc) (sucRS rc s′) (substᵗ (extsᵗ σs) B))
            (body (≤⇒≤′ j≤n))
            (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
              ℰᵍ-≡
                (trans (revRen e₂ m₁ s₁ (pairI np δs) (pairI np δt) Ql A)
                  (⟨rev⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                    (open-wk (δl δs) A)))
                (trans (revM-↑ e₂ (rconv-↑ (ρL e₂) (ρS e₂) m₁ σt₁) s₁′ σs₁
                         Qr B)
                  (cong (λ F → mplug (renameMFrame (ρS e₂) F) Qr)
                    (trans (revF-≡ rc₁≡ (sucRS rc s′))
                      (cong (revFrame (sucRC rc) (sucRS rc s′))
                        (open-wk σs B)))))
                (revIH (ConvI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) (sR e₂)
                  (PreM-↑ pm₁ e₂ (rconv-↑ (ρL e₂) (ρS e₂) m₁ σt₁))
                  (≤-trans k≤j (≤-trans j≤n le)) ql qr q)))

    conBody : ∀ {n} → ConM d m rc n N → ∀ {Wl Wr} → Value Wl → Value Wr
      → (∀ {k} → k ≤′ n → ℰ d k p w₁ (pairI np δt) (Wl •) (Wr •))
      → ℰ d n p w₁ (pairI np δs)
          ((Wl ⟨ con s R (substᵗ (δl δs) (`∀ A)) ⟩) •)
          (conM rc s′ (substᵗ σs (`∀ B)) Wr •)
    conBody {n} cb {Wl} {Wr} wl wr body =
      ℰ-app-steps d p w₁ (sucRC rc) ≤-refl (β-∀• wl) (rightAllC rc s′ wr)
        (λ {j} j≤n cb′ →
          ℰ-bind₂ d j p p w₁ {δ₁ = pairI np δt} {δ₂ = pairI np δs}
            (just (cast (con (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
            (conFrame (sucRC rc) (sucRS rc s′) (substᵗ (extsᵗ σs) B))
            (body (≤⇒≤′ j≤n))
            (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
              ℰᵍ-≡
                (trans (conRen e₂ m₁ s₁ (pairI np δs) (pairI np δt) Ql A)
                  (⟨con⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                    (open-wk (δl δs) A)))
                (trans (conM-↑ e₂ (rconv-↑ (ρL e₂) (ρS e₂) m₁ σt₁) s₁′ σs₁
                         Qr B)
                  (cong (λ F → mplug (renameMFrame (ρS e₂) F) Qr)
                    (trans (conF-≡ rc₁≡ (sucRS rc s′))
                      (cong (conFrame (sucRC rc) (sucRS rc s′))
                        (open-wk σs B)))))
                (conIH (ConvI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) (sR e₂)
                  (PreM-↑ pm₁ e₂ (rconv-↑ (ρL e₂) (ρS e₂) m₁ σt₁))
                  (ConM-↑ d (ρL e₂) (ρS e₂) m₁
                    (rconv-↑ (ρL e₂) (ρS e₂) m₁ σt₁) (≤-trans k≤j j≤n)
                    (ConM-pair d wk↪ᵗ wk↪ᵗ m rc≡ ≤-refl cb))
                  ql qr q)))

  revV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
      (h : ConvI d N w m α δs δt σs σt)
      (s : Spot α) (s′ : RSpot (rconv m σt))
    → PreM w (rconv m σt) δs δt σs σt (`∀ B) → n ≤ N
    → ∀ {Vl Vr} → Value Vl → Value Vr → allPair d n p w δs Vl Vr
    → allPair d n p w δt
        (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩)
        (revM (rconv m σt) s′ (substᵗ σs (`∀ B)) Vr)
  revV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s s′ ps le {Vl} {Vr} vl vr
      r {w′} e {n′} le′ np =
    proj₁ tr , ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p w″)
      (ℰᵍ-≡ (cong _• (proj₁ eqs)) (cong _• (proj₂ eqs))
        (Body.revBody (ConvI-↑ e h) (renₛ (ρL e) s)
          (RS-↑ (ρS e) (rconv-↑ (ρL e) (ρS e) m σt) s′)
          (PreM-↑ ps e (rconv-↑ (ρL e) (ρS e) m σt)) np (proj₁ tr)
          (≤-trans (≤′⇒≤ le′) le)
          (renameᵗᵐ-preserves-Value (ρL e) vl)
          (renameᵗᵐ-preserves-Value (ρS e) vr)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p _
            (ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p w″)
              (proj₂ tr)))))
    where
    tr = r e le′ np
    eqs = revV≡ e m δs δt σs (rconv m σt) (rconv-↑ (ρL e) (ρS e) m σt) s s′
      Vl Vr (`∀ A) (`∀ B)

  conV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
      (h : ConvI d N w m α δs δt σs σt)
      (s : Spot α) (s′ : RSpot (rconv m σt))
    → PreM w (rconv m σt) δs δt σs σt (`∀ B) → ConM d m (rconv m σt) n N
    → ∀ {Wl Wr} → Value Wl → Value Wr → allPair d n p w δt Wl Wr
    → allPair d n p w δs
        (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩)
        (conM (rconv m σt) s′ (substᵗ σs (`∀ B)) Wr)
  conV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s s′ ps cb {Wl} {Wr} wl wr
      r {w′} e {n′} le′ np =
    proj₁ tr , ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p w″)
      (ℰᵍ-≡ (cong _• (proj₁ eqs)) (cong _• (proj₂ eqs))
        (Body.conBody (ConvI-↑ e h) (renₛ (ρL e) s)
          (RS-↑ (ρS e) (rconv-↑ (ρL e) (ρS e) m σt) s′)
          (PreM-↑ ps e (rconv-↑ (ρL e) (ρS e) m σt)) np (proj₁ tr)
          (ConM-↑ d (ρL e) (ρS e) m (rconv-↑ (ρL e) (ρS e) m σt)
            (≤′⇒≤ le′) cb)
          (renameᵗᵐ-preserves-Value (ρL e) wl)
          (renameᵗᵐ-preserves-Value (ρS e) wr)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p _
            (ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p w″)
              (proj₂ tr)))))
    where
    tr = r e le′ np
    eqs = conV≡ e m δs δt σs (rconv m σt) (rconv-↑ (ρL e) (ρS e) m σt) s s′
      Wl Wr (`∀ A) (`∀ B)

------------------------------------------------------------------------
-- `∀⊑`: only the left instantiates, at a new left name
------------------------------------------------------------------------

-- g is the slack of the clause's stage over the bound
module OnlyConv (d : Dir) (g : ℕ) (N : ℕ) {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    (p : only Φ ⊢ A ⊑ B)
    (RF : ∀ {Δ₀} {Ψ : Corr Δ₀ Δ′} {X′ : TyVar Δ₀} {ΘL ΘR}
       → CMode Ψ X′ ΘL ΘR → (Δ′ ⇒ˢ ΘR) → RConv ΘR)
    (RF-↑ : ∀ {Δ₀} {Ψ : Corr Δ₀ Δ′} {X′ : TyVar Δ₀} {ΘL ΘR ΘL′ ΘR′}
       (ρL : ΘL ↪ᵗ ΘL′) (ρR : ΘR ↪ᵗ ΘR′) (m : CMode Ψ X′ ΘL ΘR) σ
       → RF (CMode-↑ ρL ρR m) (λ Y → renameᵗ (toRenameᵗ ρR) (σ Y))
         ≡ renRConv ρR (RF m σ))
    (RF-only : ∀ {Δ₀} {Ψ : Corr Δ₀ Δ′} {X′ : TyVar Δ₀} {ΘL ΘR}
       (m : CMode Ψ X′ ΘL ΘR) σ → RF (CMode-only m) σ ≡ RF m σ)
    (revIH : ∀ {w X′} {m : CMode (only Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt B → ∀ {k} → k ≤ g + N
       → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
       → ℰ d k p w δt (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (revM (RF m σt) s′ (substᵗ σs B) Vr))
    (conIH : ∀ {w X′} {m : CMode (only Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt B → ∀ {k}
       → ConM d m (RF m σt) k (g + N)
       → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d k p w δt Wl Wr
       → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (conM (RF m σt) s′ (substᵗ σs B) Wr))
    where

  -- the clause's body at the new name ow, in the clause's world
  module Body {w : World} {X} {m : CMode Φ X (ΔL w) (storeR w)}
      {α δs δt σs σt} (h : ConvI d N w m α δs δt σs σt) (s : Spot α)
      (s′ : RSpot (RF m σt)) (ps : PreM w (RF m σt) δs δt σs σt B)
      (ow : NewOnly w) (t : Tag (suc (ΔL w)) (ΔR w)) where

    private
      w₁ = onlyW w ow t
      e₁ = onlyW⊒ w ow t
      m₁ = CMode-only (CMode-↑ wk↪ᵗ id↪ᵗ m)
      σs₁ = σs ↑ˢ e₁
      σt₁ = σt ↑ˢ e₁
      rc = RF m σt
      R = repM m (δl δt)
      h₁ = ConvI-onlyW h ow t

      rc≡ : RF m₁ σt₁ ≡ renRConv id↪ᵗ rc
      rc≡ = trans (RF-only (CMode-↑ wk↪ᵗ id↪ᵗ m) σt₁)
        (RF-↑ wk↪ᵗ id↪ᵗ m σt)

      rc₁≡ : RF m₁ σt₁ ≡ rc
      rc₁≡ = trans rc≡ (renRConv-id rc)

      s₁ : Spot (toRenameᵗ wk↪ᵗ α)
      s₁ = moveₛ (sym (toRename-wk-eq α)) (sucₛ s)

      s₁′ : RSpot (RF m₁ σt₁)
      s₁′ = subst RSpot (sym rc₁≡) s′

      pm₁ : PreM w₁ (RF m₁ σt₁) (onlyI ow δs) (onlyI ow δt) σs₁ σt₁ B
      pm₁ = PreM-re refl refl (PreM-↑ ps e₁ rc≡)

      R≡ : repM m₁ (δl (onlyI ow δt)) ≡ ⇑ᵗ R
      R≡ = trans (repM-only (CMode-↑ wk↪ᵗ id↪ᵗ m) (δl (δt ↑ᴼ ow)) (＇ zero))
        (trans (repM-↑ wk↪ᵗ id↪ᵗ m (δl δt)) (renameᵗ-wk-eq R))

      B≡ : substᵗ σs₁ B ≡ substᵗ σs B
      B≡ = substᵗ-cong B (λ Y → renameTy-id (σs Y))

      sR : ∀ {w₂} (e₂ : w₂ ⊒ w₁)
        → RSpot (RF (CMode-↑ (ρL e₂) (ρS e₂) m₁) (σt₁ ↑ˢ e₂))
      sR e₂ = RS-↑ (ρS e₂) (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁) s₁′

    revBody : ∀ {n} → n ≤ g + N → ∀ {Vl Vr} → Value Vl → Value Vr
      → (∀ {k} → k ≤′ n → ℰ d k p w₁ (onlyI ow δs) (Vl •) Vr)
      → ℰ d n p w₁ (onlyI ow δt)
          ((Vl ⟨ rev s R (substᵗ (δl δs) (`∀ A)) ⟩) •)
          (revM rc s′ (substᵗ σs B) Vr)
    revBody {n} le {Vl} {Vr} vl vr body =
      ℰᵍ-≡ refl (revM-≡ rc₁≡ s′ B≡)
        (ℰ-app-steps d p w₁ nothing ≤-refl (β-∀• vl) refl
          (λ {j} j≤n cb →
            ℰ-bind₂ d j p p w₁ {δ₁ = onlyI ow δs} {δ₂ = onlyI ow δt}
              (just (cast (rev (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
              (revFrame (RF m₁ σt₁) s₁′ (substᵗ σs₁ B))
              (body (≤⇒≤′ j≤n))
              (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
                ℰᵍ-≡
                  (trans (revRen e₂ m₁ s₁ (onlyI ow δs) (onlyI ow δt) Ql A)
                    (⟨rev⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                      (open-wk (δl δs) A)))
                  (revM-↑ e₂ (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁) s₁′ σs₁ Qr B)
                  (revIH (ConvI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) (sR e₂)
                    (PreM-↑ pm₁ e₂ (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁))
                    (≤-trans k≤j (≤-trans j≤n le)) ql qr q))))

    conBody : ∀ {n} → ConM d m rc n (g + N) → ∀ {Wl Vr} → Value Wl
      → Value Vr
      → (∀ {k} → k ≤′ n → ℰ d k p w₁ (onlyI ow δt) (Wl •) Vr)
      → ℰ d n p w₁ (onlyI ow δs)
          ((Wl ⟨ con s R (substᵗ (δl δs) (`∀ A)) ⟩) •)
          (conM rc s′ (substᵗ σs B) Vr)
    conBody {n} cb {Wl} {Vr} wl vr body =
      ℰᵍ-≡ refl (conM-≡ rc₁≡ s′ B≡)
        (ℰ-app-steps d p w₁ nothing ≤-refl (β-∀• wl) refl
          (λ {j} j≤n cb′ →
            ℰ-bind₂ d j p p w₁ {δ₁ = onlyI ow δt} {δ₂ = onlyI ow δs}
              (just (cast (con (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
              (conFrame (RF m₁ σt₁) s₁′ (substᵗ σs₁ B))
              (body (≤⇒≤′ j≤n))
              (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
                ℰᵍ-≡
                  (trans (conRen e₂ m₁ s₁ (onlyI ow δs) (onlyI ow δt) Ql A)
                    (⟨con⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                      (open-wk (δl δs) A)))
                  (conM-↑ e₂ (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁) s₁′ σs₁ Qr B)
                  (conIH (ConvI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) (sR e₂)
                    (PreM-↑ pm₁ e₂ (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁))
                    (ConM-↑ d (ρL e₂) (ρS e₂) m₁
                      (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁) (≤-trans k≤j j≤n)
                      (subst (λ c → ConM d m₁ c n (g + N)) (sym rc₁≡)
                        (ConM-only d wk↪ᵗ id↪ᵗ m
                          (sym (renRConv-id rc)) ≤-refl cb)))
                    ql qr q))))

  revV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
      (h : ConvI d N w m α δs δt σs σt)
      (s : Spot α) (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt B → n ≤ g + N
    → ∀ {Vl Vr} → Value Vl → Value Vr → allOnly d n p w δs Vl Vr
    → allOnly d n p w δt
        (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩)
        (revM (RF m σt) s′ (substᵗ σs B) Vr)
  revV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s s′ ps le {Vl} {Vr} vl vr
      r {w′} e {n′} le′ ow =
    proj₁ tr , ℰᵍ-map d n′ (onlyW w′ ow (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p w″)
      (ℰᵍ-≡ (cong _• (proj₁ eqs)) (proj₂ eqs)
        (Body.revBody (ConvI-↑ e h) (renₛ (ρL e) s)
          (RS-↑ (ρS e) (RF-↑ (ρL e) (ρS e) m σt) s′)
          (PreM-↑ ps e (RF-↑ (ρL e) (ρS e) m σt)) ow (proj₁ tr)
          (≤-trans (≤′⇒≤ le′) le)
          (renameᵗᵐ-preserves-Value (ρL e) vl)
          (renameᵗᵐ-preserves-Value (ρS e) vr)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p _
            (ℰᵍ-map d n′ (onlyW w′ ow (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p w″)
              (proj₂ tr)))))
    where
    tr = r e le′ ow
    eqs = revV≡ e m δs δt σs (RF m σt) (RF-↑ (ρL e) (ρS e) m σt) s s′
      Vl Vr (`∀ A) B

  conV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
      (h : ConvI d N w m α δs δt σs σt)
      (s : Spot α) (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt B → ConM d m (RF m σt) n (g + N)
    → ∀ {Wl Wr} → Value Wl → Value Wr → allOnly d n p w δt Wl Wr
    → allOnly d n p w δs
        (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩)
        (conM (RF m σt) s′ (substᵗ σs B) Wr)
  conV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s s′ ps cb {Wl} {Wr} wl wr
      r {w′} e {n′} le′ ow =
    proj₁ tr , ℰᵍ-map d n′ (onlyW w′ ow (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p w″)
      (ℰᵍ-≡ (cong _• (proj₁ eqs)) (proj₂ eqs)
        (Body.conBody (ConvI-↑ e h) (renₛ (ρL e) s)
          (RS-↑ (ρS e) (RF-↑ (ρL e) (ρS e) m σt) s′)
          (PreM-↑ ps e (RF-↑ (ρL e) (ρS e) m σt)) ow (proj₁ tr)
          (ConM-↑ d (ρL e) (ρS e) m (RF-↑ (ρL e) (ρS e) m σt)
            (≤′⇒≤ le′) cb)
          (renameᵗᵐ-preserves-Value (ρL e) wl)
          (renameᵗᵐ-preserves-Value (ρS e) wr)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p _
            (ℰᵍ-map d n′ (onlyW w′ ow (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p w″)
              (proj₂ tr)))))
    where
    tr = r e le′ ow
    eqs = conV≡ e m δs δt σs (RF m σt) (RF-↑ (ρL e) (ρS e) m σt) s s′
      Wl Wr (`∀ A) B

------------------------------------------------------------------------
-- `∀⊑★` (in the lemma at `★`): both instantiate, the right unconverted
------------------------------------------------------------------------

module DeadConv (d : Dir) (N : ℕ) {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    (p : dead Φ ⊢ A ⊑ ★)
    (revIH : ∀ {w X′} {m : CMode (dead Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) → ∀ {k} → k ≤ N
       → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
       → ℰ d k p w δt (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           Vr)
    (conIH : ∀ {w X′} {m : CMode (dead Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt} → ConvI d N w m α δs δt σs σt
       → (s : Spot α) → ∀ {k} → ConM d m nothing k N
       → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d k p w δt Wl Wr
       → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           Wr)
    where

  -- the clause's body at the new names np, in the clause's world
  module Body {w : World} {X} {m : CMode Φ X (ΔL w) (storeR w)}
      {α δs δt σs σt} (h : ConvI d N w m α δs δt σs σt) (s : Spot α)
      (np : NewPair w) (t : Tag (suc (ΔL w)) (ΔRᴺ np)) where

    private
      w₁ = pairW w np t
      m₁ = CMode-dead (CMode-↑ wk↪ᵗ wk↪ᵗ m)
      R = repM m (δl δt)
      h₁ = ConvI-deadW h np t

      s₁ : Spot (toRenameᵗ wk↪ᵗ α)
      s₁ = moveₛ (sym (toRename-wk-eq α)) (sucₛ s)

      R≡ : repM m₁ (δl (deadI np δt)) ≡ ⇑ᵗ R
      R≡ = trans (repM-dead (CMode-↑ wk↪ᵗ wk↪ᵗ m) (δl (δt ↑ᴾ np)) (＇ zero))
        (trans (repM-↑ wk↪ᵗ wk↪ᵗ m (δl δt)) (renameᵗ-wk-eq R))

    revBody : ∀ {n} → n ≤ N → ∀ {Vl Wr} → Value Vl
      → (∀ {k} → k ≤′ n → ℰ d k p w₁ (deadI np δs) (Vl •) (Wr •))
      → ℰ d n p w₁ (deadI np δt)
          ((Vl ⟨ rev s R (substᵗ (δl δs) (`∀ A)) ⟩) •) (Wr •)
    revBody {n} le {Vl} {Wr} vl body =
      ℰ-app-steps d p w₁ nothing ≤-refl (β-∀• vl) refl
        (λ {j} j≤n cb →
          ℰ-bind₂ d j p p w₁ {δ₁ = deadI np δs} {δ₂ = deadI np δt}
            (just (cast (rev (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
            nothing (body (≤⇒≤′ j≤n))
            (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
              ℰᵍ-≡
                (trans (revRen e₂ m₁ s₁ (deadI np δs) (deadI np δt) Ql A)
                  (⟨rev⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                    (open-wk (δl δs) A)))
                refl
                (revIH (ConvI-↑ e₂ h₁) (renₛ (ρL e₂) s₁)
                  (≤-trans k≤j (≤-trans j≤n le)) ql qr q)))

    conBody : ∀ {n} → ConM d m nothing n N → ∀ {Wl Wr} → Value Wl
      → (∀ {k} → k ≤′ n → ℰ d k p w₁ (deadI np δt) (Wl •) (Wr •))
      → ℰ d n p w₁ (deadI np δs)
          ((Wl ⟨ con s R (substᵗ (δl δs) (`∀ A)) ⟩) •) (Wr •)
    conBody {n} cb {Wl} {Wr} wl body =
      ℰ-app-steps d p w₁ nothing ≤-refl (β-∀• wl) refl
        (λ {j} j≤n cb′ →
          ℰ-bind₂ d j p p w₁ {δ₁ = deadI np δt} {δ₂ = deadI np δs}
            (just (cast (con (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
            nothing (body (≤⇒≤′ j≤n))
            (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
              ℰᵍ-≡
                (trans (conRen e₂ m₁ s₁ (deadI np δs) (deadI np δt) Ql A)
                  (⟨con⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                    (open-wk (δl δs) A)))
                refl
                (conIH (ConvI-↑ e₂ h₁) (renₛ (ρL e₂) s₁)
                  (ConM-↑ d (ρL e₂) (ρS e₂) m₁ refl (≤-trans k≤j j≤n)
                    (ConM-dead d wk↪ᵗ wk↪ᵗ m refl ≤-refl cb))
                  ql qr q)))

  revV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
      (h : ConvI d N w m α δs δt σs σt) (s : Spot α) → n ≤ N
    → ∀ {Vl Wr} → Value Vl → allDead d n p w δs Vl Wr
    → allDead d n p w δt
        (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩) Wr
  revV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s le {Vl} {Wr} vl r
      {w′} e {n′} le′ np =
    proj₁ tr , ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p w″)
      (ℰᵍ-≡ (cong _• (revRen e m s δs δt (renameᵗᵐ (ρL e) Vl) (`∀ A)))
        refl
        (Body.revBody (ConvI-↑ e h) (renₛ (ρL e) s) np (proj₁ tr)
          (≤-trans (≤′⇒≤ le′) le)
          (renameᵗᵐ-preserves-Value (ρL e) vl)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p _
            (ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p w″)
              (proj₂ tr)))))
    where
    tr = r e le′ np

  conV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt}
      (h : ConvI d N w m α δs δt σs σt) (s : Spot α)
    → ConM d m nothing n N
    → ∀ {Wl Wr} → Value Wl → allDead d n p w δt Wl Wr
    → allDead d n p w δs
        (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩) Wr
  conV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s cb {Wl} {Wr} wl r
      {w′} e {n′} le′ np =
    proj₁ tr , ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p w″)
      (ℰᵍ-≡ (cong _• (conRen e m s δs δt (renameᵗᵐ (ρL e) Wl) (`∀ A)))
        refl
        (Body.conBody (ConvI-↑ e h) (renₛ (ρL e) s) np (proj₁ tr)
          (ConM-↑ d (ρL e) (ρS e) m refl (≤′⇒≤ le′) cb)
          (renameᵗᵐ-preserves-Value (ρL e) wl)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p _
            (ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p w″)
              (proj₂ tr)))))
    where
    tr = r e le′ np
