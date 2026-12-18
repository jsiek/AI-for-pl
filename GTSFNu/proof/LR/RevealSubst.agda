module proof.LR.RevealSubst where

-- File Charter:
--   * The reveal with a substitution target (notes/step2-design.md,
--     F1 and Local choices): values related at p with X's leaf an entry
--     sealed by α (and β on the right) become, after the reveal of α
--     (and of β), related at `substᵖ S p` under δ₂, where S substitutes
--     for X the derivation that X's entry holds of its contents.  The
--     conceal is the converse.  The type application's reveal is meant
--     as the instance at `singleˢ q` (or `singleOˢ q`) under X's new
--     names; the hypotheses for that instance are built in
--     `proof.LR.TyAppReveal`.
--   * It is `proof.LR.ConvLemma` with the target changed: the
--     hypotheses (`RevI`) keep the conversion lemma's type-level
--     interpretation δt (its leaves are not read), whose types are the
--     target's substituted types (`sl≡`, `sr≡`); every other variable's
--     entry is the target's relation at its substitute (`oPair`,
--     `oOnly`), and X's entry holds of sealed values whose contents the
--     target relates at X's substitute (`SealS`).
--   * The hypotheses hold at every stage, so the lemma has no stage
--     bound, and a body into `★` in `≻` (the guarded clause) is read at
--     its own stage, where `Gᵇ` is `𝒱` (`Gᵇ⇔𝒱`).
--   * The cases mirror ConvLemma's: variables, functions (`FunS`), the
--     three `∀` clauses (`PairS`, `OnlyS`, `DeadS`); the main lemma
--     (`revS`, `conS`) and the lemma at `★`, where the right is not
--     converted (`revS★`, `conS★`), by induction on the derivation.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _<_; s≤s; z≤n;
  _≤′_; ≤′-refl)
open import Data.Nat.Properties using (n≤1+n; ≤-refl; ≤⇒≤′; ≤′⇒≤; ≤-trans)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂; map₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; toRenameᵗ-∘;
  subst-∈ᵗ)
open import proof.TypeInTermSubst using (renameᵗ-id; toRename-id-eq;
  toRename-wk-eq; renameᵗ-wk-eq)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import Coercion
open import CastTerms using (Term; Value; _⟨_⟩; _·_; renameᵗᵐ; _•)
import CastTerms as CT
open import Reduction using (_—→_; β-id; seal-unseal; β-⇒; β-∀•)
open import proof.LR.Frame using (cast; app₂)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst hiding (ρl; ρr)
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone
open import proof.LR.Expression
open import proof.LR.SubstLemma using (_⇔_; iff; to; from; ⇔-trans; ⇔-id;
  substᵗ-∘; •ˢ-shift; 𝒱-XY; 𝒱-X★; 𝒱≻★-G; 𝒱-ren; 𝒱-substR; RenI-wkPair;
  RenI-wkOnly; RenI-wkDead; ℰᵍ-map⁺; injOf-subst)
open import proof.LR.ConvSyntax
open import proof.LR.ConvBase
open import proof.LR.ConvLemma
open import proof.LR.PrecisionUnique using (↔-unique)

private
  variable
    Δ Δ′ Δ₂ Δ₂′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

module _ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} (S : PSub Φ Ψ)
    {X : TyVar Δ} where

  -- X's rows when only the left converts, at X's substitute r
  LRows : Dir → (w : World) → TyVar (ΔL w)
    → (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w))
    → Interp Δ₂ Δ₂′ (ΔL w) (ΔR w) → ∀ {C C′} → Ψ ⊢ C ⊑ C′ → Set
  LRows d w α δs δt δ₂ r =
    (∀ {w′} (e : w′ ⊒ w) {k} → 0 < k → ∀ {Vl Vr}
       → entry d k w′ (leaf (δs ↑ᴵ e) X) Vl Vr
       → sealedL (toRenameᵗ (ρL e) α) (δl (δt ↑ᴵ e) X)
           (𝒱 d (onlyStage d k) r w′ (δ₂ ↑ᴵ e)) Vl Vr)
    × (∀ {w′} (e : w′ ⊒ w) {k} (s : Spot (toRenameᵗ (ρL e) α))
       → ∀ {Wl Vr} → 𝒱 d k r w′ (δ₂ ↑ᴵ e) Wl Vr
       → entry d k w′ (leaf (δs ↑ᴵ e) X)
           (Wl ⟨ sealᶜ s (δl (δt ↑ᴵ e) X) ⟩) Vr)

  -- X's entries, in every future: the source entry (δs) holds of sealed
  -- values whose contents the target relates at X's substitute
  SealS : Dir → (w : World) → CMode Φ X (ΔL w) (storeR w)
    → TyVar (ΔL w) → (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w))
    → Δ′ ⇒ˢ storeR w → Interp Δ₂ Δ₂′ (ΔL w) (ΔR w) → Set
  SealS d w (m-pair {Y = Y} x α′) α δs δt σt δ₂ =
    (∀ {w′} (e : w′ ⊒ w) {k} → 0 < k → ∀ {Vl Vr}
       → entry d k w′ (leaf (δs ↑ᴵ e) X) Vl Vr
       → sealedL (toRenameᵗ (ρL e) α) (δl (δt ↑ᴵ e) X)
           (sealedR (toRenameᵗ (ρS e) α′) ((σt ↑ˢ e) Y)
             (𝒱 d (pred k) (σ↔ S x) w′ (δ₂ ↑ᴵ e))) Vl Vr)
    × (∀ {w′} (e : w′ ⊒ w) {k}
       → (s : Spot (toRenameᵗ (ρL e) α)) (s′ : Spot (toRenameᵗ (ρS e) α′))
       → ∀ {Wl Wr} → 𝒱 d k (σ↔ S x) w′ (δ₂ ↑ᴵ e) Wl Wr
       → entry d k w′ (leaf (δs ↑ᴵ e) X)
           (Wl ⟨ sealᶜ s (δl (δt ↑ᴵ e) X) ⟩)
           (Wr ⟨ sealᶜ s′ ((σt ↑ˢ e) Y) ⟩))
  SealS d w m-left α δs δt σt δ₂ =
    (∀ (o : Φ ∋ X only) → LRows d w α δs δt δ₂ (σo S o))
    × (∀ {Y} (x : Φ ∋ X ↔ Y) → LRows d w α δs δt δ₂ (σ↔ S x))
  SealS d w (m-dead x) α δs δt σt δ₂ = ⊤
  SealS d w (m-none R rc) α δs δt σt δ₂ = ⊤

  -- δt: the conversion lemma's type-level target, the substituted types
  record RevI (d : Dir) (w : World)
      (m : CMode Φ X (ΔL w) (storeR w)) (α : TyVar (ΔL w))
      (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)) (σs σt : Δ′ ⇒ˢ storeR w)
      (δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)) : Set where
    field
      selfI : SelfI m α (δl δs) σs
      tyL : ∀ Z → replaceTy α (repM m (δl δt)) (δl δs Z) ≡ δl δt Z
      tyR : ∀ Y′ → replaceRC (rconv m σt) (σs Y′) ≡ σt Y′
      rcΣ : RCΣ w (rconv m σt)
      varL : ∀ Z → Other m Z → RId (just (α , repM m (δl δt))) (δl δs Z)
      varR : ∀ {Z Y′} → Φ ∋ Z ↔ Y′ → Other m Z
        → RId (rconv m σt) (σs Y′)
      sl≡ : ∀ Z → δl δt Z ≡ substᵗ (δl δ₂) (σl S Z)
      sr≡ : ∀ Y′ → δr δt Y′ ≡ substᵗ (δr δ₂) (σr S Y′)
      oPair : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → Other m Z
        → ∀ {w′} (e : w′ ⊒ w) k {Vl Vr}
        → entry d k w′ (leaf (δs ↑ᴵ e) Z) Vl Vr
          ⇔ 𝒱 d k (σ↔ S z) w′ (δ₂ ↑ᴵ e) Vl Vr
      oOnly : ∀ {Z} (z : Φ ∋ Z only) → Other m Z
        → ∀ {w′} (e : w′ ⊒ w) k {Vl Vr}
        → entry d k w′ (leaf (δs ↑ᴵ e) Z) Vl Vr
          ⇔ 𝒱 d k (σo S z) w′ (δ₂ ↑ᴵ e) Vl Vr
      sealS : SealS d w m α δs δt σt δ₂

  open RevI public

------------------------------------------------------------------------
-- The target's types
------------------------------------------------------------------------

module _ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ}
    {X : TyVar Δ} {d w m α δs δt σs σt}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    (h : RevI S {X = X} d w m α δs δt σs σt δ₂) where

  tyTR : ∀ A′ → substᵗ (δr δt) A′ ≡ substᵗ (δr δ₂) (substᵗ (σr S) A′)
  tyTR A′ =
    trans (substᵗ-cong A′ (sr≡ h)) (sym (substᵗ-∘ (δr δ₂) (σr S) A′))

------------------------------------------------------------------------
-- The hypotheses move to future worlds
------------------------------------------------------------------------

module _ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ}
    {X : TyVar Δ} {d : Dir} {w w′ : World}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt : Δ′ ⇒ˢ storeR w}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} (e : w′ ⊒ w) where

  private
    ρl = toRenameᵗ (ρL e)
    ρs = toRenameᵗ (ρS e)

    -- the target in a future of a future
    tgt : ∀ {w″} (e′ : w″ ⊒ w′) {C C′} (r : Ψ ⊢ C ⊑ C′) j {V V′}
      → 𝒱 d j r w″ (δ₂ ↑ᴵ ⊒-trans e′ e) V V′
      → 𝒱 d j r w″ ((δ₂ ↑ᴵ e) ↑ᴵ e′) V V′
    tgt e′ r j = 𝒱-resp d j r _ (≈ᴵ-sym (↑ᴵ-trans δ₂ e′ e))

    tgt⁻ : ∀ {w″} (e′ : w″ ⊒ w′) {C C′} (r : Ψ ⊢ C ⊑ C′) j {V V′}
      → 𝒱 d j r w″ ((δ₂ ↑ᴵ e) ↑ᴵ e′) V V′
      → 𝒱 d j r w″ (δ₂ ↑ᴵ ⊒-trans e′ e) V V′
    tgt⁻ e′ r j = 𝒱-resp d j r _ (↑ᴵ-trans δ₂ e′ e)

  LRows-↑ : ∀ α {C C′} (r : Ψ ⊢ C ⊑ C′)
    → LRows S {X = X} d w α δs δt δ₂ r
    → LRows S {X = X} d w′ (ρl α) (δs ↑ᴵ e) (δt ↑ᴵ e) (δ₂ ↑ᴵ e) r
  LRows-↑ α r (hrev , hcon) = rev′ , con′
    where
    rev′ : ∀ {w″} (e′ : w″ ⊒ w′) {k} → 0 < k → ∀ {Vl Vr}
      → entry d k w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X) Vl Vr
      → sealedL (toRenameᵗ (ρL e′) (ρl α)) (δl ((δt ↑ᴵ e) ↑ᴵ e′) X)
          (𝒱 d (onlyStage d k) r w″ ((δ₂ ↑ᴵ e) ↑ᴵ e′)) Vl Vr
    rev′ {w″} e′ {k} pos r′ =
      sealedL-map (toRenameᵗ-∘ (ρL e′) (ρL e) α)
        (sym (δl≡ (↑ᴵ-trans δt e′ e) X)) (tgt e′ r (onlyStage d k))
        (hrev (⊒-trans e′ e) pos
          (entry-≡ d k w″ (leaf≡ (↑ᴵ-trans δs e′ e) X) r′))
    con′ : ∀ {w″} (e′ : w″ ⊒ w′) {k}
      → (s : Spot (toRenameᵗ (ρL e′) (ρl α)))
      → ∀ {Wl Vr} → 𝒱 d k r w″ ((δ₂ ↑ᴵ e) ↑ᴵ e′) Wl Vr
      → entry d k w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X)
          (Wl ⟨ sealᶜ s (δl ((δt ↑ᴵ e) ↑ᴵ e′) X) ⟩) Vr
    con′ {w″} e′ {k} s {Wl} {Vr} r′ =
      entry-≡ d k w″ (sym (leaf≡ (↑ᴵ-trans δs e′ e) X))
        (subst (λ V → entry d k w″ (leaf (δs ↑ᴵ ⊒-trans e′ e) X) V Vr)
          (⟨seal⟩-≡ (toRenameᵗ-∘ (ρL e′) (ρL e) α) s
            (sym (δl≡ (↑ᴵ-trans δt e′ e) X)))
          (hcon (⊒-trans e′ e)
            (moveₛ (sym (toRenameᵗ-∘ (ρL e′) (ρL e) α)) s)
            (tgt⁻ e′ r k r′)))

  SealS-↑ : ∀ (m : CMode Φ X (ΔL w) (storeR w)) α
    → SealS S d w m α δs δt σt δ₂
    → SealS S d w′ (CMode-↑ (ρL e) (ρS e) m) (ρl α) (δs ↑ᴵ e) (δt ↑ᴵ e)
        (σt ↑ˢ e) (δ₂ ↑ᴵ e)
  SealS-↑ (m-pair {Y = Y} x α′) α (hrev , hcon) = rev′ , con′
    where
    rev′ : ∀ {w″} (e′ : w″ ⊒ w′) {k} → 0 < k → ∀ {Vl Vr}
      → entry d k w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X) Vl Vr
      → sealedL (toRenameᵗ (ρL e′) (ρl α)) (δl ((δt ↑ᴵ e) ↑ᴵ e′) X)
          (sealedR (toRenameᵗ (ρS e′) (ρs α′)) (((σt ↑ˢ e) ↑ˢ e′) Y)
            (𝒱 d (pred k) (σ↔ S x) w″ ((δ₂ ↑ᴵ e) ↑ᴵ e′))) Vl Vr
    rev′ {w″} e′ {k} pos r =
      sealedL-map (toRenameᵗ-∘ (ρL e′) (ρL e) α)
        (sym (δl≡ (↑ᴵ-trans δt e′ e) X))
        (sealedR-map (toRenameᵗ-∘ (ρS e′) (ρS e) α′)
          (sym (↑ˢ-trans σt e′ e Y)) (tgt e′ (σ↔ S x) (pred k)))
        (hrev (⊒-trans e′ e) pos
          (entry-≡ d k w″ (leaf≡ (↑ᴵ-trans δs e′ e) X) r))
    con′ : ∀ {w″} (e′ : w″ ⊒ w′) {k}
      → (s : Spot (toRenameᵗ (ρL e′) (ρl α)))
        (s′ : Spot (toRenameᵗ (ρS e′) (ρs α′)))
      → ∀ {Wl Wr} → 𝒱 d k (σ↔ S x) w″ ((δ₂ ↑ᴵ e) ↑ᴵ e′) Wl Wr
      → entry d k w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X)
          (Wl ⟨ sealᶜ s (δl ((δt ↑ᴵ e) ↑ᴵ e′) X) ⟩)
          (Wr ⟨ sealᶜ s′ (((σt ↑ˢ e) ↑ˢ e′) Y) ⟩)
    con′ {w″} e′ {k} s s′ {Wl} {Wr} r =
      entry-≡ d k w″ (sym (leaf≡ (↑ᴵ-trans δs e′ e) X))
        (subst₂ (entry d k w″ (leaf (δs ↑ᴵ ⊒-trans e′ e) X))
          (⟨seal⟩-≡ (toRenameᵗ-∘ (ρL e′) (ρL e) α) s
            (sym (δl≡ (↑ᴵ-trans δt e′ e) X)))
          (⟨seal⟩-≡ (toRenameᵗ-∘ (ρS e′) (ρS e) α′) s′
            (sym (↑ˢ-trans σt e′ e Y)))
          (hcon (⊒-trans e′ e)
            (moveₛ (sym (toRenameᵗ-∘ (ρL e′) (ρL e) α)) s)
            (moveₛ (sym (toRenameᵗ-∘ (ρS e′) (ρS e) α′)) s′)
            (tgt⁻ e′ (σ↔ S x) k r)))
  SealS-↑ m-left α (ho , hp) =
    (λ o → LRows-↑ α (σo S o) (ho o)) ,
    (λ x → LRows-↑ α (σ↔ S x) (hp x))
  SealS-↑ (m-dead x) α h = tt
  SealS-↑ (m-none R rc) α h = tt

  RevI-↑ : ∀ {m : CMode Φ X (ΔL w) (storeR w)} {α}
    → RevI S d w m α δs δt σs σt δ₂
    → RevI S d w′ (CMode-↑ (ρL e) (ρS e) m) (ρl α) (δs ↑ᴵ e) (δt ↑ᴵ e)
        (σs ↑ˢ e) (σt ↑ˢ e) (δ₂ ↑ᴵ e)
  selfI (RevI-↑ {m = m} {α} h) =
    SelfI-↑ {d = d} {N = zero} {δs = δs} {δt = δt} {σs = σs} {σt = σt} e m α
      (selfI h)
  tyL (RevI-↑ {m = m} {α} h) Z =
    trans (cong (λ R → replaceTy (ρl α) R (renameᵗ ρl (δl δs Z)))
            (repM-↑ (ρL e) (ρS e) m (δl δt)))
      (trans (sym (replaceTy-rename ρl (toRenameᵗ-injective (ρL e)) α
               (repM m (δl δt)) (δl δs Z)))
        (cong (renameᵗ ρl) (tyL h Z)))
  tyR (RevI-↑ {m = m} h) Y′ =
    trans (cong (λ c → replaceRC c (renameᵗ ρs (σs Y′)))
            (rconv-↑ (ρL e) (ρS e) m σt))
      (trans (replaceRC-ren (ρS e) (rconv m σt) (σs Y′))
        (cong (renameᵗ ρs) (tyR h Y′)))
  rcΣ (RevI-↑ {m = m} h) =
    subst (RCΣ w′) (sym (rconv-↑ (ρL e) (ρS e) m σt))
      (RCΣ-ren e (rconv m σt) (rcΣ h))
  varL (RevI-↑ {m = m} {α} h) Z o =
    RId-ren (ρL e) (just (α , repM m (δl δt)))
      (varL h Z (Other-↑ (ρL e) (ρS e) m Z o))
  varR (RevI-↑ {m = m} h) {Z} {Y′} z o =
    subst (λ rc → RId rc ((σs ↑ˢ e) Y′))
      (sym (rconv-↑ (ρL e) (ρS e) m σt))
      (RId-ren (ρS e) (rconv m σt)
        (varR h z (Other-↑ (ρL e) (ρS e) m Z o)))
  sl≡ (RevI-↑ h) Z =
    trans (cong (renameᵗ ρl) (sl≡ h Z))
      (renameᵗ-subst ρl (δl δ₂) (σl S Z))
  sr≡ (RevI-↑ h) Y′ =
    trans (cong (renameᵗ (toRenameᵗ (ρR e))) (sr≡ h Y′))
      (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ₂) (σr S Y′))
  oPair (RevI-↑ {m = m} h) {Z} z o e′ k =
    iff (λ r → tgt e′ (σ↔ S z) k
           (to (oPair h z o′ (⊒-trans e′ e) k)
             (entry-≡ d k _ (leaf≡ (↑ᴵ-trans δs e′ e) Z) r)))
        (λ r → entry-≡ d k _ (sym (leaf≡ (↑ᴵ-trans δs e′ e) Z))
           (from (oPair h z o′ (⊒-trans e′ e) k) (tgt⁻ e′ (σ↔ S z) k r)))
    where o′ = Other-↑ (ρL e) (ρS e) m Z o
  oOnly (RevI-↑ {m = m} h) {Z} z o e′ k =
    iff (λ r → tgt e′ (σo S z) k
           (to (oOnly h z o′ (⊒-trans e′ e) k)
             (entry-≡ d k _ (leaf≡ (↑ᴵ-trans δs e′ e) Z) r)))
        (λ r → entry-≡ d k _ (sym (leaf≡ (↑ᴵ-trans δs e′ e) Z))
           (from (oOnly h z o′ (⊒-trans e′ e) k) (tgt⁻ e′ (σo S z) k r)))
    where o′ = Other-↑ (ρL e) (ρS e) m Z o
  sealS (RevI-↑ {m = m} {α} h) = SealS-↑ m α (sealS h)

------------------------------------------------------------------------
-- The hypotheses under binders
------------------------------------------------------------------------

module _ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ}
    {X : TyVar Δ} {d : Dir} {w : World}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σt : Δ′ ⇒ˢ storeR w}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {α : TyVar (ΔL w)}
    {T : Ty (ΔL w)} {l : Entry (ΔL w) (ΔR w)} where

  private
    renP : ∀ {T′ : Ty (ΔR w)} {C C′} (r : Ψ ⊢ C ⊑ C′) {w′} (e : w′ ⊒ w) j
      → ∀ {V V′} → 𝒱 d j r w′ (δ₂ ↑ᴵ e) V V′
        ⇔ 𝒱 d j (renᵖ wk-pairᴿ r) w′ (extPairI T T′ l δ₂ ↑ᴵ e) V V′
    renP r e j = 𝒱-ren d j wk-pairᴿ r _ (RenI-wkPair (ρL e) (ρR e))

    renO : ∀ {C C′} (r : Ψ ⊢ C ⊑ C′) {w′} (e : w′ ⊒ w) j
      → ∀ {V V′} → 𝒱 d j r w′ (δ₂ ↑ᴵ e) V V′
        ⇔ 𝒱 d j (wk-onlyᵖ r) w′ (extOnlyI T l δ₂ ↑ᴵ e) V V′
    renO r e j =
      ⇔-trans (𝒱-ren d j wk-onlyᴿ r _ (RenI-wkOnly (ρL e) (ρR e)))
        (𝒱-substR d j (renameᵗ-id _) (renᵖ wk-onlyᴿ r) _)

    renD : ∀ {C C′} (r : Ψ ⊢ C ⊑ C′) {w′} (e : w′ ⊒ w) j
      → ∀ {V V′} → 𝒱 d j r w′ (δ₂ ↑ᴵ e) V V′
        ⇔ 𝒱 d j (wk-deadᵖ r) w′ (extOnlyI T l δ₂ ↑ᴵ e) V V′
    renD r e j =
      ⇔-trans (𝒱-ren d j wk-deadᴿ r _ (RenI-wkDead (ρL e) (ρR e)))
        (𝒱-substR d j (renameᵗ-id _) (renᵖ wk-deadᴿ r) _)

  SealS-pair : ∀ (m : CMode Φ X (ΔL w) (storeR w)) {T′ T₀}
    → SealS S d w m α δs δt σt δ₂
    → SealS (exts-pairˢ S) d w (CMode-pair m) α (extPairI T T′ l δs)
        (extPairI T T′ l δt) (T₀ •ˢ σt) (extPairI T T′ l δ₂)
  SealS-pair (m-pair x α′) (hrev , hcon) =
    (λ e pos r → sealedL-map refl refl
       (sealedR-map refl refl (to (renP (σ↔ S x) e _))) (hrev e pos r)) ,
    (λ e s s′ r → hcon e s s′ (from (renP (σ↔ S x) e _) r))
  SealS-pair m-left {T′} (ho , hp) =
    (λ { (only-pair o) → lrows (σo S o) (ho o) }) ,
    (λ { (↔-pair x) → lrows (σ↔ S x) (hp x) })
    where
    lrows : ∀ {C C′} (r : Ψ ⊢ C ⊑ C′) → LRows S d w α δs δt δ₂ r
      → LRows (exts-pairˢ S) d w α (extPairI T T′ l δs) (extPairI T T′ l δt)
          (extPairI T T′ l δ₂) (renᵖ wk-pairᴿ r)
    lrows r (hr , hc) =
      (λ e pos v → sealedL-map refl refl (to (renP r e _)) (hr e pos v)) ,
      (λ e s v → hc e s (from (renP r e _) v))
  SealS-pair (m-dead x) h = tt
  SealS-pair (m-none R rc) h = tt

  SealS-only : ∀ (m : CMode Φ X (ΔL w) (storeR w))
    → SealS S d w m α δs δt σt δ₂
    → SealS (exts-onlyˢ S) d w (CMode-only m) α (extOnlyI T l δs)
        (extOnlyI T l δt) σt (extOnlyI T l δ₂)
  SealS-only (m-pair x α′) (hrev , hcon) =
    (λ e pos r → sealedL-map refl refl
       (sealedR-map refl refl (to (renO (σ↔ S x) e _))) (hrev e pos r)) ,
    (λ e s s′ r → hcon e s s′ (from (renO (σ↔ S x) e _) r))
  SealS-only m-left (ho , hp) =
    (λ { (only-only o) → lrows (σo S o) (ho o) }) ,
    (λ { (↔-only x) → lrows (σ↔ S x) (hp x) })
    where
    lrows : ∀ {C C′} (r : Ψ ⊢ C ⊑ C′) → LRows S d w α δs δt δ₂ r
      → LRows (exts-onlyˢ S) d w α (extOnlyI T l δs) (extOnlyI T l δt)
          (extOnlyI T l δ₂) (wk-onlyᵖ r)
    lrows r (hr , hc) =
      (λ e pos v → sealedL-map refl refl (to (renO r e _)) (hr e pos v)) ,
      (λ e s v → hc e s (from (renO r e _) v))
  SealS-only (m-dead x) h = tt
  SealS-only (m-none R rc) h = tt

  SealS-dead : ∀ (m : CMode Φ X (ΔL w) (storeR w))
    → SealS S d w m α δs δt σt δ₂
    → SealS (exts-deadˢ S) d w (CMode-dead m) α (extOnlyI T l δs)
        (extOnlyI T l δt) σt (extOnlyI T l δ₂)
  SealS-dead (m-pair x α′) (hrev , hcon) =
    (λ e pos r → sealedL-map refl refl
       (sealedR-map refl refl (to (renD (σ↔ S x) e _))) (hrev e pos r)) ,
    (λ e s s′ r → hcon e s s′ (from (renD (σ↔ S x) e _) r))
  SealS-dead m-left (ho , hp) =
    (λ { (only-dead o) → lrows (σo S o) (ho o) }) ,
    (λ { (↔-dead x) → lrows (σ↔ S x) (hp x) })
    where
    lrows : ∀ {C C′} (r : Ψ ⊢ C ⊑ C′) → LRows S d w α δs δt δ₂ r
      → LRows (exts-deadˢ S) d w α (extOnlyI T l δs) (extOnlyI T l δt)
          (extOnlyI T l δ₂) (wk-deadᵖ r)
    lrows r (hr , hc) =
      (λ e pos v → sealedL-map refl refl (to (renD r e _)) (hr e pos v)) ,
      (λ e s v → hc e s (from (renD r e _) v))
  SealS-dead (m-dead x) h = tt
  SealS-dead (m-none R rc) h = tt

  -- the other variables' rows under a binder
  oPair-pair : ∀ {T′} {Z Y′} (z : Φ ∋ Z ↔ Y′) {w′} (e : w′ ⊒ w) k
    → (∀ {Vl Vr} → entry d k w′ (leaf (δs ↑ᴵ e) Z) Vl Vr
         ⇔ 𝒱 d k (σ↔ S z) w′ (δ₂ ↑ᴵ e) Vl Vr)
    → ∀ {Vl Vr} → entry d k w′ (leaf (extPairI T T′ l δs ↑ᴵ e) (suc Z)) Vl Vr
      ⇔ 𝒱 d k (renᵖ wk-pairᴿ (σ↔ S z)) w′ (extPairI T T′ l δ₂ ↑ᴵ e) Vl Vr
  oPair-pair z e k f = ⇔-trans f (renP (σ↔ S z) e k)

  oOnly-pair : ∀ {T′} {Z} (z : Φ ∋ Z only) {w′} (e : w′ ⊒ w) k
    → (∀ {Vl Vr} → entry d k w′ (leaf (δs ↑ᴵ e) Z) Vl Vr
         ⇔ 𝒱 d k (σo S z) w′ (δ₂ ↑ᴵ e) Vl Vr)
    → ∀ {Vl Vr} → entry d k w′ (leaf (extPairI T T′ l δs ↑ᴵ e) (suc Z)) Vl Vr
      ⇔ 𝒱 d k (renᵖ wk-pairᴿ (σo S z)) w′ (extPairI T T′ l δ₂ ↑ᴵ e) Vl Vr
  oOnly-pair z e k f = ⇔-trans f (renP (σo S z) e k)

  oPair-only : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) {w′} (e : w′ ⊒ w) k
    → (∀ {Vl Vr} → entry d k w′ (leaf (δs ↑ᴵ e) Z) Vl Vr
         ⇔ 𝒱 d k (σ↔ S z) w′ (δ₂ ↑ᴵ e) Vl Vr)
    → ∀ {Vl Vr} → entry d k w′ (leaf (extOnlyI T l δs ↑ᴵ e) (suc Z)) Vl Vr
      ⇔ 𝒱 d k (wk-onlyᵖ (σ↔ S z)) w′ (extOnlyI T l δ₂ ↑ᴵ e) Vl Vr
  oPair-only z e k f = ⇔-trans f (renO (σ↔ S z) e k)

  oOnly-only : ∀ {Z} (z : Φ ∋ Z only) {w′} (e : w′ ⊒ w) k
    → (∀ {Vl Vr} → entry d k w′ (leaf (δs ↑ᴵ e) Z) Vl Vr
         ⇔ 𝒱 d k (σo S z) w′ (δ₂ ↑ᴵ e) Vl Vr)
    → ∀ {Vl Vr} → entry d k w′ (leaf (extOnlyI T l δs ↑ᴵ e) (suc Z)) Vl Vr
      ⇔ 𝒱 d k (wk-onlyᵖ (σo S z)) w′ (extOnlyI T l δ₂ ↑ᴵ e) Vl Vr
  oOnly-only z e k f = ⇔-trans f (renO (σo S z) e k)

  oPair-dead : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) {w′} (e : w′ ⊒ w) k
    → (∀ {Vl Vr} → entry d k w′ (leaf (δs ↑ᴵ e) Z) Vl Vr
         ⇔ 𝒱 d k (σ↔ S z) w′ (δ₂ ↑ᴵ e) Vl Vr)
    → ∀ {Vl Vr} → entry d k w′ (leaf (extOnlyI T l δs ↑ᴵ e) (suc Z)) Vl Vr
      ⇔ 𝒱 d k (wk-deadᵖ (σ↔ S z)) w′ (extOnlyI T l δ₂ ↑ᴵ e) Vl Vr
  oPair-dead z e k f = ⇔-trans f (renD (σ↔ S z) e k)

  oOnly-dead : ∀ {Z} (z : Φ ∋ Z only) {w′} (e : w′ ⊒ w) k
    → (∀ {Vl Vr} → entry d k w′ (leaf (δs ↑ᴵ e) Z) Vl Vr
         ⇔ 𝒱 d k (σo S z) w′ (δ₂ ↑ᴵ e) Vl Vr)
    → ∀ {Vl Vr} → entry d k w′ (leaf (extOnlyI T l δs ↑ᴵ e) (suc Z)) Vl Vr
      ⇔ 𝒱 d k (wk-deadᵖ (σo S z)) w′ (extOnlyI T l δ₂ ↑ᴵ e) Vl Vr
  oOnly-dead z e k f = ⇔-trans f (renD (σo S z) e k)

module _ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ}
    {X : TyVar Δ} {d : Dir} {w : World}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt : Δ′ ⇒ˢ storeR w}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {β : TyVar (ΔL w)}
    {l : Entry (ΔL w) (ΔR w)} where

  -- a paired binder: the new variable is the store variable β on the
  -- left, of store type T′ on the right, with the entry l everywhere
  RevI-extPair : ∀ {m : CMode Φ X (ΔL w) (storeR w)} {α}
      {T′ : Ty (storeR w)}
    → β ≢ α → replaceRC (rconv m σt) T′ ≡ T′ → RId (rconv m σt) T′
    → RevI S d w m α δs δt σs σt δ₂
    → RevI (exts-pairˢ S) d w (CMode-pair m) α
        (extPairI (＇ β) (ιT w T′) l δs) (extPairI (＇ β) (ιT w T′) l δt)
        (T′ •ˢ σs) (T′ •ˢ σt) (extPairI (＇ β) (ιT w T′) l δ₂)
  selfI (RevI-extPair {m = m} {T′ = T′} ne tr ri h) =
    SelfI-pair m {T = ＇ β} {T′ = T′} (selfI h)
  tyL (RevI-extPair {m = m} {α} ne tr ri h) zero =
    subst (λ R → replaceTy α R (＇ β) ≡ ＇ β)
      (sym (repM-pair m (δl δt) (＇ β))) (replaceTy-other _ ne)
  tyL (RevI-extPair {m = m} {α} ne tr ri h) (suc Z) =
    subst (λ R → replaceTy α R (δl δs Z) ≡ δl δt Z)
      (sym (repM-pair m (δl δt) (＇ β))) (tyL h Z)
  tyR (RevI-extPair {m = m} {T′ = T′} ne tr ri h) zero =
    subst (λ c → replaceRC c T′ ≡ T′) (sym (rconv-pair m σt T′)) tr
  tyR (RevI-extPair {m = m} {T′ = T′} ne tr ri h) (suc Y′) =
    subst (λ c → replaceRC c (σs Y′) ≡ σt Y′)
      (sym (rconv-pair m σt T′)) (tyR h Y′)
  rcΣ (RevI-extPair {m = m} {T′ = T′} ne tr ri h) =
    subst (RCΣ w) (sym (rconv-pair m σt T′)) (rcΣ h)
  varL (RevI-extPair ne tr ri h) zero o = inj₂ (β , refl , ne)
  varL (RevI-extPair {m = m} ne tr ri h) (suc Z) o =
    varL h Z (Other-pair m Z o)
  varR (RevI-extPair {m = m} {T′ = T′} ne tr ri h) ↔-here o =
    subst (λ c → RId c T′) (sym (rconv-pair m σt T′)) ri
  varR (RevI-extPair {m = m} {T′ = T′} ne tr ri h) {suc Z} {suc Y′}
      (↔-pair z) o =
    subst (λ c → RId c (σs Y′)) (sym (rconv-pair m σt T′))
      (varR h z (Other-pair m Z o))
  sl≡ (RevI-extPair ne tr ri h) zero = refl
  sl≡ (RevI-extPair ne tr ri h) (suc Z) =
    trans (sl≡ h Z) (sym (•ˢ-shift (＇ β) (δl δ₂) (σl S Z)))
  sr≡ (RevI-extPair ne tr ri h) zero = refl
  sr≡ (RevI-extPair {T′ = T′} ne tr ri h) (suc Y′) =
    trans (sr≡ h Y′) (sym (•ˢ-shift (ιT w T′) (δr δ₂) (σr S Y′)))
  oPair (RevI-extPair ne tr ri h) ↔-here o e k = 𝒱-XY d k ↔-here _
  oPair (RevI-extPair {m = m} {α} ne tr ri h) {suc Z} (↔-pair z) o e k =
    oPair-pair {S = S} {X = X} {d = d} {w = w} {δs = δs}
      {δt = δt}
      {σt = σt} {δ₂ = δ₂} {α = α} {T = ＇ β} {l = l} z e k
      (oPair h z (Other-pair m Z o) e k)
  oOnly (RevI-extPair {m = m} {α} ne tr ri h) {suc Z} (only-pair z) o e k =
    oOnly-pair {S = S} {X = X} {d = d} {w = w} {δs = δs}
      {δt = δt}
      {σt = σt} {δ₂ = δ₂} {α = α} {T = ＇ β} {l = l} z e k
      (oOnly h z (Other-pair m Z o) e k)
  sealS (RevI-extPair {m = m} ne tr ri h) = SealS-pair m (sealS h)

  -- a left-only binder: the new variable is the store variable β
  RevI-extOnly : ∀ {m : CMode Φ X (ΔL w) (storeR w)} {α}
    → β ≢ α → RevI S d w m α δs δt σs σt δ₂
    → RevI (exts-onlyˢ S) d w (CMode-only m) α
        (extOnlyI (＇ β) l δs) (extOnlyI (＇ β) l δt) σs σt
        (extOnlyI (＇ β) l δ₂)
  selfI (RevI-extOnly {m = m} ne h) = SelfI-only m {T = ＇ β} (selfI h)
  tyL (RevI-extOnly {m = m} {α} ne h) zero =
    subst (λ R → replaceTy α R (＇ β) ≡ ＇ β)
      (sym (repM-only m (δl δt) (＇ β))) (replaceTy-other _ ne)
  tyL (RevI-extOnly {m = m} {α} ne h) (suc Z) =
    subst (λ R → replaceTy α R (δl δs Z) ≡ δl δt Z)
      (sym (repM-only m (δl δt) (＇ β))) (tyL h Z)
  tyR (RevI-extOnly {m = m} ne h) Y′ =
    subst (λ c → replaceRC c (σs Y′) ≡ σt Y′)
      (sym (rconv-only m σt)) (tyR h Y′)
  rcΣ (RevI-extOnly {m = m} ne h) =
    subst (RCΣ w) (sym (rconv-only m σt)) (rcΣ h)
  varL (RevI-extOnly ne h) zero o = inj₂ (β , refl , ne)
  varL (RevI-extOnly {m = m} ne h) (suc Z) o = varL h Z (Other-only m Z o)
  varR (RevI-extOnly {m = m} ne h) {suc Z} {Y′} (↔-only z) o =
    subst (λ c → RId c (σs Y′)) (sym (rconv-only m σt))
      (varR h z (Other-only m Z o))
  sl≡ (RevI-extOnly ne h) zero = refl
  sl≡ (RevI-extOnly ne h) (suc Z) =
    trans (sl≡ h Z) (sym (•ˢ-shift (＇ β) (δl δ₂) (σl S Z)))
  sr≡ (RevI-extOnly ne h) Y′ = sr≡ h Y′
  oPair (RevI-extOnly {m = m} {α} ne h) {suc Z} (↔-only z) o e k =
    oPair-only {S = S} {X = X} {d = d} {w = w} {δs = δs}
      {δt = δt}
      {σt = σt} {δ₂ = δ₂} {α = α} {T = ＇ β} {l = l} z e k
      (oPair h z (Other-only m Z o) e k)
  oOnly (RevI-extOnly ne h) only-here o e k = 𝒱-X★ d k only-here _
  oOnly (RevI-extOnly {m = m} {α} ne h) {suc Z} (only-only z) o e k =
    oOnly-only {S = S} {X = X} {d = d} {w = w} {δs = δs}
      {δt = δt}
      {σt = σt} {δ₂ = δ₂} {α = α} {T = ＇ β} {l = l} z e k
      (oOnly h z (Other-only m Z o) e k)
  sealS (RevI-extOnly {m = m} ne h) = SealS-only m (sealS h)

  -- a dead binder: the new variable is the store variable β, whose
  -- entry is never read
  RevI-extDead : ∀ {m : CMode Φ X (ΔL w) (storeR w)} {α}
    → β ≢ α → RevI S d w m α δs δt σs σt δ₂
    → RevI (exts-deadˢ S) d w (CMode-dead m) α
        (extOnlyI (＇ β) l δs) (extOnlyI (＇ β) l δt) σs σt
        (extOnlyI (＇ β) l δ₂)
  selfI (RevI-extDead {m = m} ne h) = SelfI-dead m {T = ＇ β} (selfI h)
  tyL (RevI-extDead {m = m} {α} ne h) zero =
    subst (λ R → replaceTy α R (＇ β) ≡ ＇ β)
      (sym (repM-dead m (δl δt) (＇ β))) (replaceTy-other _ ne)
  tyL (RevI-extDead {m = m} {α} ne h) (suc Z) =
    subst (λ R → replaceTy α R (δl δs Z) ≡ δl δt Z)
      (sym (repM-dead m (δl δt) (＇ β))) (tyL h Z)
  tyR (RevI-extDead {m = m} ne h) Y′ =
    subst (λ c → replaceRC c (σs Y′) ≡ σt Y′)
      (sym (rconv-dead m σt)) (tyR h Y′)
  rcΣ (RevI-extDead {m = m} ne h) =
    subst (RCΣ w) (sym (rconv-dead m σt)) (rcΣ h)
  varL (RevI-extDead ne h) zero o = inj₂ (β , refl , ne)
  varL (RevI-extDead {m = m} ne h) (suc Z) o = varL h Z (Other-dead m Z o)
  varR (RevI-extDead {m = m} ne h) {suc Z} {Y′} (↔-dead z) o =
    subst (λ c → RId c (σs Y′)) (sym (rconv-dead m σt))
      (varR h z (Other-dead m Z o))
  sl≡ (RevI-extDead ne h) zero = refl
  sl≡ (RevI-extDead ne h) (suc Z) =
    trans (sl≡ h Z) (sym (•ˢ-shift (＇ β) (δl δ₂) (σl S Z)))
  sr≡ (RevI-extDead ne h) Y′ = sr≡ h Y′
  oPair (RevI-extDead {m = m} {α} ne h) {suc Z} (↔-dead z) o e k =
    oPair-dead {S = S} {X = X} {d = d} {w = w} {δs = δs}
      {δt = δt}
      {σt = σt} {δ₂ = δ₂} {α = α} {T = ＇ β} {l = l} z e k
      (oPair h z (Other-dead m Z o) e k)
  oOnly (RevI-extDead {m = m} {α} ne h) {suc Z} (only-dead z) o e k =
    oOnly-dead {S = S} {X = X} {d = d} {w = w} {δs = δs}
      {δt = δt}
      {σt = σt} {δ₂ = δ₂} {α = α} {T = ＇ β} {l = l} z e k
      (oOnly h z (Other-dead m Z o) e k)
  sealS (RevI-extDead {m = m} ne h) = SealS-dead m (sealS h)

-- the hypotheses at a clause's new names
module _ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ}
    {X : TyVar Δ} {d : Dir} {w : World}
    {m : CMode Φ X (ΔL w) (storeR w)} {α : TyVar (ΔL w)}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt : Δ′ ⇒ˢ storeR w}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    (h : RevI S d w m α δs δt σs σt δ₂) where

  RevI-pairW : (np : NewPair w) (t : Tag (suc (ΔL w)) (ΔRᴺ np))
    → RevI (exts-pairˢ S) d (pairW w np t) (CMode-pair (CMode-↑ wk↪ᵗ wk↪ᵗ m))
        (toRenameᵗ wk↪ᵗ α) (pairI np δs) (pairI np δt)
        ((＇ zero) •ˢ (σs ↑ˢ pairW⊒ w np t))
        ((＇ zero) •ˢ (σt ↑ˢ pairW⊒ w np t)) (pairI np δ₂)
  RevI-pairW np t =
    RevI-extPair {β = zero} {l = entryᴺ np} (λ ())
      (subst (λ rc → replaceRC rc (＇ zero) ≡ ＇ zero)
        (sym (rconv-↑ wk↪ᵗ wk↪ᵗ m σt)) (replaceRC-new (rconv m σt)))
      (subst (λ rc → RId rc (＇ zero)) (sym (rconv-↑ wk↪ᵗ wk↪ᵗ m σt))
        (RId-new (rconv m σt)))
      (RevI-↑ (pairW⊒ w np t) h)

  RevI-onlyW : (ow : NewOnly w) (t : Tag (suc (ΔL w)) (ΔR w))
    → RevI (exts-onlyˢ S) d (onlyW w ow t) (CMode-only (CMode-↑ wk↪ᵗ id↪ᵗ m))
        (toRenameᵗ wk↪ᵗ α) (onlyI ow δs) (onlyI ow δt)
        (σs ↑ˢ onlyW⊒ w ow t) (σt ↑ˢ onlyW⊒ w ow t) (onlyI ow δ₂)
  RevI-onlyW ow t =
    RevI-extOnly {β = zero} {l = entryᴼ ow} (λ ())
      (RevI-↑ (onlyW⊒ w ow t) h)

  RevI-deadW : (np : NewPair w) (t : Tag (suc (ΔL w)) (ΔRᴺ np))
    → RevI (exts-deadˢ S) d (pairW w np t) (CMode-dead (CMode-↑ wk↪ᵗ wk↪ᵗ m))
        (toRenameᵗ wk↪ᵗ α) (deadI np δs) (deadI np δt)
        (σs ↑ˢ pairW⊒ w np t) (σt ↑ˢ pairW⊒ w np t) (deadI np δ₂)
  RevI-deadW np t =
    RevI-extDead {β = zero} {l = entryᴺ np} (λ ())
      (RevI-↑ (pairW⊒ w np t) h)

------------------------------------------------------------------------
-- Variables
------------------------------------------------------------------------

module _ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ}
    {X : TyVar Δ} {d : Dir} {w : World}
    {m : CMode Φ X (ΔL w) (storeR w)} {α : TyVar (ΔL w)}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt : Δ′ ⇒ˢ storeR w}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    (h : RevI S d w m α δs δt σs σt δ₂) where

  private
    ≈s = ↑ᴵ-refl {w = w} δs
    ≈₂ = ↑ᴵ-refl {w = w} δ₂
    R = repM m (δl δt)

    -- the rows read now
    now : ∀ {Z} {C C′} (r : Ψ ⊢ C ⊑ C′) k
      → (∀ {Vl Vr} → entry d k w (leaf (δs ↑ᴵ ⊒-refl w) Z) Vl Vr
           ⇔ 𝒱 d k r w (δ₂ ↑ᴵ ⊒-refl w) Vl Vr)
      → ∀ {Vl Vr} → entry d k w (leaf δs Z) Vl Vr ⇔ 𝒱 d k r w δ₂ Vl Vr
    now {Z} r k f =
      iff (λ v → 𝒱-resp d k r w ≈₂
             (to f (entry-≡ d k w (sym (leaf≡ ≈s Z)) v)))
          (λ v → entry-≡ d k w (leaf≡ ≈s Z)
             (from f (𝒱-resp d k r w (≈ᴵ-sym ≈₂) v)))

  -- another variable: an identity step
  oRevP : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → Other m Z → ∀ k
    → (s : Spot α) (s′ : RSpot (rconv m σt))
    → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k (X⊑Y z) w δs Vl Vr
    → ℰ d k (σ↔ S z) w δ₂ (Vl ⟨ rev s R (δl δs Z) ⟩)
        (revM (rconv m σt) s′ (σs Y′) Vr)
  oRevP {Z} z o k s s′ vl vr r =
    ℰ-steps? d k (σ↔ S z) w (rstep (just (α , R)) s (varL h Z o) vl)
      (rstep (rconv m σt) s′ (varR h z o) vr) vl vr
      (to (now (σ↔ S z) k (oPair h z o (⊒-refl w) k))
        (from (𝒱-XY d k z w) r))

  oConP : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → Other m Z → ∀ k
    → (s : Spot α) (s′ : RSpot (rconv m σt))
    → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d k (σ↔ S z) w δ₂ Wl Wr
    → ℰ d k (X⊑Y z) w δs (Wl ⟨ con s R (δl δs Z) ⟩)
        (conM (rconv m σt) s′ (σs Y′) Wr)
  oConP {Z} z o k s s′ wl wr r =
    ℰ-steps? d k (X⊑Y z) w (cstep (just (α , R)) s (varL h Z o) wl)
      (cstep (rconv m σt) s′ (varR h z o) wr) wl wr
      (to (𝒱-XY d k z w)
        (from (now (σ↔ S z) k (oPair h z o (⊒-refl w) k)) r))

  oRevO : ∀ {Z} (z : Φ ∋ Z only) → Other m Z → ∀ k → (s : Spot α)
    → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k (X⊑★ z) w δs Vl Vr
    → ℰ d k (σo S z) w δ₂ (Vl ⟨ rev s R (δl δs Z) ⟩) Vr
  oRevO {Z} z o k s vl vr r =
    ℰ-steps? d k (σo S z) w (rstep (just (α , R)) s (varL h Z o) vl) stay
      vl vr
      (to (now (σo S z) k (oOnly h z o (⊒-refl w) k))
        (from (𝒱-X★ d k z w) r))

  oConO : ∀ {Z} (z : Φ ∋ Z only) → Other m Z → ∀ k → (s : Spot α)
    → ∀ {Wl Vr} → Value Wl → Value Vr → 𝒱 d k (σo S z) w δ₂ Wl Vr
    → ℰ d k (X⊑★ z) w δs (Wl ⟨ con s R (δl δs Z) ⟩) Vr
  oConO {Z} z o k s wl vr r =
    ℰ-steps? d k (X⊑★ z) w (cstep (just (α , R)) s (varL h Z o) wl) stay
      wl vr
      (to (𝒱-X★ d k z w)
        (from (now (σo S z) k (oOnly h z o (⊒-refl w) k)) r))

-- X's rows, read now
module _ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ}
    {X : TyVar Δ} {d : Dir} {w : World} {α : TyVar (ΔL w)}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} where

  private
    ≈s = ↑ᴵ-refl {w = w} δs
    ≈t = ↑ᴵ-refl {w = w} δt
    ≈₂ = ↑ᴵ-refl {w = w} δ₂

  pairRevS : ∀ {Y} {x : Φ ∋ X ↔ Y} {α′} {σt : Δ′ ⇒ˢ storeR w}
    → SealS S d w (m-pair x α′) α δs δt σt δ₂ → ∀ {k} → 0 < k
    → ∀ {Vl Vr} → entry d k w (leaf δs X) Vl Vr
    → sealedL α (δl δt X)
        (sealedR α′ (σt Y) (𝒱 d (pred k) (σ↔ S x) w δ₂)) Vl Vr
  pairRevS {Y} {x} {α′} {σt} si {k} pos r =
    sealedL-map (toRename-id-eq α) (δl≡ ≈t X)
      (sealedR-map (toRename-id-eq α′) (renameTy-id (σt Y))
        (𝒱-resp d (pred k) (σ↔ S x) w ≈₂))
      (proj₁ si (⊒-refl w) pos (entry-≡ d k w (sym (leaf≡ ≈s X)) r))

  pairConS : ∀ {Y} {x : Φ ∋ X ↔ Y} {α′} {σt : Δ′ ⇒ˢ storeR w}
    → SealS S d w (m-pair x α′) α δs δt σt δ₂ → ∀ {k}
    → (s : Spot α) (s′ : Spot α′)
    → ∀ {Wl Wr} → 𝒱 d k (σ↔ S x) w δ₂ Wl Wr
    → entry d k w (leaf δs X)
        (Wl ⟨ sealᶜ s (δl δt X) ⟩) (Wr ⟨ sealᶜ s′ (σt Y) ⟩)
  pairConS {Y} {x} {α′} {σt} si {k} s s′ {Wl} {Wr} r =
    entry-≡ d k w (leaf≡ ≈s X)
      (subst₂ (entry d k w (leaf (δs ↑ᴵ ⊒-refl w) X))
        (⟨seal⟩-≡ (toRename-id-eq α) s (δl≡ ≈t X))
        (⟨seal⟩-≡ (toRename-id-eq α′) s′ (renameTy-id (σt Y)))
        (proj₂ si (⊒-refl w)
          (moveₛ (sym (toRename-id-eq α)) s)
          (moveₛ (sym (toRename-id-eq α′)) s′)
          (𝒱-resp d k (σ↔ S x) w (≈ᴵ-sym ≈₂) r)))

  leftRevS : ∀ {C C′} {r : Ψ ⊢ C ⊑ C′} → LRows S d w α δs δt δ₂ r
    → ∀ {k} → 0 < k → ∀ {Vl Vr} → entry d k w (leaf δs X) Vl Vr
    → sealedL α (δl δt X) (𝒱 d (onlyStage d k) r w δ₂) Vl Vr
  leftRevS {r = r} (hr , hc) {k} pos v =
    sealedL-map (toRename-id-eq α) (δl≡ ≈t X)
      (𝒱-resp d (onlyStage d k) r w ≈₂)
      (hr (⊒-refl w) pos (entry-≡ d k w (sym (leaf≡ ≈s X)) v))

  leftConS : ∀ {C C′} {r : Ψ ⊢ C ⊑ C′} → LRows S d w α δs δt δ₂ r
    → ∀ {k} → (s : Spot α) → ∀ {Wl Vr} → 𝒱 d k r w δ₂ Wl Vr
    → entry d k w (leaf δs X) (Wl ⟨ sealᶜ s (δl δt X) ⟩) Vr
  leftConS {r = r} (hr , hc) {k} s {Wl} {Vr} v =
    entry-≡ d k w (leaf≡ ≈s X)
      (subst (λ V → entry d k w (leaf (δs ↑ᴵ ⊒-refl w) X) V Vr)
        (⟨seal⟩-≡ (toRename-id-eq α) s (δl≡ ≈t X))
        (hc (⊒-refl w) (moveₛ (sym (toRename-id-eq α)) s)
          (𝒱-resp d k r w (≈ᴵ-sym ≈₂) v)))

-- X itself, only the left converting, at X's substitute r
revS-left : ∀ d n {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {X} w
    {α δs δt} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {C C′}
    (r : Ψ ⊢ C ⊑ C′)
  → LRows S {X = X} d w α δs δt δ₂ r → δl δs X ≡ ＇ α → (s : Spot α)
  → ∀ {Vl Vr} → Value Vl → Value Vr → entry d n w (leaf δs X) Vl Vr
  → ℰ d n r w δ₂ (Vl ⟨ rev s (δl δt X) (δl δs X) ⟩) Vr
revS-left d zero w r hr eq s vl vr v = ℰ-zero d r w
revS-left d (suc k) {S = S} {X} w {α} {δs} {δt} {δ₂} r hr eq s vl vr v
    with sealedL-inv
      (leftRevS {S = S} {X = X} {d = d} {w = w} {α = α} {δs = δs}
        {δt = δt} {δ₂ = δ₂} hr (s≤s z≤n) v)
revS-left ≺ (suc k) {X = X} w {δs = δs} {δt} {δ₂ = δ₂} r hr eq s vl vr v
    | W , (μ , m♯ , refl) , v′ =
  ℰ-≡ ≺ (suc k) r w δ₂ (sym (⟨⟩-pk (rev-self s (δl δt X) eq))) refl
    (ℰ-stepL ≺ k r w (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-value ≺ k r w (value-sealed vl) vr v′))
revS-left ≻ (suc k) {X = X} w {δs = δs} {δt} {δ₂ = δ₂} r hr eq s vl vr v
    | W , (μ , m♯ , refl) , v′ =
  ℰ-≡ ≻ (suc k) r w δ₂ (sym (⟨⟩-pk (rev-self s (δl δt X) eq))) refl
    (ℰ-stepL ≻ (suc k) r w (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-value ≻ (suc k) r w (value-sealed vl) vr v′))

conS-left : ∀ d n {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {X} w
    {α δs δt} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {C C′}
    (r : Ψ ⊢ C ⊑ C′) {A A′} (p : Φ ⊢ A ⊑ A′)
  → (∀ {V V′} → entry d n w (leaf δs X) V V′ → 𝒱 d n p w δs V V′)
  → LRows S {X = X} d w α δs δt δ₂ r → δl δs X ≡ ＇ α → (s : Spot α)
  → ∀ {Wl Vr} → Value Wl → Value Vr → 𝒱 d n r w δ₂ Wl Vr
  → ℰ d n p w δs (Wl ⟨ con s (δl δt X) (δl δs X) ⟩) Vr
conS-left d n {S = S} {X} w {α} {δs} {δt} {δ₂} r p f hr eq s wl vr v =
  ℰ-≡ d n p w δs (sym (⟨⟩-pk (con-self s (δl δt X) eq))) refl
    (ℰ-value d n p w (wl CT.《 CT.seal ⦃ spot‼ s ⦄ 》) vr
      (f (leftConS {S = S} {X = X} {d = d} {w = w} {α = α} {δs = δs}
            {δt = δt} {δ₂ = δ₂} hr s v)))

-- X itself, paired, the right converting too
revS-pairX : ∀ d n {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {X Y}
    (x : Φ ∋ X ↔ Y) w {α α′ δs δt σs σt}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → RevI S d w (m-pair x α′) α δs δt σs σt δ₂ → (s : Spot α)
    (s′ : Spot α′)
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (X⊑Y x) w δs Vl Vr
  → ℰ d n (σ↔ S x) w δ₂ (Vl ⟨ rev s (δl δt X) (δl δs X) ⟩)
      (Vr ⟨ rev s′ (σt Y) (σs Y) ⟩)
revS-pairX d zero {S = S} x w h s s′ vl vr r = ℰ-zero d (σ↔ S x) w
revS-pairX d (suc k) {S = S} {X} {Y} x w {α} {α′} {δs} {δt} {σt = σt}
    {δ₂} h s s′ vl vr r
    with sealedL-inv
      (pairRevS {S = S} {X = X} {d = d} {w = w} {α = α} {δs = δs}
        {δt = δt} {δ₂ = δ₂} {x = x} {α′ = α′} {σt = σt} (sealS h) (s≤s z≤n)
        (from (𝒱-XY d (suc k) x w {δ = δs}) r))
revS-pairX d (suc k) {S = S} {X} {Y} x w {α} {α′} {δs} {δt} {σt = σt}
    {δ₂} h s s′ vl vr r
    | W , (μ , m♯ , refl) , q with sealedR-inv q
revS-pairX ≺ (suc k) {S = S} {X} {Y} x w {α} {α′} {δs} {δt} {σt = σt}
    {δ₂} h s s′ vl vr r
    | W , (μ , m♯ , refl) , q | W′ , (μ′ , m♯′ , refl) , r′ =
  ℰ-≡ ≺ (suc k) (σ↔ S x) w δ₂
    (sym (⟨⟩-pk (rev-self s (δl δt X) (proj₁ (selfI h)))))
    (sym (⟨⟩-pk (rev-self s′ (σt Y) (proj₂ (selfI h)))))
    (ℰ-stepL ≺ k (σ↔ S x) w
      (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-stepR ≺ k (σ↔ S x) w
        (seal-unseal ⦃ m♯′ ⦄ ⦃ spot‼ s′ ⦄ (value-sealed vr))
        (ℰ-value ≺ k (σ↔ S x) w (value-sealed vl) (value-sealed vr) r′)))
revS-pairX ≻ (suc k) {S = S} {X} {Y} x w {α} {α′} {δs} {δt} {σt = σt}
    {δ₂} h s s′ vl vr r
    | W , (μ , m♯ , refl) , q | W′ , (μ′ , m♯′ , refl) , r′ =
  ℰ-≡ ≻ (suc k) (σ↔ S x) w δ₂
    (sym (⟨⟩-pk (rev-self s (δl δt X) (proj₁ (selfI h)))))
    (sym (⟨⟩-pk (rev-self s′ (σt Y) (proj₂ (selfI h)))))
    (ℰ-stepL ≻ (suc k) (σ↔ S x) w
      (seal-unseal ⦃ m♯ ⦄ ⦃ spot‼ s ⦄ (value-sealed vl))
      (ℰ-stepR ≻ k (σ↔ S x) w
        (seal-unseal ⦃ m♯′ ⦄ ⦃ spot‼ s′ ⦄ (value-sealed vr))
        (ℰ-value ≻ k (σ↔ S x) w (value-sealed vl) (value-sealed vr) r′)))

conS-pairX : ∀ d n {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {X Y}
    (x : Φ ∋ X ↔ Y) w {α α′ δs δt σs σt}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → RevI S d w (m-pair x α′) α δs δt σs σt δ₂ → (s : Spot α)
    (s′ : Spot α′)
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d n (σ↔ S x) w δ₂ Wl Wr
  → ℰ d n (X⊑Y x) w δs (Wl ⟨ con s (δl δt X) (δl δs X) ⟩)
      (Wr ⟨ con s′ (σt Y) (σs Y) ⟩)
conS-pairX d n {S = S} {X} {Y} x w {α} {α′} {δs} {δt} {σt = σt} {δ₂} h s s′
    wl wr r =
  ℰ-≡ d n (X⊑Y x) w δs
    (sym (⟨⟩-pk (con-self s (δl δt X) (proj₁ (selfI h)))))
    (sym (⟨⟩-pk (con-self s′ (σt Y) (proj₂ (selfI h)))))
    (ℰ-value d n (X⊑Y x) w (wl CT.《 CT.seal ⦃ spot‼ s ⦄ 》)
      (wr CT.《 CT.seal ⦃ spot‼ s′ ⦄ 》)
      (to (𝒱-XY d n x w {δ = δs})
        (pairConS {S = S} {X = X} {d = d} {w = w} {α = α} {δs = δs}
          {δt = δt} {δ₂ = δ₂} {x = x} {α′ = α′} {σt = σt} (sealS h) s s′
          r)))

-- a paired variable
revS-var : ∀ d n {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {Z Y′}
    (z : Φ ∋ Z ↔ Y′) w {X} {m : CMode Φ X (ΔL w) (storeR w)}
    {α δs δt σs σt} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → RevI S d w m α δs δt σs σt δ₂
  → (s : Spot α) (s′ : RSpot (rconv m σt))
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (X⊑Y z) w δs Vl Vr
  → ℰ d n (σ↔ S z) w δ₂ (Vl ⟨ rev s (repM m (δl δt)) (δl δs Z) ⟩)
      (revM (rconv m σt) s′ (σs Y′) Vr)
revS-var d n z w {m = m-none R rc} h s s′ vl vr r =
  oRevP h z tt n s s′ vl vr r
revS-var d n {Z = Z} z w {X} {m = m-pair x α′} h s s′ vl vr r
    with Z ≟ X
revS-var d n {Z = Z} z w {X} {m = m-pair x α′} h s s′ vl vr r
    | no ne =
  oRevP h z ne n s s′ vl vr r
revS-var d n {Z = .X} z w {X} {m = m-pair x α′} h s s′ vl vr r
    | yes refl with ↔-functional x z
revS-var d n {Z = .X} z w {X} {m = m-pair x α′} h s s′ vl vr r
    | yes refl | refl with ↔-unique x z
revS-var d n {Z = .X} .x w {X} {m = m-pair x α′} h s s′ vl vr r
    | yes refl | refl | refl =
  revS-pairX d n x w h s s′ vl vr r
revS-var d n {Z = Z} z w {X} {m = m-dead x} h s s′ vl vr r with Z ≟ X
revS-var d n {Z = Z} z w {X} {m = m-dead x} h s s′ vl vr r | no ne =
  oRevP h z ne n s s′ vl vr r
revS-var d n {Z = .X} z w {X} {m = m-dead x} h s s′ vl vr r
    | yes refl =
  ⊥-elim (↔-dead-⊥ z x)
revS-var d n {Z = Z} z w {X} {m = m-left} h s s′ vl vr r with Z ≟ X
revS-var d n {Z = Z} z w {X} {m = m-left} h s s′ vl vr r | no ne =
  oRevP h z ne n s s′ vl vr r
revS-var d n {S = S} {Z = .X} z w {X} {m = m-left} {α} {δs} {δt} h s s′ vl vr r
    | yes refl =
  revS-left d n {S = S} {X = X} w {α} {δs} {δt} (σ↔ S z)
    (proj₂ (sealS h) z) (selfI h) s vl vr
    (from (𝒱-XY d n z w) r)

conS-var : ∀ d n {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {Z Y′}
    (z : Φ ∋ Z ↔ Y′) w {X} {m : CMode Φ X (ΔL w) (storeR w)}
    {α δs δt σs σt} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → RevI S d w m α δs δt σs σt δ₂
  → (s : Spot α) (s′ : RSpot (rconv m σt))
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d n (σ↔ S z) w δ₂ Wl Wr
  → ℰ d n (X⊑Y z) w δs (Wl ⟨ con s (repM m (δl δt)) (δl δs Z) ⟩)
      (conM (rconv m σt) s′ (σs Y′) Wr)
conS-var d n z w {m = m-none R rc} h s s′ wl wr r =
  oConP h z tt n s s′ wl wr r
conS-var d n {Z = Z} z w {X} {m = m-pair x α′} h s s′ wl wr r
    with Z ≟ X
conS-var d n {Z = Z} z w {X} {m = m-pair x α′} h s s′ wl wr r
    | no ne =
  oConP h z ne n s s′ wl wr r
conS-var d n {Z = .X} z w {X} {m = m-pair x α′} h s s′ wl wr r
    | yes refl with ↔-functional x z
conS-var d n {Z = .X} z w {X} {m = m-pair x α′} h s s′ wl wr r
    | yes refl | refl with ↔-unique x z
conS-var d n {Z = .X} .x w {X} {m = m-pair x α′} h s s′ wl wr r
    | yes refl | refl | refl =
  conS-pairX d n x w h s s′ wl wr r
conS-var d n {Z = Z} z w {X} {m = m-dead x} h s s′ wl wr r with Z ≟ X
conS-var d n {Z = Z} z w {X} {m = m-dead x} h s s′ wl wr r | no ne =
  oConP h z ne n s s′ wl wr r
conS-var d n {Z = .X} z w {X} {m = m-dead x} h s s′ wl wr r
    | yes refl =
  ⊥-elim (↔-dead-⊥ z x)
conS-var d n {Z = Z} z w {X} {m = m-left} h s s′ wl wr r with Z ≟ X
conS-var d n {Z = Z} z w {X} {m = m-left} h s s′ wl wr r | no ne =
  oConP h z ne n s s′ wl wr r
conS-var d n {S = S} {Z = .X} z w {X} {m = m-left} {α} {δs} {δt} h s s′ wl wr r
    | yes refl =
  conS-left d n {S = S} {X = X} w {α} {δs} {δt} (σ↔ S z)
    (X⊑Y z) (to (𝒱-XY d n z w))
    (proj₂ (sealS h) z) (selfI h) s wl wr r

-- a left-only variable, at `★`
revS★-var : ∀ d n {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {Z}
    (z : Φ ∋ Z only) w {X} {m : CMode Φ X (ΔL w) (storeR w)}
    {α δs δt σs σt} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → RevI S d w m α δs δt σs σt δ₂ → (s : Spot α)
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (X⊑★ z) w δs Vl Vr
  → ℰ d n (σo S z) w δ₂ (Vl ⟨ rev s (repM m (δl δt)) (δl δs Z) ⟩) Vr
revS★-var d n z w {m = m-none R rc} h s vl vr r =
  oRevO h z tt n s vl vr r
revS★-var d n {Z = Z} z w {X} {m = m-pair x α′} h s vl vr r with Z ≟ X
revS★-var d n {Z = Z} z w {X} {m = m-pair x α′} h s vl vr r | no ne =
  oRevO h z ne n s vl vr r
revS★-var d n {Z = .X} z w {X} {m = m-pair x α′} h s vl vr r | yes refl =
  ⊥-elim (↔-only-⊥ x z)
revS★-var d n {Z = Z} z w {X} {m = m-dead x} h s vl vr r with Z ≟ X
revS★-var d n {Z = Z} z w {X} {m = m-dead x} h s vl vr r | no ne =
  oRevO h z ne n s vl vr r
revS★-var d n {Z = .X} z w {X} {m = m-dead x} h s vl vr r | yes refl =
  ⊥-elim (only-dead-⊥ z x)
revS★-var d n {Z = Z} z w {X} {m = m-left} h s vl vr r with Z ≟ X
revS★-var d n {Z = Z} z w {X} {m = m-left} h s vl vr r | no ne =
  oRevO h z ne n s vl vr r
revS★-var d n {S = S} {Z = .X} z w {X} {m = m-left} {α} {δs} {δt} h s vl vr r
    | yes refl =
  revS-left d n {S = S} {X = X} w {α} {δs} {δt} (σo S z)
    (proj₁ (sealS h) z) (selfI h) s vl vr
    (from (𝒱-X★ d n z w) r)

conS★-var : ∀ d n {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {Z}
    (z : Φ ∋ Z only) w {X} {m : CMode Φ X (ΔL w) (storeR w)}
    {α δs δt σs σt} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → RevI S d w m α δs δt σs σt δ₂ → (s : Spot α)
  → ∀ {Wl Vr} → Value Wl → Value Vr → 𝒱 d n (σo S z) w δ₂ Wl Vr
  → ℰ d n (X⊑★ z) w δs (Wl ⟨ con s (repM m (δl δt)) (δl δs Z) ⟩) Vr
conS★-var d n z w {m = m-none R rc} h s wl vr r =
  oConO h z tt n s wl vr r
conS★-var d n {Z = Z} z w {X} {m = m-pair x α′} h s wl vr r with Z ≟ X
conS★-var d n {Z = Z} z w {X} {m = m-pair x α′} h s wl vr r | no ne =
  oConO h z ne n s wl vr r
conS★-var d n {Z = .X} z w {X} {m = m-pair x α′} h s wl vr r | yes refl =
  ⊥-elim (↔-only-⊥ x z)
conS★-var d n {Z = Z} z w {X} {m = m-dead x} h s wl vr r with Z ≟ X
conS★-var d n {Z = Z} z w {X} {m = m-dead x} h s wl vr r | no ne =
  oConO h z ne n s wl vr r
conS★-var d n {Z = .X} z w {X} {m = m-dead x} h s wl vr r | yes refl =
  ⊥-elim (only-dead-⊥ z x)
conS★-var d n {Z = Z} z w {X} {m = m-left} h s wl vr r with Z ≟ X
conS★-var d n {Z = Z} z w {X} {m = m-left} h s wl vr r | no ne =
  oConO h z ne n s wl vr r
conS★-var d n {S = S} {Z = .X} z w {X} {m = m-left} {α} {δs} {δt} h s wl vr r
    | yes refl =
  conS-left d n {S = S} {X = X} w {α} {δs} {δt} (σo S z)
    (X⊑★ z) (to (𝒱-X★ d n z w))
    (proj₁ (sealS h) z) (selfI h) s wl vr r

------------------------------------------------------------------------
-- Functions
------------------------------------------------------------------------

-- a function applied to an argument, the result read by K at another
-- derivation and interpretation
appS : ∀ d s {Φ₁ : Corr Δ Δ′} {Φ₂ : Corr Δ₂ Δ₂′} {A A′ B B′ C C′}
    (p : Φ₁ ⊢ A ⊑ A′) (q : Φ₁ ⊢ B ⊑ B′) (q₂ : Φ₂ ⊢ C ⊑ C′) w
    {δ₁ : Interp Δ Δ′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    {Vl Vr Ul Ur} (vl : Value Vl) (vr : Value Vr)
    (FL : MFrame (ΔL w)) (FR : MFrame (storeR w))
  → Typedᴿ w (substᵗ (δr δ₁) A′) Ur
  → ℰ d s p w δ₁ Ul Ur
  → funRel d s p q w δ₁ Vl Vr
  → (∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Ql Qr} → Value Ql → Value Qr
       → 𝒱 d k q w′ (δ₁ ↑ᴵ e) Ql Qr
       → ℰ d k q₂ w′ (δ₂ ↑ᴵ e) (mplug (renameMFrame (ρL e) FL) Ql)
           (mplug (renameMFrame (ρS e) FR) Qr))
  → ℰ d s q₂ w δ₂ (mplug FL (Vl · Ul)) (mplug FR (Vr · Ur))
appS d s {A′ = A′} p q q₂ w {δ₁} {δ₂} vl vr FL FR tU inner f K =
  ℰ-bind₂ d s q q₂ w {δ₁ = δ₁} {δ₂ = δ₂} FL FR
    (ℰ-bind₂ᵀ d s p q w {δ₁ = δ₁} {δ₂ = δ₁}
      (just (app₂ _ vl)) (just (app₂ _ vr)) tU inner K₁)
    K
  where
  K₁ : ∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Pl Pr} → Value Pl → Value Pr
    → 𝒱 d k p w′ (δ₁ ↑ᴵ e) Pl Pr
    → Typedᴿ w′ (substᵗ (δr (δ₁ ↑ᴵ e)) A′) Pr → _
  K₁ e {k} k≤s {Pl} {Pr} pl pr r tP =
    ℰᵍ-map d k _
      (λ le′ w″ e′ V V′ → 𝒱≤-cast d (≤′-trans le′ (≤⇒≤′ k≤s)) le′ q w″)
      (f e (≤⇒≤′ k≤s) Pl Pr pl pr (𝒱≤-cast d ≤′-refl (≤⇒≤′ k≤s) p _ r)
        tP)

-- the right side's conversion of a mode, and how it moves to futures:
-- by the mode in the main lemma, none in the lemma at `★`
module FunS {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
    (S : PSub Φ Ψ) {X : TyVar Δ} (d : Dir)
    {A A′ B B′} (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′)
    (RF : ∀ {ΘL ΘR} → CMode Φ X ΘL ΘR → (Δ′ ⇒ˢ ΘR) → RConv ΘR)
    (RF-↑ : ∀ {ΘL ΘR ΘL′ ΘR′} (ρL : ΘL ↪ᵗ ΘL′) (ρR : ΘR ↪ᵗ ΘR′)
       (m : CMode Φ X ΘL ΘR) σ
       → RF (CMode-↑ ρL ρR m) (λ Y → renameᵗ (toRenameᵗ ρR) (σ Y))
         ≡ renRConv ρR (RF m σ))
    (revp : ∀ {w m α δs δt σs σt δ₂} → RevI S d w m α δs δt σs σt δ₂
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt A′
       → ∀ {k Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
       → ℰ d k (substᵖ S p) w δ₂
           (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (revM (RF m σt) s′ (substᵗ σs A′) Vr))
    (conp : ∀ {w m α δs δt σs σt δ₂} → RevI S d w m α δs δt σs σt δ₂
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt A′
       → ∀ {k Wl Wr} → Value Wl → Value Wr
       → 𝒱 d k (substᵖ S p) w δ₂ Wl Wr
       → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (conM (RF m σt) s′ (substᵗ σs A′) Wr))
    (revq : ∀ {w m α δs δt σs σt δ₂} → RevI S d w m α δs δt σs σt δ₂
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt B′
       → ∀ {k Vl Vr} → Value Vl → Value Vr → 𝒱 d k q w δs Vl Vr
       → ℰ d k (substᵖ S q) w δ₂
           (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) B) ⟩)
           (revM (RF m σt) s′ (substᵗ σs B′) Vr))
    (conq : ∀ {w m α δs δt σs σt δ₂} → RevI S d w m α δs δt σs σt δ₂
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt B′
       → ∀ {k Wl Wr} → Value Wl → Value Wr
       → 𝒱 d k (substᵖ S q) w δ₂ Wl Wr
       → ℰ d k q w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) B) ⟩)
           (conM (RF m σt) s′ (substᵗ σs B′) Wr))
    (revT : ∀ {w m α δs δt σs σt δ₂} → RevI S d w m α δs δt σs σt δ₂
       → (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt A′
       → ∀ {V} → Typedᴿ w (substᵗ (δr δs) A′) V
       → Typedᴿ w (substᵗ (δr δt) A′)
           (revM (RF m σt) s′ (substᵗ σs A′) V))
    (conT : ∀ {w m α δs δt σs σt δ₂} → RevI S d w m α δs δt σs σt δ₂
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
  rev-at : ∀ {n} w {m α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂) (s : Spot α)
      (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt (A′ ⇒ B′)
    → ∀ {Vl Vr} → Value Vl → Value Vr → funRel d n p q w δs Vl Vr
    → ∀ {Ul Ur} → Value Ul → Value Ur → 𝒱 d n (substᵖ S p) w δ₂ Ul Ur
    → Typedᴿ w (substᵗ (δr δ₂) (substᵗ (σr S) A′)) Ur
    → ℰ d n (substᵖ S q) w δ₂
        ((Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (A ⇒ B)) ⟩) · Ul)
        (revM (RF m σt) s′ (substᵗ σs (A′ ⇒ B′)) Vr · Ur)
  rev-at w {m} {α} {δs} {δt} {σs} {σt} {δ₂} h s s′ ps {Vl} {Vr} vl vr f
      {Ul} {Ur} ul ur a tU =
    ℰ-app-steps d (substᵖ S q) w (RF m σt) ≤-refl (β-⇒ vl ul)
      (rightApp (RF m σt) s′ vr ur)
      (λ {j} j≤n cb →
        appS d j p q (substᵖ S q) w vl vr
          (just (cast (rev s (repM m (δl δt)) (substᵗ (δl δs) B))))
          (revFrame (RF m σt) s′ (substᵗ σs B′))
          (conT h (flipRS (RF m σt) s′) (PreM-⇒₁ ps)
            (Typedᴿ-≡ (sym (tyTR h A′)) tU))
          (conp h (flipₛ s) (flipRS (RF m σt) s′) (PreM-⇒₁ ps) ul ur
            (𝒱-down d j≤n (substᵖ S p) w a))
          (funRel-down d j≤n p q w f)
          (λ e₂ {k} k≤j {Ql} {Qr} ql qr r →
            ℰᵍ-≡ (revRen e₂ m s δs δt Ql B)
              (revM-↑ e₂ (RF-↑ (ρL e₂) (ρS e₂) m σt) s′ σs Qr B′)
              (revq (RevI-↑ e₂ h) (renₛ (ρL e₂) s) (sR e₂ m σt s′)
                (PreM-↑ (PreM-⇒₂ ps) e₂ (RF-↑ (ρL e₂) (ρS e₂) m σt))
                ql qr r)))

  con-at : ∀ {n} w {m α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂) (s : Spot α)
      (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt (A′ ⇒ B′)
    → ∀ {Wl Wr} → Value Wl → Value Wr
    → funRel d n (substᵖ S p) (substᵖ S q) w δ₂ Wl Wr
    → ∀ {Ul Ur} → Value Ul → Value Ur → 𝒱 d n p w δs Ul Ur
    → Typedᴿ w (substᵗ (δr δs) A′) Ur
    → ℰ d n q w δs
        ((Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (A ⇒ B)) ⟩) · Ul)
        (conM (RF m σt) s′ (substᵗ σs (A′ ⇒ B′)) Wr · Ur)
  con-at w {m} {α} {δs} {δt} {σs} {σt} {δ₂} h s s′ ps {Wl} {Wr} wl wr f
      {Ul} {Ur} ul ur a tU =
    ℰ-app-steps d q w (RF m σt) ≤-refl (β-⇒ wl ul)
      (rightAppC (RF m σt) s′ wr ur)
      (λ {j} j≤n cb →
        appS d j (substᵖ S p) (substᵖ S q) q w wl wr
          (just (cast (con s (repM m (δl δt)) (substᵗ (δl δs) B))))
          (conFrame (RF m σt) s′ (substᵗ σs B′))
          (Typedᴿ-≡ (tyTR h A′)
            (revT h (flipRS (RF m σt) s′) (PreM-⇒₁ ps) tU))
          (revp h (flipₛ s) (flipRS (RF m σt) s′) (PreM-⇒₁ ps) ul ur
            (𝒱-down d j≤n p w a))
          (funRel-down d j≤n (substᵖ S p) (substᵖ S q) w f)
          (λ e₂ {k} k≤j {Ql} {Qr} ql qr r →
            ℰᵍ-≡ (conRen e₂ m s δs δt Ql B)
              (conM-↑ e₂ (RF-↑ (ρL e₂) (ρS e₂) m σt) s′ σs Qr B′)
              (conq (RevI-↑ e₂ h) (renₛ (ρL e₂) s) (sR e₂ m σt s′)
                (PreM-↑ (PreM-⇒₂ ps) e₂ (RF-↑ (ρL e₂) (ρS e₂) m σt))
                ql qr r)))

  fun-rev : ∀ {n w m α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂) (s : Spot α)
      (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt (A′ ⇒ B′)
    → ∀ {Vl Vr} → Value Vl → Value Vr → funRel d n p q w δs Vl Vr
    → funRel d n (substᵖ S p) (substᵖ S q) w δ₂
        (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (A ⇒ B)) ⟩)
        (revM (RF m σt) s′ (substᵗ σs (A′ ⇒ B′)) Vr)
  fun-rev {n} {w} {m} {α} {δs} {δt} {σs} {σt} h s s′ ps {Vl} {Vr} vl vr
      f {w′} e {n′} le′ Ul Ur ul ur a tU =
    ℰᵍ-map d n′ w′
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) (substᵖ S q) w″)
      (ℰᵍ-≡ (cong (_· Ul) (proj₁ eqs)) (cong (_· Ur) (proj₂ eqs))
        (rev-at w′ (RevI-↑ e h) (renₛ (ρL e) s) (sR e m σt s′)
          (PreM-↑ ps e (RF-↑ (ρL e) (ρS e) m σt))
          (renameᵗᵐ-preserves-Value (ρL e) vl)
          (renameᵗᵐ-preserves-Value (ρS e) vr)
          (funRel-down d (≤′⇒≤ le′) p q w′ (funRel-mono d n p q e f))
          ul ur (𝒱≤-cast d le′ ≤′-refl (substᵖ S p) w′ a) tU))
    where
    eqs = revV≡ e m δs δt σs (RF m σt) (RF-↑ (ρL e) (ρS e) m σt) s s′
      Vl Vr (A ⇒ B) (A′ ⇒ B′)

  fun-con : ∀ {n w m α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂) (s : Spot α)
      (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt (A′ ⇒ B′)
    → ∀ {Wl Wr} → Value Wl → Value Wr
    → funRel d n (substᵖ S p) (substᵖ S q) w δ₂ Wl Wr
    → funRel d n p q w δs
        (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (A ⇒ B)) ⟩)
        (conM (RF m σt) s′ (substᵗ σs (A′ ⇒ B′)) Wr)
  fun-con {n} {w} {m} {α} {δs} {δt} {σs} {σt} {δ₂} h s s′ ps {Wl} {Wr} wl
      wr f {w′} e {n′} le′ Ul Ur ul ur a tU =
    ℰᵍ-map d n′ w′ (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) q w″)
      (ℰᵍ-≡ (cong (_· Ul) (proj₁ eqs)) (cong (_· Ur) (proj₂ eqs))
        (con-at w′ (RevI-↑ e h) (renₛ (ρL e) s) (sR e m σt s′)
          (PreM-↑ ps e (RF-↑ (ρL e) (ρS e) m σt))
          (renameᵗᵐ-preserves-Value (ρL e) wl)
          (renameᵗᵐ-preserves-Value (ρS e) wr)
          (funRel-down d (≤′⇒≤ le′) (substᵖ S p) (substᵖ S q) w′
            (funRel-mono d n (substᵖ S p) (substᵖ S q) e f))
          ul ur (𝒱≤-cast d le′ ≤′-refl p w′ a) tU))
    where
    eqs = conV≡ e m δs δt σs (RF m σt) (RF-↑ (ρL e) (ρS e) m σt) s s′
      Wl Wr (A ⇒ B) (A′ ⇒ B′)

------------------------------------------------------------------------
-- `∀⊑∀`: both sides instantiate at a new pair of names
------------------------------------------------------------------------

module PairS {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
    (S : PSub Φ Ψ) (d : Dir) {A B} (p : pair Φ ⊢ A ⊑ B)
    (revIH : ∀ {w X′} {m : CMode (pair Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt δ₂} → RevI (exts-pairˢ S) d w m α δs δt σs σt δ₂
       → (s : Spot α) (s′ : RSpot (rconv m σt))
       → PreM w (rconv m σt) δs δt σs σt B
       → ∀ {k Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
       → ℰ d k (substᵖ (exts-pairˢ S) p) w δ₂
           (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (revM (rconv m σt) s′ (substᵗ σs B) Vr))
    (conIH : ∀ {w X′} {m : CMode (pair Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt δ₂} → RevI (exts-pairˢ S) d w m α δs δt σs σt δ₂
       → (s : Spot α) (s′ : RSpot (rconv m σt))
       → PreM w (rconv m σt) δs δt σs σt B
       → ∀ {k Wl Wr} → Value Wl → Value Wr
       → 𝒱 d k (substᵖ (exts-pairˢ S) p) w δ₂ Wl Wr
       → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (conM (rconv m σt) s′ (substᵗ σs B) Wr))
    where

  private
    p₂ = substᵖ (exts-pairˢ S) p

  -- the clause's body at the new names np, in the clause's world
  module Body {w : World} {X} {m : CMode Φ X (ΔL w) (storeR w)}
      {α δs δt σs σt δ₂} (h : RevI S d w m α δs δt σs σt δ₂) (s : Spot α)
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
      h₁ = RevI-pairW h np t

      rc≡ : rconv m₁ σt₁ ≡ renRConv wk↪ᵗ rc
      rc≡ = trans (rconv-pair (CMode-↑ wk↪ᵗ wk↪ᵗ m) (σt ↑ˢ e₁) (＇ zero))
        (rconv-↑ wk↪ᵗ wk↪ᵗ m σt)

      rc₁≡ : rconv m₁ σt₁ ≡ sucRC rc
      rc₁≡ = trans rc≡ (renRConv-wk rc)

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

    revBody : ∀ {n Vl Vr} → Value Vl → Value Vr
      → (∀ {k} → k ≤′ n → ℰ d k p w₁ (pairI np δs) (Vl •) (Vr •))
      → ℰ d n p₂ w₁ (pairI np δ₂)
          ((Vl ⟨ rev s R (substᵗ (δl δs) (`∀ A)) ⟩) •)
          (revM rc s′ (substᵗ σs (`∀ B)) Vr •)
    revBody {n} {Vl} {Vr} vl vr body =
      ℰ-app-steps d p₂ w₁ (sucRC rc) ≤-refl (β-∀• vl) (rightAll rc s′ vr)
        (λ {j} j≤n cb →
          ℰ-bind₂ d j p p₂ w₁ {δ₁ = pairI np δs} {δ₂ = pairI np δ₂}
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
                (revIH (RevI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) (sR e₂)
                  (PreM-↑ pm₁ e₂ (rconv-↑ (ρL e₂) (ρS e₂) m₁ σt₁)) ql qr q)))

    conBody : ∀ {n Wl Wr} → Value Wl → Value Wr
      → (∀ {k} → k ≤′ n → ℰ d k p₂ w₁ (pairI np δ₂) (Wl •) (Wr •))
      → ℰ d n p w₁ (pairI np δs)
          ((Wl ⟨ con s R (substᵗ (δl δs) (`∀ A)) ⟩) •)
          (conM rc s′ (substᵗ σs (`∀ B)) Wr •)
    conBody {n} {Wl} {Wr} wl wr body =
      ℰ-app-steps d p w₁ (sucRC rc) ≤-refl (β-∀• wl) (rightAllC rc s′ wr)
        (λ {j} j≤n cb →
          ℰ-bind₂ d j p₂ p w₁ {δ₁ = pairI np δ₂} {δ₂ = pairI np δs}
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
                (conIH (RevI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) (sR e₂)
                  (PreM-↑ pm₁ e₂ (rconv-↑ (ρL e₂) (ρS e₂) m₁ σt₁)) ql qr q)))

  revV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂)
      (s : Spot α) (s′ : RSpot (rconv m σt))
    → PreM w (rconv m σt) δs δt σs σt (`∀ B)
    → ∀ {Vl Vr} → Value Vl → Value Vr → allPair d n p w δs Vl Vr
    → allPair d n p₂ w δ₂
        (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩)
        (revM (rconv m σt) s′ (substᵗ σs (`∀ B)) Vr)
  revV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s s′ ps {Vl} {Vr} vl vr
      r {w′} e {n′} le′ np =
    proj₁ tr , ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p₂ w″)
      (ℰᵍ-≡ (cong _• (proj₁ eqs)) (cong _• (proj₂ eqs))
        (Body.revBody (RevI-↑ e h) (renₛ (ρL e) s)
          (RS-↑ (ρS e) (rconv-↑ (ρL e) (ρS e) m σt) s′)
          (PreM-↑ ps e (rconv-↑ (ρL e) (ρS e) m σt)) np (proj₁ tr)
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

  conV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂)
      (s : Spot α) (s′ : RSpot (rconv m σt))
    → PreM w (rconv m σt) δs δt σs σt (`∀ B)
    → ∀ {Wl Wr} → Value Wl → Value Wr → allPair d n p₂ w δ₂ Wl Wr
    → allPair d n p w δs
        (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩)
        (conM (rconv m σt) s′ (substᵗ σs (`∀ B)) Wr)
  conV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s s′ ps {Wl} {Wr} wl wr
      r {w′} e {n′} le′ np =
    proj₁ tr , ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p w″)
      (ℰᵍ-≡ (cong _• (proj₁ eqs)) (cong _• (proj₂ eqs))
        (Body.conBody (RevI-↑ e h) (renₛ (ρL e) s)
          (RS-↑ (ρS e) (rconv-↑ (ρL e) (ρS e) m σt) s′)
          (PreM-↑ ps e (rconv-↑ (ρL e) (ρS e) m σt)) np (proj₁ tr)
          (renameᵗᵐ-preserves-Value (ρL e) wl)
          (renameᵗᵐ-preserves-Value (ρS e) wr)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p₂ _
            (ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p₂ w″)
              (proj₂ tr)))))
    where
    tr = r e le′ np
    eqs = conV≡ e m δs δt σs (rconv m σt) (rconv-↑ (ρL e) (ρS e) m σt) s s′
      Wl Wr (`∀ A) (`∀ B)

------------------------------------------------------------------------
-- `∀⊑`: only the left instantiates, at a new left name
------------------------------------------------------------------------

module OnlyS {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
    (S : PSub Φ Ψ) (d : Dir) {A B} (p : only Φ ⊢ A ⊑ B)
    (RF : ∀ {Δ₀} {Φ₀ : Corr Δ₀ Δ′} {X′ : TyVar Δ₀} {ΘL ΘR}
       → CMode Φ₀ X′ ΘL ΘR → (Δ′ ⇒ˢ ΘR) → RConv ΘR)
    (RF-↑ : ∀ {Δ₀} {Φ₀ : Corr Δ₀ Δ′} {X′ : TyVar Δ₀} {ΘL ΘR ΘL′ ΘR′}
       (ρL : ΘL ↪ᵗ ΘL′) (ρR : ΘR ↪ᵗ ΘR′) (m : CMode Φ₀ X′ ΘL ΘR) σ
       → RF (CMode-↑ ρL ρR m) (λ Y → renameᵗ (toRenameᵗ ρR) (σ Y))
         ≡ renRConv ρR (RF m σ))
    (RF-only : ∀ {Δ₀} {Φ₀ : Corr Δ₀ Δ′} {X′ : TyVar Δ₀} {ΘL ΘR}
       (m : CMode Φ₀ X′ ΘL ΘR) σ → RF (CMode-only m) σ ≡ RF m σ)
    (revIH : ∀ {w X′} {m : CMode (only Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt δ₂} → RevI (exts-onlyˢ S) d w m α δs δt σs σt δ₂
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt B
       → ∀ {k Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
       → ℰ d k (substᵖ (exts-onlyˢ S) p) w δ₂
           (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (revM (RF m σt) s′ (substᵗ σs B) Vr))
    (conIH : ∀ {w X′} {m : CMode (only Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt δ₂} → RevI (exts-onlyˢ S) d w m α δs δt σs σt δ₂
       → (s : Spot α) (s′ : RSpot (RF m σt))
       → PreM w (RF m σt) δs δt σs σt B
       → ∀ {k Wl Wr} → Value Wl → Value Wr
       → 𝒱 d k (substᵖ (exts-onlyˢ S) p) w δ₂ Wl Wr
       → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           (conM (RF m σt) s′ (substᵗ σs B) Wr))
    where

  private
    p₂ = substᵖ (exts-onlyˢ S) p

  -- the clause's body at the new name ow, in the clause's world
  module Body {w : World} {X} {m : CMode Φ X (ΔL w) (storeR w)}
      {α δs δt σs σt δ₂} (h : RevI S d w m α δs δt σs σt δ₂) (s : Spot α)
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
      h₁ = RevI-onlyW h ow t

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

    revBody : ∀ {n Vl Vr} → Value Vl → Value Vr
      → (∀ {k} → k ≤′ n → ℰ d k p w₁ (onlyI ow δs) (Vl •) Vr)
      → ℰ d n p₂ w₁ (onlyI ow δ₂)
          ((Vl ⟨ rev s R (substᵗ (δl δs) (`∀ A)) ⟩) •)
          (revM rc s′ (substᵗ σs B) Vr)
    revBody {n} {Vl} {Vr} vl vr body =
      ℰᵍ-≡ refl (revM-≡ rc₁≡ s′ B≡)
        (ℰ-app-steps d p₂ w₁ nothing ≤-refl (β-∀• vl) refl
          (λ {j} j≤n cb →
            ℰ-bind₂ d j p p₂ w₁ {δ₁ = onlyI ow δs} {δ₂ = onlyI ow δ₂}
              (just (cast (rev (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
              (revFrame (RF m₁ σt₁) s₁′ (substᵗ σs₁ B))
              (body (≤⇒≤′ j≤n))
              (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
                ℰᵍ-≡
                  (trans (revRen e₂ m₁ s₁ (onlyI ow δs) (onlyI ow δt) Ql A)
                    (⟨rev⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                      (open-wk (δl δs) A)))
                  (revM-↑ e₂ (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁) s₁′ σs₁ Qr B)
                  (revIH (RevI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) (sR e₂)
                    (PreM-↑ pm₁ e₂ (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁))
                    ql qr q))))

    conBody : ∀ {n Wl Vr} → Value Wl → Value Vr
      → (∀ {k} → k ≤′ n → ℰ d k p₂ w₁ (onlyI ow δ₂) (Wl •) Vr)
      → ℰ d n p w₁ (onlyI ow δs)
          ((Wl ⟨ con s R (substᵗ (δl δs) (`∀ A)) ⟩) •)
          (conM rc s′ (substᵗ σs B) Vr)
    conBody {n} {Wl} {Vr} wl vr body =
      ℰᵍ-≡ refl (conM-≡ rc₁≡ s′ B≡)
        (ℰ-app-steps d p w₁ nothing ≤-refl (β-∀• wl) refl
          (λ {j} j≤n cb →
            ℰ-bind₂ d j p₂ p w₁ {δ₁ = onlyI ow δ₂} {δ₂ = onlyI ow δs}
              (just (cast (con (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
              (conFrame (RF m₁ σt₁) s₁′ (substᵗ σs₁ B))
              (body (≤⇒≤′ j≤n))
              (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
                ℰᵍ-≡
                  (trans (conRen e₂ m₁ s₁ (onlyI ow δs) (onlyI ow δt) Ql A)
                    (⟨con⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                      (open-wk (δl δs) A)))
                  (conM-↑ e₂ (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁) s₁′ σs₁ Qr B)
                  (conIH (RevI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) (sR e₂)
                    (PreM-↑ pm₁ e₂ (RF-↑ (ρL e₂) (ρS e₂) m₁ σt₁))
                    ql qr q))))

  revV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂)
      (s : Spot α) (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt B
    → ∀ {Vl Vr} → Value Vl → Value Vr → allOnly d n p w δs Vl Vr
    → allOnly d n p₂ w δ₂
        (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩)
        (revM (RF m σt) s′ (substᵗ σs B) Vr)
  revV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s s′ ps {Vl} {Vr} vl vr
      r {w′} e {n′} le′ ow =
    proj₁ tr , ℰᵍ-map d n′ (onlyW w′ ow (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p₂ w″)
      (ℰᵍ-≡ (cong _• (proj₁ eqs)) (proj₂ eqs)
        (Body.revBody (RevI-↑ e h) (renₛ (ρL e) s)
          (RS-↑ (ρS e) (RF-↑ (ρL e) (ρS e) m σt) s′)
          (PreM-↑ ps e (RF-↑ (ρL e) (ρS e) m σt)) ow (proj₁ tr)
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

  conV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂)
      (s : Spot α) (s′ : RSpot (RF m σt))
    → PreM w (RF m σt) δs δt σs σt B
    → ∀ {Wl Wr} → Value Wl → Value Wr → allOnly d n p₂ w δ₂ Wl Wr
    → allOnly d n p w δs
        (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩)
        (conM (RF m σt) s′ (substᵗ σs B) Wr)
  conV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s s′ ps {Wl} {Wr} wl wr
      r {w′} e {n′} le′ ow =
    proj₁ tr , ℰᵍ-map d n′ (onlyW w′ ow (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p w″)
      (ℰᵍ-≡ (cong _• (proj₁ eqs)) (proj₂ eqs)
        (Body.conBody (RevI-↑ e h) (renₛ (ρL e) s)
          (RS-↑ (ρS e) (RF-↑ (ρL e) (ρS e) m σt) s′)
          (PreM-↑ ps e (RF-↑ (ρL e) (ρS e) m σt)) ow (proj₁ tr)
          (renameᵗᵐ-preserves-Value (ρL e) wl)
          (renameᵗᵐ-preserves-Value (ρS e) wr)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p₂ _
            (ℰᵍ-map d n′ (onlyW w′ ow (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p₂ w″)
              (proj₂ tr)))))
    where
    tr = r e le′ ow
    eqs = conV≡ e m δs δt σs (RF m σt) (RF-↑ (ρL e) (ρS e) m σt) s s′
      Wl Wr (`∀ A) B

------------------------------------------------------------------------
-- `∀⊑★` (in the lemma at `★`): both instantiate, the right unconverted
------------------------------------------------------------------------

module DeadS {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
    (S : PSub Φ Ψ) (d : Dir) {A} (p : dead Φ ⊢ A ⊑ ★)
    (revIH : ∀ {w X′} {m : CMode (dead Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt δ₂} → RevI (exts-deadˢ S) d w m α δs δt σs σt δ₂
       → (s : Spot α)
       → ∀ {k Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
       → ℰ d k (substᵖ (exts-deadˢ S) p) w δ₂
           (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩) Vr)
    (conIH : ∀ {w X′} {m : CMode (dead Φ) X′ (ΔL w) (storeR w)}
       {α δs δt σs σt δ₂} → RevI (exts-deadˢ S) d w m α δs δt σs σt δ₂
       → (s : Spot α)
       → ∀ {k Wl Wr} → Value Wl → Value Wr
       → 𝒱 d k (substᵖ (exts-deadˢ S) p) w δ₂ Wl Wr
       → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
           Wr)
    where

  private
    p₂ = substᵖ (exts-deadˢ S) p

  -- the clause's body at the new names np, in the clause's world
  module Body {w : World} {X} {m : CMode Φ X (ΔL w) (storeR w)}
      {α δs δt σs σt δ₂} (h : RevI S d w m α δs δt σs σt δ₂) (s : Spot α)
      (np : NewPair w) (t : Tag (suc (ΔL w)) (ΔRᴺ np)) where

    private
      w₁ = pairW w np t
      m₁ = CMode-dead (CMode-↑ wk↪ᵗ wk↪ᵗ m)
      R = repM m (δl δt)
      h₁ = RevI-deadW h np t

      s₁ : Spot (toRenameᵗ wk↪ᵗ α)
      s₁ = moveₛ (sym (toRename-wk-eq α)) (sucₛ s)

      R≡ : repM m₁ (δl (deadI np δt)) ≡ ⇑ᵗ R
      R≡ = trans (repM-dead (CMode-↑ wk↪ᵗ wk↪ᵗ m) (δl (δt ↑ᴾ np)) (＇ zero))
        (trans (repM-↑ wk↪ᵗ wk↪ᵗ m (δl δt)) (renameᵗ-wk-eq R))

    revBody : ∀ {n Vl Wr} → Value Vl
      → (∀ {k} → k ≤′ n → ℰ d k p w₁ (deadI np δs) (Vl •) (Wr •))
      → ℰ d n p₂ w₁ (deadI np δ₂)
          ((Vl ⟨ rev s R (substᵗ (δl δs) (`∀ A)) ⟩) •) (Wr •)
    revBody {n} {Vl} {Wr} vl body =
      ℰ-app-steps d p₂ w₁ nothing ≤-refl (β-∀• vl) refl
        (λ {j} j≤n cb →
          ℰ-bind₂ d j p p₂ w₁ {δ₁ = deadI np δs} {δ₂ = deadI np δ₂}
            (just (cast (rev (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
            nothing (body (≤⇒≤′ j≤n))
            (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
              ℰᵍ-≡
                (trans (revRen e₂ m₁ s₁ (deadI np δs) (deadI np δt) Ql A)
                  (⟨rev⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                    (open-wk (δl δs) A)))
                refl
                (revIH (RevI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) ql qr q)))

    conBody : ∀ {n Wl Wr} → Value Wl
      → (∀ {k} → k ≤′ n → ℰ d k p₂ w₁ (deadI np δ₂) (Wl •) (Wr •))
      → ℰ d n p w₁ (deadI np δs)
          ((Wl ⟨ con s R (substᵗ (δl δs) (`∀ A)) ⟩) •) (Wr •)
    conBody {n} {Wl} {Wr} wl body =
      ℰ-app-steps d p w₁ nothing ≤-refl (β-∀• wl) refl
        (λ {j} j≤n cb →
          ℰ-bind₂ d j p₂ p w₁ {δ₁ = deadI np δ₂} {δ₂ = deadI np δs}
            (just (cast (con (sucₛ s) (⇑ᵗ R) (substᵗ (extsᵗ (δl δs)) A))))
            nothing (body (≤⇒≤′ j≤n))
            (λ e₂ {k} k≤j {Ql} {Qr} ql qr q →
              ℰᵍ-≡
                (trans (conRen e₂ m₁ s₁ (deadI np δs) (deadI np δt) Ql A)
                  (⟨con⟩-ren (ρL e₂) (toRename-wk-eq α) (sucₛ s) R≡
                    (open-wk (δl δs) A)))
                refl
                (conIH (RevI-↑ e₂ h₁) (renₛ (ρL e₂) s₁) ql qr q)))

  revV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂) (s : Spot α)
    → ∀ {Vl Wr} → Value Vl → allDead d n p w δs Vl Wr
    → allDead d n p₂ w δ₂
        (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩) Wr
  revV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s {Vl} {Wr} vl r
      {w′} e {n′} le′ np =
    proj₁ tr , ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p₂ w″)
      (ℰᵍ-≡ (cong _• (revRen e m s δs δt (renameᵗᵐ (ρL e) Vl) (`∀ A)))
        refl
        (Body.revBody (RevI-↑ e h) (renₛ (ρL e) s) np (proj₁ tr)
          (renameᵗᵐ-preserves-Value (ρL e) vl)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p _
            (ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p w″)
              (proj₂ tr)))))
    where
    tr = r e le′ np

  conV : ∀ {n} w {X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
      (h : RevI S d w m α δs δt σs σt δ₂) (s : Spot α)
    → ∀ {Wl Wr} → Value Wl → allDead d n p₂ w δ₂ Wl Wr
    → allDead d n p w δs
        (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) (`∀ A)) ⟩) Wr
  conV {n} w {m = m} {α} {δs} {δt} {σs} {σt} h s {Wl} {Wr} wl r
      {w′} e {n′} le′ np =
    proj₁ tr , ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
      (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) p w″)
      (ℰᵍ-≡ (cong _• (conRen e m s δs δt (renameᵗᵐ (ρL e) Wl) (`∀ A)))
        refl
        (Body.conBody (RevI-↑ e h) (renₛ (ρL e) s) np (proj₁ tr)
          (renameᵗᵐ-preserves-Value (ρL e) wl)
          (λ {k} k≤ → ℰ-down d (≤′⇒≤ k≤) p₂ _
            (ℰᵍ-map d n′ (pairW w′ np (proj₁ tr))
              (λ le″ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le″ le′) le″ p₂ w″)
              (proj₂ tr)))))
    where
    tr = r e le′ np

------------------------------------------------------------------------
-- The clauses read at a generic direction
------------------------------------------------------------------------

private
  𝒱-⇒ : ∀ d n {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′)
      (q : Φ ⊢ B ⊑ B′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
    → funRel d n p q w δ V V′ ⇔ 𝒱 d n (⇒⊑⇒ p q) w δ V V′
  𝒱-⇒ ≺ n p q w = ⇔-id
  𝒱-⇒ ≻ n p q w = ⇔-id

  𝒱-∀ : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
    → allPair d n p w δ V V′ ⇔ 𝒱 d n (∀⊑∀ p) w δ V V′
  𝒱-∀ ≺ n p w = ⇔-id
  𝒱-∀ ≻ n p w = ⇔-id

  𝒱-∀⊑⇒ : ∀ d n {Φ : Corr Δ Δ′} {A B₁ B₂} (a : NonVar A) (z : zero ∈ᵗ A)
      (p : only Φ ⊢ A ⊑ B₁ ⇒ B₂) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
    → allOnly d n p w δ V V′ ⇔ 𝒱 d n (∀⊑ a z p) w δ V V′
  𝒱-∀⊑⇒ ≺ n a z p w = ⇔-id
  𝒱-∀⊑⇒ ≻ n a z p w = ⇔-id

  𝒱-∀⊑∀ : ∀ d n {Φ : Corr Δ Δ′} {A B} (a : NonVar A) (z : zero ∈ᵗ A)
      (p : only Φ ⊢ A ⊑ `∀ B) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
    → allOnly d n p w δ V V′ ⇔ 𝒱 d n (∀⊑ a z p) w δ V V′
  𝒱-∀⊑∀ ≺ n a z p w = ⇔-id
  𝒱-∀⊑∀ ≻ n a z p w = ⇔-id

  𝒱-bot : ∀ d n {Φ : Corr Δ Δ′} w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
    → 𝒱 d n (bot-elim {Φ = Φ}) w δ V V′ → ⊥
  𝒱-bot ≺ n w ()
  𝒱-bot ≻ n w ()

  -- a left-only bound variable's body is not below a variable or a
  -- base type
  nv⊑var : ∀ {Φ : Corr Δ Δ′} {A Y} → Φ ⊢ A ⊑ ＇ Y → NonVar A → ⊥
  nv⊑var (X⊑Y x) ()
  nv⊑var (∀⊑ a z p) nv = nv⊑var p a
  nv⊑var (∀⊑ᴸ y a z p) nv = nv⊑var p a

  ⊑ι-closed : ∀ {Φ : Corr Δ Δ′} {A ι} → Φ ⊢ A ⊑ ‵ ι → ∀ {X} → X ∈ᵗ A
    → ⊥
  ⊑ι-closed ι⊑ι ()
  ⊑ι-closed (∀⊑ a z p) (∈-all x) = ⊑ι-closed p x
  ⊑ι-closed (∀⊑ᴸ y a z p) (∈-all x) = ⊑ι-closed p x

  -- the right side's conversion of a value
  revM-fun : ∀ {Θ} (rc : RConv Θ) s′ {C D} {V : Term Θ}
    → Value V → Value (revM rc s′ (C ⇒ D) V)
  revM-fun nothing tt v = v
  revM-fun (just (α′ , R)) s′ v = v CT.《 CT.fun 》

  revM-all : ∀ {Θ} (rc : RConv Θ) s′ {C} {V : Term Θ}
    → Value V → Value (revM rc s′ (`∀ C) V)
  revM-all nothing tt v = v
  revM-all (just (α′ , R)) s′ v = v CT.《 CT.all 》

  conM-fun : ∀ {Θ} (rc : RConv Θ) s′ {C D} {V : Term Θ}
    → Value V → Value (conM rc s′ (C ⇒ D) V)
  conM-fun nothing tt v = v
  conM-fun (just (α′ , R)) s′ v = v CT.《 CT.fun 》

  conM-all : ∀ {Θ} (rc : RConv Θ) s′ {C} {V : Term Θ}
    → Value V → Value (conM rc s′ (`∀ C) V)
  conM-all nothing tt v = v
  conM-all (just (α′ , R)) s′ v = v CT.《 CT.all 》

  -- at a base type, the right side's conversion is an identity step
  rstepι : ∀ {Θ} (rc : RConv Θ) s′ {ι} {V : Term Θ}
    → Value V → revM rc s′ (‵ ι) V —→? V
  rstepι nothing tt v = stay
  rstepι (just (α′ , R)) s′ v = step (β-id v)

  cstepι : ∀ {Θ} (rc : RConv Θ) s′ {ι} {V : Term Θ}
    → Value V → conM rc s′ (‵ ι) V —→? V
  cstepι nothing tt v = stay
  cstepι (just (α′ , R)) s′ v = step (β-id v)

  -- the right type ★ is its own store preimage
  pre★ : ∀ {w : World} {rc} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt}
    → PreM w rc δs δt σs σt ★
  pNo pre★ eq = refl
  pJust pre★ eq = preB refl ,ᵖ preB refl

  pre★⇒ : ∀ {w : World} {rc} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σs σt}
    → PreM w rc δs δt σs σt (★ ⇒ ★)
  pNo pre★⇒ eq = refl
  pJust pre★⇒ eq = preB refl ,ᵖ preB refl

  -- the right side of `⇒⊑★` and `∀⊑★`: an injection, its payload mapped
  funStar-map₂ : ∀ {d n} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {A B A₂ B₂}
      {p : Φ ⊢ A ⊑ ★} {q : Φ ⊢ B ⊑ ★} {p₂ : Ψ ⊢ A₂ ⊑ ★} {q₂ : Ψ ⊢ B₂ ⊑ ★}
      {w} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {Vl Vl′ Vr}
    → (∀ {Wr} → Value Wr → funRel d n p q w δ Vl Wr
         → funRel d n p₂ q₂ w δ₂ Vl′ Wr)
    → Value Vr → funStar d n p q w δ Vl Vr → funStar d n p₂ q₂ w δ₂ Vl′ Vr
  funStar-map₂ f (v CT.《 i 》) (inj , r) = inj , f v r
  funStar-map₂ f (CT.ƛ N) ()
  funStar-map₂ f (CT.Λ v) ()
  funStar-map₂ f (CT.$ k) ()

  allDeadStar-map₂ : ∀ {d n} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {A A₂}
      {p : dead Φ ⊢ A ⊑ ★} {p₂ : dead Ψ ⊢ A₂ ⊑ ★}
      {w} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {Vl Vl′ Vr}
    → (∀ {Wr} → allDead d n p w δ Vl Wr → allDead d n p₂ w δ₂ Vl′ Wr)
    → Value Vr → allDeadStar d n p w δ Vl Vr
    → allDeadStar d n p₂ w δ₂ Vl′ Vr
  allDeadStar-map₂ f (v CT.《 i 》) (inj , r) = inj , f r
  allDeadStar-map₂ f (CT.ƛ N) ()
  allDeadStar-map₂ f (CT.Λ v) ()
  allDeadStar-map₂ f (CT.$ k) ()

------------------------------------------------------------------------
-- The guarded clause, read by `𝒱`
------------------------------------------------------------------------

-- at a positive stage, `Gᵇ` is `𝒱` at a body: not a variable, and with
-- a variable occurring in it
Gᵇ⇔𝒱 : ∀ k {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) {X} → X ∈ᵗ A → NonVar A
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Gᵇ ≻ (suc k) p w δ Vl Vr ⇔ 𝒱 ≻ (suc k) p w δ Vl Vr
Gᵇ⇔𝒱 k ★⊑★ () nv w
Gᵇ⇔𝒱 k ι⊑★ () nv w
Gᵇ⇔𝒱 k (X⊑★ x) i () w
Gᵇ⇔𝒱 k (⇒⊑★ p q) i nv w = ⇔-id
Gᵇ⇔𝒱 k (∀⊑ a z p) i nv w = ⇔-id
Gᵇ⇔𝒱 k (∀⊑ᴸ y a z p) i nv w = ⊥-elim (∀⊑ᴸ★⊥ z p)
Gᵇ⇔𝒱 k (∀⊑★ p) i nv w = ⇔-id
Gᵇ⇔𝒱 k bot⊑★ i nv w = iff (λ ()) (λ ())

-- the guarded clause is the left-only clause, at positive stages
module _ {Φ : Corr Δ Δ′} {A} (a : NonVar A) (z : zero ∈ᵗ A)
    (p : only Φ ⊢ A ⊑ ★) where

  private
    toV : ∀ {m n} (le : m ≤′ n) → 0 < m → ∀ w
      {δ : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {V V′}
      → Gᵇ≤ ≻ le p w δ V V′ → 𝒱≤ ≻ le p w δ V V′
    toV {suc j} le (s≤s z≤n) w r =
      𝒱≤-cast ≻ ≤′-refl le p w
        (to (Gᵇ⇔𝒱 j p z a w) (Gᵇ≤→Gᵇ ≻ le p w r))

    fromV : ∀ {m n} (le : m ≤′ n) → 0 < m → ∀ w
      {δ : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {V V′}
      → 𝒱≤ ≻ le p w δ V V′ → Gᵇ≤ ≻ le p w δ V V′
    fromV {suc j} le (s≤s z≤n) w r =
      Gᵇ→Gᵇ≤ ≻ le p w
        (from (Gᵇ⇔𝒱 j p z a w) (𝒱≤-cast ≻ le ≤′-refl p w r))

  G→allOnly : ∀ k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → allOnlyG ≻ (suc k) p w δ Vl Vr → allOnly ≻ (suc k) p w δ Vl Vr
  G→allOnly k w {δ} f e le ow =
    map₂ (ℰᵍ-map⁺ ≻ _ _
      (λ le′ pos w″ e′ V V′ r →
        toV (≤′-trans le′ le) pos w″
          {δ = extOnlyI (＇ zero) (entryᴼ ow) ((δ ↑ᴵ e) ↑ᴼ ow) ↑ᴵ e′}
          {V = V} {V′} r)
      ) (f e le ow)

  allOnly→G : ∀ k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → allOnly ≻ (suc k) p w δ Vl Vr → allOnlyG ≻ (suc k) p w δ Vl Vr
  allOnly→G k w {δ} f e le ow =
    map₂ (ℰᵍ-map⁺ ≻ _ _
      (λ le′ pos w″ e′ V V′ r →
        fromV (≤′-trans le′ le) pos w″
          {δ = extOnlyI (＇ zero) (entryᴼ ow) ((δ ↑ᴵ e) ↑ᴼ ow) ↑ᴵ e′}
          {V = V} {V′} r)
      ) (f e le ow)

-- relations that do not read the interpretation, across contexts
private
  module _ {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {w : World}
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
      {Vl Vr} where

    ★★₂ : ∀ d n → 𝒱 d n (★⊑★ {Φ = Φ}) w δ Vl Vr
      → 𝒱 d n (★⊑★ {Φ = Ψ}) w δ₂ Vl Vr
    ★★₂ ≺ n r = r
    ★★₂ ≻ zero r = r
    ★★₂ ≻ (suc k) r = r

    ι★₂ : ∀ d n {ι} → 𝒱 d n (ι⊑★ {Φ = Φ} {ι = ι}) w δ Vl Vr
      → 𝒱 d n (ι⊑★ {Φ = Ψ} {ι = ι}) w δ₂ Vl Vr
    ι★₂ ≺ n r = r
    ι★₂ ≻ zero r = r
    ι★₂ ≻ (suc k) r = r

    ιι₂ : ∀ d n {ι} → 𝒱 d n (ι⊑ι {Φ = Φ} {ι = ι}) w δ Vl Vr
      → 𝒱 d n (ι⊑ι {Φ = Ψ} {ι = ι}) w δ₂ Vl Vr
    ιι₂ ≺ n r = r
    ιι₂ ≻ n r = r

------------------------------------------------------------------------
-- The lemma at `★`: the right is not converted
------------------------------------------------------------------------

RevS★ : Dir → ∀ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
  → PSub Φ Ψ → ∀ {A} → Φ ⊢ A ⊑ ★ → Set₁
RevS★ d {Φ = Φ} S {A} p =
  ∀ {w X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
  → RevI S d w m α δs δt σs σt δ₂ → (s : Spot α)
  → ∀ {k Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
  → ℰ d k (substᵖ S p) w δ₂
      (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩) Vr

ConS★ : Dir → ∀ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
  → PSub Φ Ψ → ∀ {A} → Φ ⊢ A ⊑ ★ → Set₁
ConS★ d {Φ = Φ} S {A} p =
  ∀ {w X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
  → RevI S d w m α δs δt σs σt δ₂ → (s : Spot α)
  → ∀ {k Wl Wr} → Value Wl → Value Wr → 𝒱 d k (substᵖ S p) w δ₂ Wl Wr
  → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩) Wr

-- the right side's conversion when the right is not converted
private
  noRF : ∀ {Δ₀ Δ′} {Φ₀ : Corr Δ₀ Δ′} {X′ : TyVar Δ₀} {ΘL ΘR}
    → CMode Φ₀ X′ ΘL ΘR → (Δ′ ⇒ˢ ΘR) → RConv ΘR
  noRF m σ = nothing

mutual
  revS★ : ∀ d {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
    (S : PSub Φ Ψ) {A} (p : Φ ⊢ A ⊑ ★) → RevS★ d S p
  revS★ d S ★⊑★ h s {k} vl vr r =
    ℰ-steps? d k ★⊑★ _ (step (β-id vl)) stay vl vr (★★₂ d k r)
  revS★ d S ι⊑★ h s {k} vl vr r =
    ℰ-steps? d k ι⊑★ _ (step (β-id vl)) stay vl vr (ι★₂ d k r)
  revS★ d S (X⊑★ z) h s {k} vl vr r = revS★-var d k z _ h s vl vr r
  revS★ ≺ S (⇒⊑★ p q) {w = w} {X} h s {k} vl vr r =
    ℰ-value ≺ k (substᵖ S (⇒⊑★ p q)) w (vl CT.《 CT.fun 》) vr
      (funStar-map₂ (λ v f → fun-rev h s tt pre★⇒ vl v f) vr r)
    where
    open FunS S {X = X} ≺ p q noRF (λ ρL ρR m σ → refl)
      (λ h′ s₁ s′ _ → revS★ ≺ S p h′ s₁) (λ h′ s₁ s′ _ → conS★ ≺ S p h′ s₁)
      (λ h′ s₁ s′ _ → revS★ ≺ S q h′ s₁) (λ h′ s₁ s′ _ → conS★ ≺ S q h′ s₁)
      (λ h′ _ pm t → noTypedR _ pm t) (λ h′ _ pm t → noTypedC _ pm t)
  revS★ ≻ S (⇒⊑★ p q) h s {zero} vl vr r = ℰ-zero ≻ (substᵖ S (⇒⊑★ p q)) _
  revS★ ≻ S (⇒⊑★ p q) {w = w} {X} h s {suc k} vl vr r =
    ℰ-value ≻ (suc k) (substᵖ S (⇒⊑★ p q)) w (vl CT.《 CT.fun 》) vr
      (funStar-map₂ (λ v f → fun-rev h s tt pre★⇒ vl v f) vr r)
    where
    open FunS S {X = X} ≻ p q noRF (λ ρL ρR m σ → refl)
      (λ h′ s₁ s′ _ → revS★ ≻ S p h′ s₁) (λ h′ s₁ s′ _ → conS★ ≻ S p h′ s₁)
      (λ h′ s₁ s′ _ → revS★ ≻ S q h′ s₁) (λ h′ s₁ s′ _ → conS★ ≻ S q h′ s₁)
      (λ h′ _ pm t → noTypedR _ pm t) (λ h′ _ pm t → noTypedC _ pm t)
  revS★ ≺ S (∀⊑ a z p) {w = w} h s {k} vl vr (i , r) =
    ℰ-value ≺ k (substᵖ S (∀⊑ a z p)) w (vl CT.《 CT.all 》) vr
      (to (injOf-subst (exts-onlyˢ S) a p) i ,
       OnlyS.revV S ≺ p noRF (λ ρL ρR m σ → refl) (λ m σ → refl)
         (λ h′ s₁ s′ _ → revS★ ≺ (exts-onlyˢ S) p h′ s₁)
         (λ h′ s₁ s′ _ → conS★ ≺ (exts-onlyˢ S) p h′ s₁)
         w h s tt pre★ vl vr r)
  revS★ ≻ S (∀⊑ a z p) h s {zero} vl vr r = ℰ-zero ≻ (substᵖ S (∀⊑ a z p)) _
  revS★ ≻ S (∀⊑ a z p) {w = w} h s {suc k} vl vr (i , r) =
    ℰ-value ≻ (suc k) (substᵖ S (∀⊑ a z p)) w (vl CT.《 CT.all 》) vr
      (to (injOf-subst (exts-onlyˢ S) a p) i ,
       allOnly→G (substNonVar _ a) (subst-∈ᵗ z var-∈)
         (substᵖ (exts-onlyˢ S) p) k w
         (OnlyS.revV S ≻ p noRF (λ ρL ρR m σ → refl) (λ m σ → refl)
           (λ h′ s₁ s′ _ → revS★ ≻ (exts-onlyˢ S) p h′ s₁)
           (λ h′ s₁ s′ _ → conS★ ≻ (exts-onlyˢ S) p h′ s₁)
           w h s tt pre★ vl vr (G→allOnly a z p k w r)))
  revS★ ≺ S (∀⊑★ p) {w = w} h s {k} vl vr r =
    ℰ-value ≺ k (substᵖ S (∀⊑★ p)) w (vl CT.《 CT.all 》) vr
      (allDeadStar-map₂
        (DeadS.revV S ≺ p (revS★ ≺ (exts-deadˢ S) p)
          (conS★ ≺ (exts-deadˢ S) p) w h s vl)
        vr r)
  revS★ ≻ S (∀⊑★ p) h s {zero} vl vr r = ℰ-zero ≻ (substᵖ S (∀⊑★ p)) _
  revS★ ≻ S (∀⊑★ p) {w = w} h s {suc k} vl vr r =
    ℰ-value ≻ (suc k) (substᵖ S (∀⊑★ p)) w (vl CT.《 CT.all 》) vr
      (allDeadStar-map₂
        (DeadS.revV S ≻ p (revS★ ≻ (exts-deadˢ S) p)
          (conS★ ≻ (exts-deadˢ S) p) w h s vl)
        vr r)
  revS★ d S (∀⊑ᴸ y a z p) = ⊥-elim (∀⊑ᴸ★⊥ z p)
  revS★ ≺ S bot⊑★ h s vl vr ()
  revS★ ≻ S bot⊑★ h s vl vr ()

  conS★ : ∀ d {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
    (S : PSub Φ Ψ) {A} (p : Φ ⊢ A ⊑ ★) → ConS★ d S p
  conS★ d S ★⊑★ h s {k} wl wr r =
    ℰ-steps? d k ★⊑★ _ (step (β-id wl)) stay wl wr (★★₂ d k r)
  conS★ d S ι⊑★ h s {k} wl wr r =
    ℰ-steps? d k ι⊑★ _ (step (β-id wl)) stay wl wr (ι★₂ d k r)
  conS★ d S (X⊑★ z) h s {k} wl wr r = conS★-var d k z _ h s wl wr r
  conS★ ≺ S (⇒⊑★ p q) {w = w} {X} h s {k} wl wr r =
    ℰ-value ≺ k (⇒⊑★ p q) w (wl CT.《 CT.fun 》) wr
      (funStar-map₂ (λ v f → fun-con h s tt pre★⇒ wl v f) wr r)
    where
    open FunS S {X = X} ≺ p q noRF (λ ρL ρR m σ → refl)
      (λ h′ s₁ s′ _ → revS★ ≺ S p h′ s₁) (λ h′ s₁ s′ _ → conS★ ≺ S p h′ s₁)
      (λ h′ s₁ s′ _ → revS★ ≺ S q h′ s₁) (λ h′ s₁ s′ _ → conS★ ≺ S q h′ s₁)
      (λ h′ _ pm t → noTypedR _ pm t) (λ h′ _ pm t → noTypedC _ pm t)
  conS★ ≻ S (⇒⊑★ p q) h s {zero} wl wr r = ℰ-zero ≻ (⇒⊑★ p q) _
  conS★ ≻ S (⇒⊑★ p q) {w = w} {X} h s {suc k} wl wr r =
    ℰ-value ≻ (suc k) (⇒⊑★ p q) w (wl CT.《 CT.fun 》) wr
      (funStar-map₂ (λ v f → fun-con h s tt pre★⇒ wl v f) wr r)
    where
    open FunS S {X = X} ≻ p q noRF (λ ρL ρR m σ → refl)
      (λ h′ s₁ s′ _ → revS★ ≻ S p h′ s₁) (λ h′ s₁ s′ _ → conS★ ≻ S p h′ s₁)
      (λ h′ s₁ s′ _ → revS★ ≻ S q h′ s₁) (λ h′ s₁ s′ _ → conS★ ≻ S q h′ s₁)
      (λ h′ _ pm t → noTypedR _ pm t) (λ h′ _ pm t → noTypedC _ pm t)
  conS★ ≺ S (∀⊑ a z p) {w = w} h s {k} wl wr (i , r) =
    ℰ-value ≺ k (∀⊑ a z p) w (wl CT.《 CT.all 》) wr
      (from (injOf-subst (exts-onlyˢ S) a p) i ,
       OnlyS.conV S ≺ p noRF (λ ρL ρR m σ → refl) (λ m σ → refl)
         (λ h′ s₁ s′ _ → revS★ ≺ (exts-onlyˢ S) p h′ s₁)
         (λ h′ s₁ s′ _ → conS★ ≺ (exts-onlyˢ S) p h′ s₁)
         w h s tt pre★ wl wr r)
  conS★ ≻ S (∀⊑ a z p) h s {zero} wl wr r = ℰ-zero ≻ (∀⊑ a z p) _
  conS★ ≻ S (∀⊑ a z p) {w = w} h s {suc k} wl wr (i , r) =
    ℰ-value ≻ (suc k) (∀⊑ a z p) w (wl CT.《 CT.all 》) wr
      (from (injOf-subst (exts-onlyˢ S) a p) i ,
       allOnly→G a z p k w
         (OnlyS.conV S ≻ p noRF (λ ρL ρR m σ → refl) (λ m σ → refl)
           (λ h′ s₁ s′ _ → revS★ ≻ (exts-onlyˢ S) p h′ s₁)
           (λ h′ s₁ s′ _ → conS★ ≻ (exts-onlyˢ S) p h′ s₁)
           w h s tt pre★ wl wr
           (G→allOnly (substNonVar _ a) (subst-∈ᵗ z var-∈)
             (substᵖ (exts-onlyˢ S) p) k w r)))
  conS★ ≺ S (∀⊑★ p) {w = w} h s {k} wl wr r =
    ℰ-value ≺ k (∀⊑★ p) w (wl CT.《 CT.all 》) wr
      (allDeadStar-map₂
        (DeadS.conV S ≺ p (revS★ ≺ (exts-deadˢ S) p)
          (conS★ ≺ (exts-deadˢ S) p) w h s wl)
        wr r)
  conS★ ≻ S (∀⊑★ p) h s {zero} wl wr r = ℰ-zero ≻ (∀⊑★ p) _
  conS★ ≻ S (∀⊑★ p) {w = w} h s {suc k} wl wr r =
    ℰ-value ≻ (suc k) (∀⊑★ p) w (wl CT.《 CT.all 》) wr
      (allDeadStar-map₂
        (DeadS.conV S ≻ p (revS★ ≻ (exts-deadˢ S) p)
          (conS★ ≻ (exts-deadˢ S) p) w h s wl)
        wr r)
  conS★ d S (∀⊑ᴸ y a z p) = ⊥-elim (∀⊑ᴸ★⊥ z p)
  conS★ ≺ S bot⊑★ h s wl wr ()
  conS★ ≻ S bot⊑★ h s wl wr ()

------------------------------------------------------------------------
-- The main lemma: the right converts as the mode says
------------------------------------------------------------------------

RevS : Dir → ∀ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
  → PSub Φ Ψ → ∀ {A B} → Φ ⊢ A ⊑ B → Set₁
RevS d {Φ = Φ} S {A} {B} p =
  ∀ {w X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
  → RevI S d w m α δs δt σs σt δ₂
  → (s : Spot α) (s′ : RSpot (rconv m σt))
  → PreM w (rconv m σt) δs δt σs σt B
  → ∀ {k Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
  → ℰ d k (substᵖ S p) w δ₂
      (Vl ⟨ rev s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
      (revM (rconv m σt) s′ (substᵗ σs B) Vr)

ConS : Dir → ∀ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
  → PSub Φ Ψ → ∀ {A B} → Φ ⊢ A ⊑ B → Set₁
ConS d {Φ = Φ} S {A} {B} p =
  ∀ {w X} {m : CMode Φ X (ΔL w) (storeR w)} {α δs δt σs σt δ₂}
  → RevI S d w m α δs δt σs σt δ₂
  → (s : Spot α) (s′ : RSpot (rconv m σt))
  → PreM w (rconv m σt) δs δt σs σt B
  → ∀ {k Wl Wr} → Value Wl → Value Wr → 𝒱 d k (substᵖ S p) w δ₂ Wl Wr
  → ℰ d k p w δs (Wl ⟨ con s (repM m (δl δt)) (substᵗ (δl δs) A) ⟩)
      (conM (rconv m σt) s′ (substᵗ σs B) Wr)

-- into `★`: the lemma at `★`, and the right side's identity step
revSC★ : ∀ d {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
  (S : PSub Φ Ψ) {A} (p : Φ ⊢ A ⊑ ★) → RevS d S p
revSC★ d S p {m = m} {σt = σt} h s s′ ps vl vr r with rconv m σt
revSC★ d S p {m = m} {σt = σt} h s s′ ps vl vr r | nothing =
  revS★ d S p h s vl vr r
revSC★ ≺ S p {m = m} {σt = σt} h s s′ ps {k} vl vr r | just (α′ , R′) =
  ℰ-stepR ≺ k (substᵖ S p) _ (β-id vr) (revS★ ≺ S p h s vl vr r)
revSC★ ≻ S p {m = m} {σt = σt} h s s′ ps {zero} vl vr r
    | just (α′ , R′) =
  ℰ-zero ≻ (substᵖ S p) _
revSC★ ≻ S p {m = m} {σt = σt} h s s′ ps {suc k} vl vr r
    | just (α′ , R′) =
  ℰ-stepR ≻ k (substᵖ S p) _ (β-id vr)
    (revS★ ≻ S p h s vl vr (𝒱-down ≻ (n≤1+n k) p _ r))

conSC★ : ∀ d {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
  (S : PSub Φ Ψ) {A} (p : Φ ⊢ A ⊑ ★) → ConS d S p
conSC★ d S p {m = m} {σt = σt} h s s′ ps wl wr r with rconv m σt
conSC★ d S p {m = m} {σt = σt} h s s′ ps wl wr r | nothing =
  conS★ d S p h s wl wr r
conSC★ ≺ S p {m = m} {σt = σt} h s s′ ps {k} wl wr r | just (α′ , R′) =
  ℰ-stepR ≺ k p _ (β-id wr) (conS★ ≺ S p h s wl wr r)
conSC★ ≻ S p {m = m} {σt = σt} h s s′ ps {zero} wl wr r
    | just (α′ , R′) =
  ℰ-zero ≻ p _
conSC★ ≻ S p {m = m} {σt = σt} h s s′ ps {suc k} wl wr r
    | just (α′ , R′) =
  ℰ-stepR ≻ k p _ (β-id wr)
    (conS★ ≻ S p h s wl wr (𝒱-down ≻ (n≤1+n k) (substᵖ S p) _ r))

mutual
  revS : ∀ d {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} ⦃ _ : NoRv Φ ⦄
    (S : PSub Φ Ψ) {A B} (p : Φ ⊢ A ⊑ B) → RevS d S p
  revS d S ★⊑★ = revSC★ d S ★⊑★
  revS d S ι⊑ι {m = m} {σt = σt} h s s′ ps {k} vl vr r =
    ℰ-steps? d k ι⊑ι _ (step (β-id vl)) (rstepι (rconv m σt) s′ vr) vl vr
      (ιι₂ d k r)
  revS d S (X⊑Y z) h s s′ ps {k} vl vr r = revS-var d k z _ h s s′ vl vr r
  revS d S (⇒⊑⇒ p q) {w} {X} {m} {σt = σt} h s s′ ps {k} vl vr r =
    ℰ-value d k (substᵖ S (⇒⊑⇒ p q)) w (vl CT.《 CT.fun 》)
      (revM-fun (rconv m σt) s′ vr)
      (to (𝒱-⇒ d k (substᵖ S p) (substᵖ S q) w)
        (fun-rev h s s′ ps vl vr (from (𝒱-⇒ d k p q w) r)))
    where
    open FunS S {X = X} d p q rconv (λ ρL ρR m′ σ → rconv-↑ ρL ρR m′ σ)
      (revS d S p) (conS d S p) (revS d S q) (conS d S q)
      (λ h′ s″ pm t → revTyped _ s″ _ (rcΣ h′) (tyR h′) pm t)
      (λ h′ s″ pm t → conTyped _ s″ _ (rcΣ h′) (tyR h′) pm t)
  revS d S (∀⊑∀ p) {w} {m = m} {σt = σt} h s s′ ps {k} vl vr r =
    ℰ-value d k (substᵖ S (∀⊑∀ p)) w (vl CT.《 CT.all 》)
      (revM-all (rconv m σt) s′ vr)
      (to (𝒱-∀ d k (substᵖ (exts-pairˢ S) p) w)
        (PairS.revV S d p (revS d (exts-pairˢ S) p)
          (conS d (exts-pairˢ S) p) w h s s′ ps vl vr
          (from (𝒱-∀ d k p w) r)))
  revS d S (⇒⊑★ p q) = revSC★ d S (⇒⊑★ p q)
  revS d S ι⊑★ = revSC★ d S ι⊑★
  revS d S (X⊑★ z) = revSC★ d S (X⊑★ z)
  revS d S (∀⊑ {B = ★} a z p) = revSC★ d S (∀⊑ a z p)
  revS d S (∀⊑ {B = ＇ Y} a z p) h s s′ ps vl vr r = ⊥-elim (nv⊑var p a)
  revS d S (∀⊑ {B = ‵ ι} a z p) h s s′ ps vl vr r = ⊥-elim (⊑ι-closed p z)
  revS d S (∀⊑ {B = B₁ ⇒ B₂} a z p) {w} {m = m} {σt = σt} h s s′ ps {k}
      vl vr r =
    ℰ-value d k (substᵖ S (∀⊑ a z p)) w (vl CT.《 CT.all 》)
      (revM-fun (rconv m σt) s′ vr)
      (to (𝒱-∀⊑⇒ d k (substNonVar _ a) (subst-∈ᵗ z var-∈)
            (substᵖ (exts-onlyˢ S) p) w)
        (OnlyS.revV S d p rconv (λ ρL ρR m′ σ → rconv-↑ ρL ρR m′ σ)
          (λ m′ σ → rconv-only m′ σ) (revS d (exts-onlyˢ S) p)
          (conS d (exts-onlyˢ S) p) w h s s′ ps vl vr
          (from (𝒱-∀⊑⇒ d k a z p w) r)))
  revS d S (∀⊑ {B = `∀ B₁} a z p) {w} {m = m} {σt = σt} h s s′ ps {k}
      vl vr r =
    ℰ-value d k (substᵖ S (∀⊑ a z p)) w (vl CT.《 CT.all 》)
      (revM-all (rconv m σt) s′ vr)
      (to (𝒱-∀⊑∀ d k (substNonVar _ a) (subst-∈ᵗ z var-∈)
            (substᵖ (exts-onlyˢ S) p) w)
        (OnlyS.revV S d p rconv (λ ρL ρR m′ σ → rconv-↑ ρL ρR m′ σ)
          (λ m′ σ → rconv-only m′ σ) (revS d (exts-onlyˢ S) p)
          (conS d (exts-onlyˢ S) p) w h s s′ ps vl vr
          (from (𝒱-∀⊑∀ d k a z p w) r)))
  revS d S (∀⊑★ p) = revSC★ d S (∀⊑★ p)
  revS d S (∀⊑ᴸ y a z p) = ⊥-elim (rv-noRv y)
  revS d S bot-elim h s s′ ps {k} vl vr r = ⊥-elim (𝒱-bot d k _ r)
  revS d S bot⊑★ = revSC★ d S bot⊑★

  conS : ∀ d {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} ⦃ _ : NoRv Φ ⦄
    (S : PSub Φ Ψ) {A B} (p : Φ ⊢ A ⊑ B) → ConS d S p
  conS d S ★⊑★ = conSC★ d S ★⊑★
  conS d S ι⊑ι {m = m} {σt = σt} h s s′ ps {k} wl wr r =
    ℰ-steps? d k ι⊑ι _ (step (β-id wl)) (cstepι (rconv m σt) s′ wr) wl wr
      (ιι₂ d k r)
  conS d S (X⊑Y z) h s s′ ps {k} wl wr r = conS-var d k z _ h s s′ wl wr r
  conS d S (⇒⊑⇒ p q) {w} {X} {m} {σt = σt} h s s′ ps {k} wl wr r =
    ℰ-value d k (⇒⊑⇒ p q) w (wl CT.《 CT.fun 》)
      (conM-fun (rconv m σt) s′ wr)
      (to (𝒱-⇒ d k p q w)
        (fun-con h s s′ ps wl wr
          (from (𝒱-⇒ d k (substᵖ S p) (substᵖ S q) w) r)))
    where
    open FunS S {X = X} d p q rconv (λ ρL ρR m′ σ → rconv-↑ ρL ρR m′ σ)
      (revS d S p) (conS d S p) (revS d S q) (conS d S q)
      (λ h′ s″ pm t → revTyped _ s″ _ (rcΣ h′) (tyR h′) pm t)
      (λ h′ s″ pm t → conTyped _ s″ _ (rcΣ h′) (tyR h′) pm t)
  conS d S (∀⊑∀ p) {w} {m = m} {σt = σt} h s s′ ps {k} wl wr r =
    ℰ-value d k (∀⊑∀ p) w (wl CT.《 CT.all 》)
      (conM-all (rconv m σt) s′ wr)
      (to (𝒱-∀ d k p w)
        (PairS.conV S d p (revS d (exts-pairˢ S) p)
          (conS d (exts-pairˢ S) p) w h s s′ ps wl wr
          (from (𝒱-∀ d k (substᵖ (exts-pairˢ S) p) w) r)))
  conS d S (⇒⊑★ p q) = conSC★ d S (⇒⊑★ p q)
  conS d S ι⊑★ = conSC★ d S ι⊑★
  conS d S (X⊑★ z) = conSC★ d S (X⊑★ z)
  conS d S (∀⊑ {B = ★} a z p) = conSC★ d S (∀⊑ a z p)
  conS d S (∀⊑ {B = ＇ Y} a z p) h s s′ ps wl wr r = ⊥-elim (nv⊑var p a)
  conS d S (∀⊑ {B = ‵ ι} a z p) h s s′ ps wl wr r = ⊥-elim (⊑ι-closed p z)
  conS d S (∀⊑ {B = B₁ ⇒ B₂} a z p) {w} {m = m} {σt = σt} h s s′ ps {k}
      wl wr r =
    ℰ-value d k (∀⊑ a z p) w (wl CT.《 CT.all 》)
      (conM-fun (rconv m σt) s′ wr)
      (to (𝒱-∀⊑⇒ d k a z p w)
        (OnlyS.conV S d p rconv (λ ρL ρR m′ σ → rconv-↑ ρL ρR m′ σ)
          (λ m′ σ → rconv-only m′ σ) (revS d (exts-onlyˢ S) p)
          (conS d (exts-onlyˢ S) p) w h s s′ ps wl wr
          (from (𝒱-∀⊑⇒ d k (substNonVar _ a) (subst-∈ᵗ z var-∈)
            (substᵖ (exts-onlyˢ S) p) w) r)))
  conS d S (∀⊑ {B = `∀ B₁} a z p) {w} {m = m} {σt = σt} h s s′ ps {k}
      wl wr r =
    ℰ-value d k (∀⊑ a z p) w (wl CT.《 CT.all 》)
      (conM-all (rconv m σt) s′ wr)
      (to (𝒱-∀⊑∀ d k a z p w)
        (OnlyS.conV S d p rconv (λ ρL ρR m′ σ → rconv-↑ ρL ρR m′ σ)
          (λ m′ σ → rconv-only m′ σ) (revS d (exts-onlyˢ S) p)
          (conS d (exts-onlyˢ S) p) w h s s′ ps wl wr
          (from (𝒱-∀⊑∀ d k (substNonVar _ a) (subst-∈ᵗ z var-∈)
            (substᵖ (exts-onlyˢ S) p) w) r)))
  conS d S (∀⊑★ p) = conSC★ d S (∀⊑★ p)
  conS d S (∀⊑ᴸ y a z p) = ⊥-elim (rv-noRv y)
  conS d S bot-elim h s s′ ps {k} wl wr r = ⊥-elim (𝒱-bot d k _ r)
  conS d S bot⊑★ = conSC★ d S bot⊑★
