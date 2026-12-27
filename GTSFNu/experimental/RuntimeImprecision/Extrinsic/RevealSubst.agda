module experimental.RuntimeImprecision.Extrinsic.RevealSubst where

-- File Charter:
--   * The reveal with a substitution target, and the conceal back: if a
--     conversion works at every variable (`Good`), it works at every
--     derivation p, from p to `substᵖ S p` (`revS`).
--   * Example: at `X⊑Y`, with X sealed at α and Y at β, S sends X to the
--     derivation of the contents.  At `X→X ⊑ Y→Y` the reveal takes
--     `λx.x` and `λx.x` at the variable to functions related at the
--     contents' derivation.
--   * Into `★` the right does not convert (`revS★`), apart from an
--     identity step.
--   * `proof.LR.RevealSubst` has the same statement over four modes of
--     conversion, with the seals' entries as hypotheses.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc)
open import Data.Product using (_,_)
open import Data.Unit using (⊤; tt)
import Data.List
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans;
  cong; subst)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; subst-∈ᵗ)
open import TyStore using () renaming (_∋_⦂_ to _∋Σ_⦂_)
open import Coercion
open import CastTerms using (Value; `_; ƛ_; Λ_; _•; $; _⟨_⟩)
import CastTerms as CT
open import proof.TypeInTermSubst using (renameᵗ-id; renameᵗ-wk-eq)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst hiding (ρl; ρr)
open import proof.LR.WorldProps using (renameTy-id)
open import proof.LR.Relation using (Dir; _•ˢ_)
open import proof.LR.SubstLemma using (_⇔_; iff; to; from; ⇔-trans; substᵗ-∘;
  injOf-subst)
open import proof.LR.ConvSyntax using (spotᵐ; spot‼; rev; con)
open import proof.LR.ConvBase using (RConv; renRConv)
open import proof.LR.ConvLemma using (RId; RId-ren; RId-new; replaceRC;
  replaceRC-ren; replaceRC-new; replace-substᵗ; renRConv-wk; renRConv-id;
  sucRC)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import proof.TypeSafety.Preservation using (conceal-valid; reveal-valid)
open import experimental.RuntimeImprecision.Extrinsic.Clauses using (Agrees;
  agrees; at)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (mvXY;
  mvX★)
open import experimental.RuntimeImprecision.Extrinsic.SubstLemma using (
  RenI-wkPair; RenI-wkOnly; RenI-wkDead; 𝒱-ren; 𝒱-substR)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (_↑ˢ_;
  coh-ty; un-ι)
open import experimental.RuntimeImprecision.Extrinsic.Reveal

private
  variable
    Δ Δ′ Δ₂ Δ₂′ Θ Θ′ : TyCtx

------------------------------------------------------------------------
-- Conversions that do nothing
------------------------------------------------------------------------

-- the conversion rc takes at most an identity step at T, in every future
Idle : RConv Θ → Ty Θ → Set
Idle {Θ} rc T = ∀ b {Θ′} (ρ : Θ ↪ᵗ Θ′) s {V} → Value V
  → cvM b (renRConv ρ rc) s (renameᵗ (toRenameᵗ ρ) T) V ⤳ V

idleVar : ∀ (rc : RConv Θ) {T} → RId rc T → Idle rc T
idleVar rc i b ρ s v = cvId b (renRConv ρ rc) s (RId-ren ρ rc i) v

idle★ : ∀ (rc : RConv Θ) → Idle rc ★
idle★ rc b ρ s v = cv★ b (renRConv ρ rc) s v

idleι : ∀ (rc : RConv Θ) {ι} → Idle rc (‵ ι)
idleι rc b ρ s v = cvι b (renRConv ρ rc) s v

module _ {d : Dir} {w : World} {lc : RConv (ΔL w)} {rc : RConv (storeR w)}
    {T T′} where

  bothId : ∀ {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′}
      {A₁ B₁ A₂ B₂} {p : Φ₁ ⊢ A₁ ⊑ B₁} {r : Φ₂ ⊢ A₂ ⊑ B₂} {δs δt}
    → Idle lc T → Idle rc T′ → Agrees d w p δs r δt
    → Both d w lc rc T T′ p δs r δt
  bothId il ir h = both
    (goes λ e k sl sr vl vr a →
      lands (il rv (ρL e) sl vl) (ir rv (ρS e) sr vr) vl vr (to (at h k e) a))
    (goes λ e k sl sr vl vr a →
      lands (il cv (ρL e) sl vl) (ir cv (ρS e) sr vr) vl vr
        (from (at h k e) a))

  -- derivations that relate the same values
  Both-⇔ : ∀ {Δ₁ Δ₁′ Δ₂ Δ₂′ Δ₃ Δ₃′ Δ₄ Δ₄′} {Φ₁ : Corr Δ₁ Δ₁′}
      {Φ₂ : Corr Δ₂ Δ₂′} {Φ₃ : Corr Δ₃ Δ₃′} {Φ₄ : Corr Δ₄ Δ₄′}
      {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄} {p : Φ₁ ⊢ A₁ ⊑ B₁} {r : Φ₂ ⊢ A₂ ⊑ B₂}
      {p′ : Φ₃ ⊢ A₃ ⊑ B₃} {r′ : Φ₄ ⊢ A₄ ⊑ B₄} {δs δt δs′ δt′}
    → Agrees d w p δs p′ δs′ → Agrees d w r δt r′ δt′
    → Both d w lc rc T T′ p δs r δt → Both d w lc rc T T′ p′ δs′ r′ δt′
  Both-⇔ hp hr h = both
    (goes λ e k sl sr vl vr a → move hr e (go (reveal h) e k sl sr vl vr
      (from (at hp k e) a)))
    (goes λ e k sl sr vl vr a → move hp e (go (conceal h) e k sl sr vl vr
      (from (at hr k e) a)))
    where
    move : ∀ {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′}
        {A₁ B₁ A₂ B₂} {p : Φ₁ ⊢ A₁ ⊑ B₁} {r : Φ₂ ⊢ A₂ ⊑ B₂} {δs δt}
      → Agrees d w p δs r δt → ∀ {w′} (e : w′ ⊒ w) {k Ml Mr}
      → Lands d k p w′ (δs ↑ᴵ e) Ml Mr → Lands d k r w′ (δt ↑ᴵ e) Ml Mr
    move h e {k} (lands sl sr vl vr a) = lands sl sr vl vr (to (at h k e) a)

-- into `★`, a right conversion adds an identity step
into★ : ∀ {d w lc rc T} {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
    {Φ₂ : Corr Δ₂ Δ₂′} {A₁ B₁ A₂ B₂} {p : Φ₁ ⊢ A₁ ⊑ B₁} {r : Φ₂ ⊢ A₂ ⊑ B₂}
    {δs δt}
  → Both d w lc nothing T ★ p δs r δt → Both d w lc rc T ★ p δs r δt
into★ {d} {rc = rc} h = both
  (goes λ e k sl sr vl vr a →
    late (cv★ rv (renRConv (ρS e) rc) sr vr) vr
      (go (reveal h) e k sl tt vl vr a))
  (goes λ e k sl sr vl vr a →
    late (cv★ cv (renRConv (ρS e) rc) sr vr) vr
      (go (conceal h) e k sl tt vl vr a))
  where
  late : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} {p : Φ ⊢ A ⊑ A′} {k w δ Ml Mr Vr}
    → Mr ⤳ Vr → Value Vr → Lands d k p w δ Ml Vr → Lands d k p w δ Ml Mr
  late s v (lands sl none vl vr a) = lands sl s vl vr a
  late s v (lands sl (one s′) vl vr a) = ⊥-elim (value-no-step v s′)

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

RCΣ : (w : World) → RConv (storeR w) → Set
RCΣ w nothing = ⊤
RCΣ w (just (α , R)) = ΣR w ∋Σ α ⦂ R

ιT : (w : World) → Ty (storeR w) → Ty (ΔR w)
ιT w = renameᵗ (toRenameᵗ (ιʷ w))

-- the conversion works at the left-only variables, the right unconverted
record Good★ {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
    (S : PSub Φ Ψ) (d : Dir) (w : World) (lc : RConv (ΔL w))
    (δs : Interp Δ Δ′ (ΔL w) (ΔR w)) (δt : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w))
    : Set₁ where
  field
    onlyV : ∀ {X} (o : Φ ∋ X only)
      → Both d w lc nothing (δl δs X) ★ (X⊑★ o) δs (σo S o) δt

open Good★ public

-- it works at every variable; σs gives the right types in the store
record Good {Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} (S : PSub Φ Ψ)
    (d : Dir) (w : World) (lc : RConv (ΔL w)) (rc : RConv (storeR w))
    (δs : Interp Δ Δ′ (ΔL w) (ΔR w)) (δt : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w))
    (σs : Δ′ ⇒ˢ storeR w) : Set₁ where
  field
    leftO : Good★ S d w lc δs δt
    pairV : ∀ {X Y} (x : Φ ∋ X ↔ Y)
      → Both d w lc rc (δl δs X) (σs Y) (X⊑Y x) δs (σ↔ S x) δt
    srcR : ∀ Y → δr δs Y ≡ ιT w (σs Y)
    tgtR : ∀ Y → substᵗ (δr δt) (σr S Y) ≡ ιT w (replaceRC rc (σs Y))
    rcΣ : RCΣ w rc

open Good public

module _ {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {d : Dir}
    {w w′ : World} {lc δs δt} (e : w′ ⊒ w) where

  Good★-↑ : Good★ S d w lc δs δt
    → Good★ S d w′ (renRConv (ρL e) lc) (δs ↑ᴵ e) (δt ↑ᴵ e)
  onlyV (Good★-↑ h) {X} o =
    Both-≡ refl refl (sym (δl-ren (ρL e) (ρR e) δs X)) refl refl refl
      (Both-↑ e (onlyV h o))

  Good-↑ : ∀ {rc σs} → Good S d w lc rc δs δt σs
    → Good S d w′ (renRConv (ρL e) lc) (renRConv (ρS e) rc) (δs ↑ᴵ e)
        (δt ↑ᴵ e) (σs ↑ˢ e)
  leftO (Good-↑ h) = Good★-↑ (leftO h)
  pairV (Good-↑ h) {X} x =
    Both-≡ refl refl (sym (δl-ren (ρL e) (ρR e) δs X)) refl refl refl
      (Both-↑ e (pairV h x))
  srcR (Good-↑ {σs = σs} h) Y =
    trans (δr-ren (ρL e) (ρR e) δs Y)
      (trans (cong (renameᵗ (toRenameᵗ (ρR e))) (srcR h Y)) (coh-ty e (σs Y)))
  tgtR (Good-↑ {rc} {σs} h) Y =
    trans (sym (ren-rights (ρR e) (rights δt) (σr S Y)))
      (trans (cong (renameᵗ (toRenameᵗ (ρR e))) (tgtR h Y))
        (trans (coh-ty e (replaceRC rc (σs Y)))
          (cong (ιT w′) (sym (replaceRC-ren (ρS e) rc (σs Y))))))
  rcΣ (Good-↑ {nothing} h) = tt
  rcΣ (Good-↑ {just c} h) = ΣR⊒ e (rcΣ h)

------------------------------------------------------------------------
-- The converted right terms are typed
------------------------------------------------------------------------

module _ {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {d : Dir}
    {w : World} {lc rc δs δt σs} (h : Good S d w lc rc δs δt σs) where

  srcT : ∀ B → substᵗ (δr δs) B ≡ ιT w (substᵗ σs B)
  srcT B = trans (substᵗ-cong B (srcR h)) (sym (renameᵗ-subst _ σs B))

  tgtT : ∀ B → substᵗ (δr δt) (substᵗ (σr S) B)
    ≡ ιT w (replaceRC rc (substᵗ σs B))
  tgtT B =
    trans (substᵗ-∘ (δr δt) (σr S) B)
      (trans (substᵗ-cong B (tgtR h))
        (trans (sym (renameᵗ-subst _ _ B)) (cong (ιT w) (sym (rep rc)))))
    where
    rep : ∀ rc → replaceRC rc (substᵗ σs B)
      ≡ substᵗ (λ Y → replaceRC rc (σs Y)) B
    rep nothing = refl
    rep (just (α , R)) = replace-substᵗ α R σs _ B (λ Y → refl)

  revealᵀ : ∀ B s {V} → Typedᴿ w (substᵗ (δr δs) B) V
    → Typedᴿ w (substᵗ (δr δt) (substᵗ (σr S) B))
        (cvM rv rc s (substᵗ σs B) V)
  revealᵀ B s t = typedᴿ _ (tgtT B) (conv rc s (rcΣ h) (un-ι (srcT B) t))
    where
    conv : ∀ rc s {U V} → RCΣ w rc
      → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ U
      → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ cvM rv rc s U V
          ⦂ replaceRC rc U
    conv nothing s i t = t
    conv (just (α , R)) s {U} i t = CT.⊢⟨⟩ t (rev s R U)
      (reveal-valid {μ = spotᵐ s} U ⦃ spot‼ s ⦄ i)

  concealᵀ : ∀ B s {V} → Typedᴿ w (substᵗ (δr δt) (substᵗ (σr S) B)) V
    → Typedᴿ w (substᵗ (δr δs) B) (cvM cv rc s (substᵗ σs B) V)
  concealᵀ B s t = typedᴿ _ (srcT B) (conv rc s (rcΣ h) (un-ι (tgtT B) t))
    where
    conv : ∀ rc s {U V} → RCΣ w rc
      → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ V ⦂ replaceRC rc U
      → CT.⟨ storeR w , ΣR w , Data.List.[] ⟩ CT.⊢ cvM cv rc s U V ⦂ U
    conv nothing s i t = t
    conv (just (α , R)) s {U} i t = CT.⊢⟨⟩ t (con s R U)
      (conceal-valid {μ = spotᵐ s} U ⦃ spot‼ s ⦄ i)

------------------------------------------------------------------------
-- The hypotheses under a binder
------------------------------------------------------------------------

-- weakened derivations relate the same values
module _ {Ψ : Corr Δ Δ′} {d : Dir} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {l : Entry (ΔL w) (ΔR w)} where

  wkPair : ∀ {B C D} (p : Ψ ⊢ C ⊑ D)
    → Agrees d w p δ (renᵖ wk-pairᴿ p) (extPairI l B δ)
  wkPair p = agrees λ m e →
    𝒱-ren d m wk-pairᴿ p _ (RenI-wkPair (ρL e) (ρR e))

  wkOnly : ∀ {C D} (p : Ψ ⊢ C ⊑ D)
    → Agrees d w p δ (renᵖ wk-onlyᴿ p) (extOnlyI l δ)
  wkOnly p = agrees λ m e →
    𝒱-ren d m wk-onlyᴿ p _ (RenI-wkOnly (ρL e) (ρR e))

  wkOnlyᵖ : ∀ {C D} (p : Ψ ⊢ C ⊑ D)
    → Agrees d w p δ (wk-onlyᵖ p) (extOnlyI l δ)
  wkOnlyᵖ p = agrees λ m e → ⇔-trans (at (wkOnly p) m e)
    (𝒱-substR d m (renameᵗ-id _) (renᵖ wk-onlyᴿ p) _)

  wkDead : ∀ {C D} (p : Ψ ⊢ C ⊑ D)
    → Agrees d w p δ (renᵖ wk-deadᴿ p) (extOnlyI l δ)
  wkDead p = agrees λ m e →
    𝒱-ren d m wk-deadᴿ p _ (RenI-wkDead (ρL e) (ρR e))

  wkDeadᵖ : ∀ {C D} (p : Ψ ⊢ C ⊑ D)
    → Agrees d w p δ (wk-deadᵖ p) (extOnlyI l δ)
  wkDeadᵖ p = agrees λ m e → ⇔-trans (at (wkDead p) m e)
    (𝒱-substR d m (renameᵗ-id _) (renᵖ wk-deadᴿ p) _)

module _ {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} {S : PSub Φ Ψ} {d : Dir}
    {w : World} {lc : RConv (ΔL w)} {δs δt} {l : Entry (ΔL w) (ΔR w)} where

  Good★-pair : ∀ {B} → Good★ S d w lc δs δt
    → Good★ (exts-pairˢ S) d w lc (extPairI l B δs) (extPairI l B δt)
  onlyV (Good★-pair h) (only-pair o) =
    Both-⇔ (wkPair (X⊑★ o)) (wkPair (σo S o)) (onlyV h o)

  Good★-only : RId lc (＇ name l) → Good★ S d w lc δs δt
    → Good★ (exts-onlyˢ S) d w lc (extOnlyI l δs) (extOnlyI l δt)
  onlyV (Good★-only i h) only-here =
    bothId (idleVar lc i) (idle★ nothing) (agrees λ m e {V} {V′} →
      iff (mvX★ d m _ only-here only-here _ _ V V′ refl)
          (mvX★ d m _ only-here only-here _ _ V V′ refl))
  onlyV (Good★-only i h) (only-only o) =
    Both-⇔ (wkOnly (X⊑★ o)) (wkOnlyᵖ (σo S o)) (onlyV h o)

  Good★-dead : Good★ S d w lc δs δt
    → Good★ (exts-deadˢ S) d w lc (extOnlyI l δs) (extOnlyI l δt)
  onlyV (Good★-dead h) (only-dead o) =
    Both-⇔ (wkDead (X⊑★ o)) (wkDeadᵖ (σo S o)) (onlyV h o)

  -- T is the new right variable's type in the store
  Good-pair : ∀ {rc σs T} → RId lc (＇ name l) → RId rc T
    → replaceRC rc T ≡ T → Good S d w lc rc δs δt σs
    → Good (exts-pairˢ S) d w lc rc (extPairI l (ιT w T) δs)
        (extPairI l (ιT w T) δt) (T •ˢ σs)
  leftO (Good-pair i i′ eq h) = Good★-pair (leftO h)
  pairV (Good-pair {rc} i i′ eq h) ↔-here =
    bothId (idleVar lc i) (idleVar rc i′) (agrees λ m e {V} {V′} →
      iff (mvXY d m _ ↔-here ↔-here _ _ V V′ refl)
          (mvXY d m _ ↔-here ↔-here _ _ V V′ refl))
  pairV (Good-pair i i′ eq h) (↔-pair x) =
    Both-⇔ (wkPair (X⊑Y x)) (wkPair (σ↔ S x)) (pairV h x)
  srcR (Good-pair i i′ eq h) zero = refl
  srcR (Good-pair i i′ eq h) (suc Y) = srcR h Y
  tgtR (Good-pair i i′ eq h) zero = cong (ιT w) (sym eq)
  tgtR (Good-pair i i′ eq h) (suc Y) =
    trans (substᵗ-rename _ suc (σr S Y)) (tgtR h Y)
  rcΣ (Good-pair i i′ eq h) = rcΣ h

  Good-only : ∀ {rc σs} → RId lc (＇ name l) → Good S d w lc rc δs δt σs
    → Good (exts-onlyˢ S) d w lc rc (extOnlyI l δs) (extOnlyI l δt) σs
  leftO (Good-only i h) = Good★-only i (leftO h)
  pairV (Good-only i h) (↔-only x) =
    Both-⇔ (wkOnly (X⊑Y x)) (wkOnlyᵖ (σ↔ S x)) (pairV h x)
  srcR (Good-only i h) = srcR h
  tgtR (Good-only i h) = tgtR h
  rcΣ (Good-only i h) = rcΣ h

------------------------------------------------------------------------
-- The body's types
------------------------------------------------------------------------

-- the substitution for a body, moved to a future
exts-↑ : ∀ (ρ : Θ ↪ᵗ Θ′) (σ : Δ ⇒ˢ Θ) (σ′ : Δ ⇒ˢ Θ′) A
  → (∀ Z → σ′ Z ≡ renameᵗ (toRenameᵗ ρ) (σ Z))
  → substᵗ (extsᵗ σ′) A ≡ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ σ) A)
exts-↑ ρ σ σ′ A eq =
  trans (substᵗ-cong A pw) (sym (renameᵗ-subst _ (extsᵗ σ) A))
  where
  pw : ∀ Z → extsᵗ σ′ Z ≡ renameᵗ (extᵗ (toRenameᵗ ρ)) (extsᵗ σ Z)
  pw zero = refl
  pw (suc Z) =
    trans (cong ⇑ᵗ (eq Z)) (sym (renameᵗ-shift (toRenameᵗ ρ) (σ Z)))

-- the left types: the bound variable is the new left name; δ goes along
-- e and e′ and then past the new name
bodyᴸ : ∀ {w w₁ w₂ : World} (e : w₁ ⊒ w) (e′ : w₂ ⊒ w₁)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) {Θ₂} (ρ : ΔR w₂ ↪ᵗ Θ₂) A
    (l : Entry (suc (ΔL w₂)) Θ₂) → name l ≡ zero
  → substᵗ (δl (extOnlyI l (renI wk↪ᵗ ρ ((δ ↑ᴵ e) ↑ᴵ e′)))) A
    ≡ renameᵗ (extᵗ (toRenameᵗ (ρL e′)))
        (renameᵗ (extᵗ (toRenameᵗ (ρL e))) (substᵗ (extsᵗ (δl δ)) A))
bodyᴸ e e′ δ ρ A l eq =
  trans (substᵗ-cong A new)
    (trans (exts-↑ (ρL e′) (δl (δ ↑ᴵ e)) _ A
        (δl-ren (ρL e′) (ρR e′) (δ ↑ᴵ e)))
      (cong (renameᵗ _) (exts-↑ (ρL e) (δl δ) _ A (δl-ren (ρL e) (ρR e) δ))))
  where
  new : ∀ Z → _
  new zero = cong ＇_ eq
  new (suc Z) = trans (δl-ren wk↪ᵗ ρ ((δ ↑ᴵ e) ↑ᴵ e′) Z) (renameᵗ-wk-eq _)

------------------------------------------------------------------------
-- The lemma into `★`
------------------------------------------------------------------------

private
  -- the right side of `⇒⊑★` and `∀⊑★`: an injection, its payload mapped
  funStar-map : ∀ {d n Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
      {A B A₂ B₂} {p : Φ ⊢ A ⊑ ★} {q : Φ ⊢ B ⊑ ★} {p₂ : Ψ ⊢ A₂ ⊑ ★}
      {q₂ : Ψ ⊢ B₂ ⊑ ★} {w} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {Vl Vl′ Vr}
    → (∀ {Wr} → Value Wr → funRel d n p q w δ Vl Wr
         → funRel d n p₂ q₂ w δ₂ Vl′ Wr)
    → Value Vr → funStar d n p q w δ Vl Vr → funStar d n p₂ q₂ w δ₂ Vl′ Vr
  funStar-map f (v CT.《 i 》) (inj , r) = inj , f v r
  funStar-map f (CT.ƛ N) ()
  funStar-map f (CT.Λ v) ()
  funStar-map f (CT.$ k) ()

  allDeadStar-map : ∀ {d n Δ Δ′ Δ₂ Δ₂′} {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′}
      {A A₂} {p : dead Φ ⊢ A ⊑ ★} {p₂ : dead Ψ ⊢ A₂ ⊑ ★}
      {w} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {Vl Vl′ Vr}
    → (∀ {Wr} → allDead d n p w δ Vl Wr → allDead d n p₂ w δ₂ Vl′ Wr)
    → Value Vr → allDeadStar d n p w δ Vl Vr
    → allDeadStar d n p₂ w δ₂ Vl′ Vr
  allDeadStar-map f (v CT.《 i 》) (inj , r) = inj , f r
  allDeadStar-map f (CT.ƛ N) ()
  allDeadStar-map f (CT.Λ v) ()
  allDeadStar-map f (CT.$ k) ()

revS★ : ∀ d {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} (S : PSub Φ Ψ) {A}
    (p : Φ ⊢ A ⊑ ★) {w lc δs δt} → Good★ S d w lc δs δt
  → Both d w lc nothing (substᵗ (δl δs) A) ★ p δs (substᵖ S p) δt
revS★ d S ★⊑★ {lc = lc} h =
  bothId (idle★ lc) (idle★ nothing) (agrees λ m e → iff (λ r → r) (λ r → r))
revS★ d S ι⊑★ {lc = lc} h =
  bothId (idleι lc) (idle★ nothing) (agrees λ m e → iff (λ r → r) (λ r → r))
revS★ d S (X⊑★ o) h = onlyV h o
revS★ d S (⇒⊑★ p q) {lc = lc} h = both
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal⇒ rv _ sl vl) vr
      (funStar-map (λ v → funG rv p q _ _ (Goesᴷ-↑ e (conceal hp))
        (λ e s t → t) (Goesᴷ-↑ e (reveal hq)) k sl tt vl v) vr r))
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal⇒ cv _ sl vl) vr
      (funStar-map (λ v → funG cv _ _ p q (Goesᴷ-↑ e (reveal hp))
        (λ e s t → t) (Goesᴷ-↑ e (conceal hq)) k sl tt vl v) vr r))
  where
  hp = revS★ d S p h
  hq = revS★ d S q h
revS★ d S (∀⊑★ {A} p) {w} {lc} {δs} {δt} h = both
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal∀ rv _ sl vl) vr
      (allDeadStar-map (deadG rv {rc = nothing} p (substᵖ (exts-deadˢ S) p)
        (λ e′ np t → reveal (body e e′ np t)) k sl vl) vr r))
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal∀ cv _ sl vl) vr
      (allDeadStar-map (deadG cv {rc = nothing} (substᵖ (exts-deadˢ S) p) p
        (λ e′ np t → conceal (body e e′ np t)) k sl vl) vr r))
  where
  body : ∀ {w₁ w₂} (e : w₁ ⊒ w) (e′ : w₂ ⊒ w₁) (np : NewPair w₂) t
    → Both d (pairW w₂ np t) (sucRC (renRConv (ρL e′) (renRConv (ρL e) lc)))
        nothing
        (renameᵗ (extᵗ (toRenameᵗ (ρL e′)))
          (renameᵗ (extᵗ (toRenameᵗ (ρL e))) (substᵗ (extsᵗ (δl δs)) A))) ★
        p (extOnlyI (entryᴺ np) (((δs ↑ᴵ e) ↑ᴵ e′) ↑ᴾ np))
        (substᵖ (exts-deadˢ S) p)
        (extOnlyI (entryᴺ np) (((δt ↑ᴵ e) ↑ᴵ e′) ↑ᴾ np))
  body e e′ np t =
    Both-≡ (renRConv-wk _) refl (bodyᴸ e e′ δs (ρᴺ np) A (entryᴺ np) refl)
      refl refl refl
      (revS★ d (exts-deadˢ S) p
        (Good★-dead {l = entryᴺ np}
          (Good★-↑ (pairW⊒ _ np t) (Good★-↑ e′ (Good★-↑ e h)))))
revS★ d S (∀⊑ {A} a z p) {w} {lc} {δs} {δt} h = both
  (goes λ e k sl sr {Vl} {Vr} vl vr (i , r) →
    lands none none (cvVal∀ rv _ sl vl) vr
      (to (injOf-subst (exts-onlyˢ S) a p {V = Vr}) i ,
       onlyG rv {T′ = ★} a z (substNonVar _ a) (subst-∈ᵗ z var-∈) p _
         (λ e′ no t → reveal (body e e′ no t)) k sl tt vl r))
  (goes λ e k sl sr {Vl} {Vr} vl vr (i , r) →
    lands none none (cvVal∀ cv _ sl vl) vr
      (from (injOf-subst (exts-onlyˢ S) a p {V = Vr}) i ,
       onlyG cv {T′ = ★} (substNonVar _ a) (subst-∈ᵗ z var-∈) a z _ p
         (λ e′ no t → conceal (body e e′ no t)) k sl tt vl r))
  where
  body : ∀ {w₁ w₂} (e : w₁ ⊒ w) (e′ : w₂ ⊒ w₁) (no : NewOnly w₂) t
    → Both d (leftW w₂ t) (sucRC (renRConv (ρL e′) (renRConv (ρL e) lc)))
        nothing
        (renameᵗ (extᵗ (toRenameᵗ (ρL e′)))
          (renameᵗ (extᵗ (toRenameᵗ (ρL e))) (substᵗ (extsᵗ (δl δs)) A))) ★
        p (extOnlyI (entryᴼ no) (((δs ↑ᴵ e) ↑ᴵ e′) ↑ᴼ no))
        (substᵖ (exts-onlyˢ S) p)
        (extOnlyI (entryᴼ no) (((δt ↑ᴵ e) ↑ᴵ e′) ↑ᴼ no))
  body e e′ no t =
    Both-≡ (renRConv-wk _) refl (bodyᴸ e e′ δs id↪ᵗ A (entryᴼ no) refl)
      refl refl refl
      (revS★ d (exts-onlyˢ S) p
        (Good★-only {l = entryᴼ no} (RId-new _)
          (Good★-↑ (leftW⊒ _ t) (Good★-↑ e′ (Good★-↑ e h)))))
revS★ d S (∀⊑ᴸ y a z p) h = ⊥-elim (∀⊑ᴸ★⊥ z p)
revS★ d S bot⊑★ h =
  both (goes λ e k sl sr vl vr ()) (goes λ e k sl sr vl vr ())

------------------------------------------------------------------------
-- The lemma
------------------------------------------------------------------------

-- the right types under a pair binder, as `bodyᴸ`
bodyᴿ : ∀ {w w₁ w₂ : World} (e : w₁ ⊒ w) (e′ : w₂ ⊒ w₁)
    (σ : Δ′ ⇒ˢ storeR w) B
  → substᵗ ((＇ zero) •ˢ (λ Y → renameᵗ (toRenameᵗ wk↪ᵗ) (((σ ↑ˢ e) ↑ˢ e′) Y)))
      B
    ≡ renameᵗ (extᵗ (toRenameᵗ (ρS e′)))
        (renameᵗ (extᵗ (toRenameᵗ (ρS e))) (substᵗ (extsᵗ σ) B))
bodyᴿ e e′ σ B =
  trans (substᵗ-cong B new)
    (trans (exts-↑ (ρS e′) (σ ↑ˢ e) _ B (λ _ → refl))
      (cong (renameᵗ _) (exts-↑ (ρS e) σ _ B (λ _ → refl))))
  where
  new : ∀ Z → _
  new zero = refl
  new (suc Z) = renameᵗ-wk-eq _

revS : ∀ d {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} ⦃ _ : NoRv Φ ⦄ (S : PSub Φ Ψ)
    {A B} (p : Φ ⊢ A ⊑ B) {w lc rc δs δt σs}
  → Good S d w lc rc δs δt σs
  → Both d w lc rc (substᵗ (δl δs) A) (substᵗ σs B) p δs (substᵖ S p) δt

private
  -- a type below a base type is closed
  ⊑ι-closed : ∀ {Φ : Corr Δ Δ′} {A ι} → Φ ⊢ A ⊑ ‵ ι → ∀ {X} → X ∈ᵗ A → ⊥
  ⊑ι-closed ι⊑ι ()
  ⊑ι-closed (∀⊑ a z p) (∈-all x) = ⊑ι-closed p x
  ⊑ι-closed (∀⊑ᴸ y a z p) (∈-all x) = ⊑ι-closed p x

  -- a left-only `∀` into a function or `∀` type
  revO : ∀ d {Φ : Corr Δ Δ′} {Ψ : Corr Δ₂ Δ₂′} ⦃ _ : NoRv Φ ⦄ (S : PSub Φ Ψ)
      {A B} (p : only Φ ⊢ A ⊑ B) {w lc rc δs δt σs}
    → Good S d w lc rc δs δt σs
    → ∀ {w₁ w₂} (e : w₁ ⊒ w) (e′ : w₂ ⊒ w₁) (no : NewOnly w₂) t
    → Both d (leftW w₂ t) (sucRC (renRConv (ρL e′) (renRConv (ρL e) lc)))
        (renRConv (ρS e′) (renRConv (ρS e) rc))
        (renameᵗ (extᵗ (toRenameᵗ (ρL e′)))
          (renameᵗ (extᵗ (toRenameᵗ (ρL e))) (substᵗ (extsᵗ (δl δs)) A)))
        (renameᵗ (toRenameᵗ (ρS e′))
          (renameᵗ (toRenameᵗ (ρS e)) (substᵗ σs B)))
        p (extOnlyI (entryᴼ no) (((δs ↑ᴵ e) ↑ᴵ e′) ↑ᴼ no))
        (substᵖ (exts-onlyˢ S) p)
        (extOnlyI (entryᴼ no) (((δt ↑ᴵ e) ↑ᴵ e′) ↑ᴼ no))
  revO d S {A} {B} p {δs = δs} {σs = σs} h {w₂ = w₂} e e′ no t =
    Both-≡ (renRConv-wk _) (renRConv-id _)
      (bodyᴸ e e′ δs id↪ᵗ A (entryᴼ no) refl) right refl refl
      (revS d (exts-onlyˢ S) p
        (Good-only {l = entryᴼ no} (RId-new _)
          (Good-↑ (leftW⊒ _ t) (Good-↑ e′ (Good-↑ e h)))))
    where
    right : substᵗ (((σs ↑ˢ e) ↑ˢ e′) ↑ˢ leftW⊒ w₂ t) B
      ≡ renameᵗ (toRenameᵗ (ρS e′)) (renameᵗ (toRenameᵗ (ρS e)) (substᵗ σs B))
    right = trans (substᵗ-cong B (λ Y → renameTy-id _))
      (sym (trans (cong (renameᵗ _) (renameᵗ-subst _ σs B))
        (renameᵗ-subst _ (σs ↑ˢ e) B)))

revS d S (X⊑Y x) h = pairV h x
revS d S ι⊑ι {lc = lc} {rc} h =
  bothId (idleι lc) (idleι rc) (agrees λ m e → iff (λ r → r) (λ r → r))
revS d S ★⊑★ h = into★ (revS★ d S ★⊑★ (leftO h))
revS d S ι⊑★ h = into★ (revS★ d S ι⊑★ (leftO h))
revS d S (X⊑★ o) h = into★ (revS★ d S (X⊑★ o) (leftO h))
revS d S (⇒⊑★ p q) h = into★ (revS★ d S (⇒⊑★ p q) (leftO h))
revS d S (∀⊑★ p) h = into★ (revS★ d S (∀⊑★ p) (leftO h))
revS d S bot⊑★ h = into★ (revS★ d S bot⊑★ (leftO h))
revS d S bot-elim h =
  both (goes λ e k sl sr vl vr ()) (goes λ e k sl sr vl vr ())
revS d S (∀⊑ᴸ y a z p) h = ⊥-elim (rv-noRv y)
revS d S (⇒⊑⇒ {A′ = A′} p q) {w} {rc = rc} {σs = σs} h = both
  (goes λ e k sl sr vl vr r →
    lands (none) none (cvVal⇒ rv _ sl vl) (cvVal⇒ rv _ sr vr)
      (funG rv p q _ _ (Goesᴷ-↑ e (conceal hp)) (argᶜ e)
        (Goesᴷ-↑ e (reveal hq)) k sl sr vl vr r))
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal⇒ cv _ sl vl) (cvVal⇒ cv _ sr vr)
      (funG cv _ _ p q (Goesᴷ-↑ e (reveal hp)) (argʳ e)
        (Goesᴷ-↑ e (conceal hq)) k sl sr vl vr r))
  where
  hp = revS d S p h
  hq = revS d S q h
  ty : ∀ {w₁ w₂} (e : w₁ ⊒ w) (e′ : w₂ ⊒ w₁)
    → substᵗ ((σs ↑ˢ e) ↑ˢ e′) A′
      ≡ renameᵗ (toRenameᵗ (ρS e′)) (renameᵗ (toRenameᵗ (ρS e)) (substᵗ σs A′))
  ty e e′ = sym (trans (cong (renameᵗ _) (renameᵗ-subst _ σs A′))
    (renameᵗ-subst _ (σs ↑ˢ e) A′))
  argᶜ : ∀ {w₁} (e : w₁ ⊒ w) {w₂} (e′ : w₂ ⊒ w₁) s {V} → _
  argᶜ e e′ s {V} t =
    subst (λ T → Typedᴿ _ _ (cvM cv (renRConv (ρS e′) (renRConv (ρS e) rc)) s
        T V)) (ty e e′) (concealᵀ (Good-↑ e′ (Good-↑ e h)) A′ s t)
  argʳ : ∀ {w₁} (e : w₁ ⊒ w) {w₂} (e′ : w₂ ⊒ w₁) s {V} → _
  argʳ e e′ s {V} t =
    subst (λ T → Typedᴿ _ _ (cvM rv (renRConv (ρS e′) (renRConv (ρS e) rc)) s
        T V)) (ty e e′) (revealᵀ (Good-↑ e′ (Good-↑ e h)) A′ s t)
revS d S (∀⊑∀ {A} {B} p) {w} {lc} {rc} {δs} {δt} {σs} h = both
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal∀ rv _ sl vl) (cvVal∀ rv _ sr vr)
      (pairG rv p (substᵖ (exts-pairˢ S) p)
        (λ e′ np t → reveal (body e e′ np t)) k sl sr vl vr r))
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal∀ cv _ sl vl) (cvVal∀ cv _ sr vr)
      (pairG cv (substᵖ (exts-pairˢ S) p) p
        (λ e′ np t → conceal (body e e′ np t)) k sl sr vl vr r))
  where
  body : ∀ {w₁ w₂} (e : w₁ ⊒ w) (e′ : w₂ ⊒ w₁) (np : NewPair w₂) t
    → Both d (pairW w₂ np t) (sucRC (renRConv (ρL e′) (renRConv (ρL e) lc)))
        (sucRC (renRConv (ρS e′) (renRConv (ρS e) rc)))
        (renameᵗ (extᵗ (toRenameᵗ (ρL e′)))
          (renameᵗ (extᵗ (toRenameᵗ (ρL e))) (substᵗ (extsᵗ (δl δs)) A)))
        (renameᵗ (extᵗ (toRenameᵗ (ρS e′)))
          (renameᵗ (extᵗ (toRenameᵗ (ρS e))) (substᵗ (extsᵗ σs) B)))
        p (extPairI (entryᴺ np) (＇ βᴺ np) (((δs ↑ᴵ e) ↑ᴵ e′) ↑ᴾ np))
        (substᵖ (exts-pairˢ S) p)
        (extPairI (entryᴺ np) (＇ βᴺ np) (((δt ↑ᴵ e) ↑ᴵ e′) ↑ᴾ np))
  body e e′ np t =
    Both-≡ (renRConv-wk _) (renRConv-wk _)
      (bodyᴸ e e′ δs (ρᴺ np) A (entryᴺ np) refl) (bodyᴿ e e′ σs B) refl refl
      (revS d (exts-pairˢ S) p
        (Good-pair {l = entryᴺ np} {T = ＇ zero} (RId-new _) (RId-new _)
          (replaceRC-new (renRConv (ρS e′) (renRConv (ρS e) rc)))
          (Good-↑ (pairW⊒ _ np t) (Good-↑ e′ (Good-↑ e h)))))
revS d S (∀⊑ {B = ★} a z p) h = into★ (revS★ d S (∀⊑ a z p) (leftO h))
revS d S (∀⊑ {B = ＇ Y} a z p) h = ⊥-elim (∀⊑-var⊥ a z p)
revS d S (∀⊑ {B = ‵ ι} a z p) h = ⊥-elim (⊑ι-closed p z)
revS d S (∀⊑ {B = B₁ ⇒ B₂} a z p) h = both
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal∀ rv _ sl vl) (cvVal⇒ rv _ sr vr)
      (onlyG rv a z (substNonVar _ a) (subst-∈ᵗ z var-∈) p _
         (λ e′ no t → reveal (revO d S p h e e′ no t)) k sl sr vl r))
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal∀ cv _ sl vl) (cvVal⇒ cv _ sr vr)
      (onlyG cv (substNonVar _ a) (subst-∈ᵗ z var-∈) a z _ p
         (λ e′ no t → conceal (revO d S p h e e′ no t)) k sl sr vl r))
revS d S (∀⊑ {B = `∀ B} a z p) h = both
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal∀ rv _ sl vl) (cvVal∀ rv _ sr vr)
      (onlyG rv a z (substNonVar _ a) (subst-∈ᵗ z var-∈) p _
         (λ e′ no t → reveal (revO d S p h e e′ no t)) k sl sr vl r))
  (goes λ e k sl sr vl vr r →
    lands none none (cvVal∀ cv _ sl vl) (cvVal∀ cv _ sr vr)
      (onlyG cv (substNonVar _ a) (subst-∈ᵗ z var-∈) a z _ p
         (λ e′ no t → conceal (revO d S p h e e′ no t)) k sl sr vl r))
