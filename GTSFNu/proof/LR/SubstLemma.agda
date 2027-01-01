module proof.LR.SubstLemma where

-- File Charter:
--   * The substitution lemma for the value relation (notes/logrel-dgg.md,
--     Section 6.9, item 4): relating at `p : A ⊑ B` under an
--     interpretation whose leaves read as the substitutes is relating at
--     the substituted derivation.
--   * First a renaming lemma: the value relation at a renamed derivation,
--     under an interpretation that agrees along the renaming, is the
--     value relation at the original.  The substitution lemma needs it
--     for the weakenings under binders.
--   * Then the substitution lemma for a substitution of derivations
--     (`proof.LR.PrecisionSubst`): the interpretations agree on the
--     types and at every variable, where the entry of the first is the
--     value relation of the second at the substituted derivation.
--   * Both lemmas are by induction on the derivation; each case gives
--     both directions.  In the `∀`
--     clauses the new name's entry is the same on both sides
--     (notes/overview.md, "The type application's reveal"), so the
--     bound variable agrees by reflexivity.

open import Data.Empty using (⊥-elim)
import Data.Fin as Fin
open import Data.Nat using (suc; zero)
open import Data.Product using (_,_; Σ-syntax; _×_)
import Data.Vec as Vec
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl;
  subst; sym; trans)
open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; subst-∈ᵗ)
open import proof.Consistency using (rename-occursᶜ)
open import proof.TypeInTermSubst using (renameᵗ-id)
open import CastTerms using (Term; `_)
open import proof.LR.Precision
open import proof.LR.Relation
open import proof.LR.InterpProps using (entry-≡; leaf≡; 𝒱-resp; SealedAt; 𝒱-XY;
  𝒱-X★)
open import proof.LR.PrecisionSubst
open import proof.LR.Iff using (_⇔_; from; iff; to; ×-⇔; ⇔-id; ⇔-sym; ⇔-trans)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses

private
  variable
    Δ Δ′ Δ₁ Δ₁′ Δ₂ Δ₂′ ΘL ΘR : TyCtx


------------------------------------------------------------------------
-- Types
------------------------------------------------------------------------

substᵗ-∘ : ∀ {Δ₁ Δ₂ Δ₃} (τ : Δ₂ ⇒ˢ Δ₃) (σ : Δ₁ ⇒ˢ Δ₂) (A : Ty Δ₁)
  → substᵗ τ (substᵗ σ A) ≡ substᵗ (λ X → substᵗ τ (σ X)) A
substᵗ-∘ τ σ (＇ X) = refl
substᵗ-∘ τ σ (‵ ι) = refl
substᵗ-∘ τ σ ★ = refl
substᵗ-∘ τ σ (A ⇒ B)
  rewrite substᵗ-∘ τ σ A | substᵗ-∘ τ σ B = refl
substᵗ-∘ τ σ (`∀ A) = cong `∀
  (trans (substᵗ-∘ (extsᵗ τ) (extsᵗ σ) A) (substᵗ-cong A exts-comp))
  where
  exts-comp : ∀ X
    → substᵗ (extsᵗ τ) (extsᵗ σ X) ≡ extsᵗ (λ Y → substᵗ τ (σ Y)) X
  exts-comp Fin.zero = refl
  exts-comp (Fin.suc X) = substᵗ-shift τ (σ X)

-- the ground a left-only `∀`'s body predicts, under renaming
injOf-ren : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′) {A B}
    (p : Ψ ⊢ A ⊑ B) {Θ} {V : Term Θ}
  → injOf p V ⇔ injOf (renᵖ R p) V
injOf-ren R ★⊑★ = ⇔-id
injOf-ren R ι⊑ι = ⇔-id
injOf-ren R (X⊑Y x) = ⇔-id
injOf-ren R (⇒⊑⇒ p q) = ⇔-id
injOf-ren R (∀⊑∀ p) = ⇔-id
injOf-ren R (⇒⊑★ p q) = ⇔-id
injOf-ren R ι⊑★ = ⇔-id
injOf-ren R (X⊑★ x) = ⇔-id
injOf-ren R (∀⊑ a z p) {V = V} = injOf-ren (ext-onlyᴿ R) p {V = V}
injOf-ren R (∀⊑★ p) = ⇔-id
injOf-ren R (∀⊑ᴸ y a z p) = ⇔-id
injOf-ren R bot-elim = ⇔-id
injOf-ren R bot⊑★ = ⇔-id

-- the ground a left-only `∀`'s body predicts, under substitution: a
-- body is not a variable
injOf-subst : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′) {A B}
    → NonVar A → (p : Ψ ⊢ A ⊑ B) → ∀ {Θ} {V : Term Θ}
  → injOf p V ⇔ injOf (substᵖ S p) V
injOf-subst S nv ★⊑★ = ⇔-id
injOf-subst S nv ι⊑ι = ⇔-id
injOf-subst S () (X⊑Y x)
injOf-subst S nv (⇒⊑⇒ p q) = ⇔-id
injOf-subst S nv (∀⊑∀ p) = ⇔-id
injOf-subst S nv (⇒⊑★ p q) = ⇔-id
injOf-subst S nv ι⊑★ = ⇔-id
injOf-subst S () (X⊑★ x)
injOf-subst S nv (∀⊑ a z p) {V = V} = injOf-subst (exts-onlyˢ S) a p {V = V}
injOf-subst S nv (∀⊑★ p) = ⇔-id
injOf-subst {Ψ′ = Ψ′} S nv (∀⊑ᴸ {Y = Y} y a z p) {V = V} =
  injOf-substᴸ {V = V} (σrv S y)
  where
  injOf-substᴸ : ∀ {Θ} {V : Term Θ}
      (t : Σ[ Y′ ∈ _ ] (σr S Y ≡ ＇ Y′ × Ψ′ ∋ Y′ rv))
    → injOf (∀⊑ᴸ y a z p) V ⇔ injOf (substᵖᴸ S t a z p) V
  injOf-substᴸ (Y′ , eq , y′) = ⇔-id
injOf-subst S nv bot-elim = ⇔-id
injOf-subst S nv bot⊑★ = ⇔-id

entry-⇔ : ∀ d n w {l l′ : Entry (ΔL w) (ΔR w)} → l ≡ l′
  → ∀ {Vl Vr} → SealedAt d n w l Vl Vr ⇔ SealedAt d n w l′ Vl Vr
entry-⇔ d n w eq = iff (entry-≡ d n w eq) (entry-≡ d n w (sym eq))

-- entries that agree, read through each side's clause
via : ∀ {P P′ Q Q′ : Set₁} → P ⇔ P′ → Q ⇔ Q′ → P ⇔ Q → P′ ⇔ Q′
via f g h = ⇔-trans (⇔-sym f) (⇔-trans h g)

------------------------------------------------------------------------
-- Derivations moved along an equation of types
------------------------------------------------------------------------

𝒱-substR : ∀ d n {Ψ : Corr Δ Δ′} {A B₁ B₂} (eq : B₁ ≡ B₂)
    (s : Ψ ⊢ A ⊑ B₁) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n s w δ V V′ ⇔ 𝒱 d n (subst (λ C → Ψ ⊢ A ⊑ C) eq s) w δ V V′
𝒱-substR d n refl s w = ⇔-id

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

record RenI {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′)
    (δ₁ : Interp Δ₁ Δ₁′ ΘL ΘR) (δ₂ : Interp Δ₂ Δ₂′ ΘL ΘR) : Set₁ where
  field
    rr≡ : ∀ Y → δr δ₁ Y ≡ δr δ₂ (ρr R Y)
    rleaf : ∀ X → leaf δ₁ X ≡ leaf δ₂ (ρl R X)

open RenI public

-- the right types agree along the renaming
ren-ty : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′) A′
    {δ₁ : Interp Δ₁ Δ₁′ ΘL ΘR} {δ₂ : Interp Δ₂ Δ₂′ ΘL ΘR}
  → RenI R δ₁ δ₂
  → substᵗ (δr δ₂) (renameᵗ (ρr R) A′) ≡ substᵗ (δr δ₁) A′
ren-ty R A′ {δ₂ = δ₂} h =
  trans (substᵗ-rename (δr δ₂) (ρr R) A′)
    (substᵗ-cong A′ (λ Y → sym (rr≡ h Y)))

module _ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} {R : CRen Ψ Ψ′}
    {δ₁ : Interp Δ₁ Δ₁′ ΘL ΘR} {δ₂ : Interp Δ₂ Δ₂′ ΘL ΘR} where

  RenI-transport : ∀ {ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
    → RenI R δ₁ δ₂ → RenI R (renI σL σR δ₁) (renI σL σR δ₂)
  rr≡ (RenI-transport σL σR h) Y =
    trans (δr-ren σL σR δ₁ Y)
      (trans (cong (renameᵗ (toRenameᵗ σR)) (rr≡ h Y))
        (sym (δr-ren σL σR δ₂ (ρr R Y))))
  rleaf (RenI-transport σL σR h) X =
    trans (leaf-ren σL σR δ₁ X)
      (trans (cong (renE σL σR) (rleaf h X))
        (sym (leaf-ren σL σR δ₂ (ρl R X))))

  RenI-extPair : ∀ {T′} {l : Entry ΘL ΘR} → RenI R δ₁ δ₂
    → RenI (ext-pairᴿ R) (extPairI l T′ δ₁) (extPairI l T′ δ₂)
  rr≡ (RenI-extPair h) Fin.zero = refl
  rr≡ (RenI-extPair h) (Fin.suc Y) = rr≡ h Y
  rleaf (RenI-extPair h) Fin.zero = refl
  rleaf (RenI-extPair h) (Fin.suc X) = rleaf h X

  RenI-extOnly : ∀ {l : Entry ΘL ΘR} → RenI R δ₁ δ₂
    → RenI (ext-onlyᴿ R) (extOnlyI l δ₁) (extOnlyI l δ₂)
  rr≡ (RenI-extOnly h) Y = rr≡ h Y
  rleaf (RenI-extOnly h) Fin.zero = refl
  rleaf (RenI-extOnly h) (Fin.suc X) = rleaf h X

  -- a dead variable's interpretation extends on the left only
  RenI-extDead : ∀ {l : Entry ΘL ΘR} → RenI R δ₁ δ₂
    → RenI (ext-deadᴿ R) (extOnlyI l δ₁) (extOnlyI l δ₂)
  rr≡ (RenI-extDead h) Y = rr≡ h Y
  rleaf (RenI-extDead h) Fin.zero = refl
  rleaf (RenI-extDead h) (Fin.suc X) = rleaf h X

  -- a linked variable's interpretation extends on the left only
  RenI-extLink : ∀ {Y} {l : Entry ΘL ΘR} → RenI R δ₁ δ₂
    → RenI (ext-linkᴿ R {Y}) (extOnlyI l δ₁) (extOnlyI l δ₂)
  rr≡ (RenI-extLink h) Y = rr≡ h Y
  rleaf (RenI-extLink h) Fin.zero = refl
  rleaf (RenI-extLink h) (Fin.suc X) = rleaf h X

RenI-↑ : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} {R : CRen Ψ Ψ′}
    {w w′ : World} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → RenI R δ₁ δ₂ → (e : w′ ⊒ w) → RenI R (δ₁ ↑ᴵ e) (δ₂ ↑ᴵ e)
RenI-↑ h e = RenI-transport (ρL e) (ρR e) h

-- the weakenings, after a transport
module _ {Ψ : Corr Δ Δ′} {ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
    {δ : Interp Δ Δ′ ΘL ΘR} where

  RenI-wkPair : ∀ {T′} {l : Entry ΘL ΘR}
    → RenI (wk-pairᴿ {Ψ = Ψ}) (renI σL σR δ)
        (renI σL σR (extPairI l T′ δ))
  rr≡ RenI-wkPair Y = refl
  rleaf RenI-wkPair X = refl

  RenI-wkOnly : ∀ {l : Entry ΘL ΘR}
    → RenI (wk-onlyᴿ {Ψ = Ψ}) (renI σL σR δ)
        (renI σL σR (extOnlyI l δ))
  rr≡ RenI-wkOnly Y = refl
  rleaf RenI-wkOnly X = refl

  RenI-wkDead : ∀ {l : Entry ΘL ΘR}
    → RenI (wk-deadᴿ {Ψ = Ψ}) (renI σL σR δ)
        (renI σL σR (extOnlyI l δ))
  rr≡ RenI-wkDead Y = refl
  rleaf RenI-wkDead X = refl

  RenI-wkLink : ∀ {Y} {l : Entry ΘL ΘR}
    → RenI (wk-linkᴿ {Ψ = Ψ} {Y = Y}) (renI σL σR δ)
        (renI σL σR (extOnlyI l δ))
  rr≡ RenI-wkLink Y = refl
  rleaf RenI-wkLink X = refl

𝒱-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′)
    {A B} (p : Ψ ⊢ A ⊑ B) w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → RenI R δ₁ δ₂
  → ∀ {Vl Vr} → 𝒱 d n p w δ₁ Vl Vr ⇔ 𝒱 d n (renᵖ R p) w δ₂ Vl Vr

private
  agR : ∀ d {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′)
      {A B} (p : Ψ ⊢ A ⊑ B) w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂ → Agrees d w p δ₁ (renᵖ R p) δ₂
  agR d R p w h = agrees λ m e → 𝒱-ren d m R p _ (RenI-↑ h e)

  onlyR : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′)
      {A B} → NonVar A → Fin.zero ∈ᵗ A → (p : only Ψ ⊢ A ⊑ B) → ∀ w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → allOnly d n p w δ₁ Vl Vr
        ⇔ allOnly d n (renᵖ (ext-onlyᴿ R) p) w δ₂ Vl Vr
  onlyR d n R a z p w h =
    allOnly-cong d a z (renameNonVar _ a)
      (rename-occursᶜ (extᵗ (ρl R)) z) λ {w′} e no t →
        agR d (ext-onlyᴿ R) p _
          (RenI-extOnly (RenI-↑ (RenI-↑ h e) (leftW⊒ w′ t)))

𝒱-ren d n R ★⊑★ w h = ⇔-id
𝒱-ren d n R ι⊑ι w h = ⇔-id
𝒱-ren d n R ι⊑★ w h = ⇔-id
𝒱-ren d n R (X⊑Y {X = X} x) w h {Vl} {Vr} =
  via (𝒱-XY d n x w {V = Vl} {Vr}) (𝒱-XY d n _ w) (entry-⇔ d n w (rleaf h X))
𝒱-ren d n R (X⊑★ {X = X} x) w h {Vl} {Vr} =
  via (𝒱-X★ d n x w {V = Vl} {Vr}) (𝒱-X★ d n _ w) (entry-⇔ d n w (rleaf h X))
𝒱-ren d n R (⇒⊑⇒ {A′ = A′} p q) w h =
  funRel-cong d (agR d R p w h) (agR d R q w h)
    (λ e → ren-ty R A′ (RenI-↑ h e))
𝒱-ren d n R (⇒⊑★ p q) w h =
  funStar-cong d (funRel-cong d (agR d R p w h) (agR d R q w h) (λ e → refl))
𝒱-ren d n R (∀⊑∀ p) w h =
  allPair-cong d λ {w′} e np t → agR d (ext-pairᴿ R) p _
    (RenI-extPair (RenI-↑ (RenI-↑ h e) (pairW⊒ w′ np t)))
𝒱-ren d n R (∀⊑★ p) w h =
  allDeadStar-cong d (allDead-cong d λ {w′} e np t → agR d (ext-deadᴿ R) p _
    (RenI-extDead (RenI-↑ (RenI-↑ h e) (pairW⊒ w′ np t))))
𝒱-ren d n R (∀⊑ {B = ★} a z p) w h =
  ×-⇔ (injOf-ren (ext-onlyᴿ R) p) (onlyR d n R a z p w h)
𝒱-ren d n R (∀⊑ {B = ＇ Y} a z p) w h = onlyR d n R a z p w h
𝒱-ren d n R (∀⊑ {B = ‵ ι} a z p) w h = onlyR d n R a z p w h
𝒱-ren d n R (∀⊑ {B = B ⇒ C} a z p) w h = onlyR d n R a z p w h
𝒱-ren d n R (∀⊑ {B = `∀ B} a z p) w h = onlyR d n R a z p w h
𝒱-ren d n R (∀⊑ᴸ {Y = Y} y a z p) w h =
  allLink-cong d a z (renameNonVar _ a) (rename-occursᶜ (extᵗ (ρl R)) z)
    (λ e → rr≡ (RenI-↑ h e) Y)
    λ {w′} e l t → agR d (ext-linkᴿ R) p _
      (RenI-extLink {Y = Y} (RenI-↑ (RenI-↑ h e) (leftW⊒ w′ t)))
𝒱-ren d n R bot-elim w h = iff (λ ()) (λ ())
𝒱-ren d n R bot⊑★ w h = iff (λ ()) (λ ())

------------------------------------------------------------------------
-- Substitution
------------------------------------------------------------------------

record SubI {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′)
    (d : Dir) (w : World)
    (δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)) (δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w))
    : Set₁ where
  field
    sr≡ : ∀ Y → δr δ₁ Y ≡ substᵗ (δr δ₂) (σr S Y)
    sonly : ∀ {X} (x : Ψ ∋ X only) {w′} (e : w′ ⊒ w) {k}
      → ∀ {Vl Vr} → SealedAt d k w′ (leaf (δ₁ ↑ᴵ e) X) Vl Vr
          ⇔ 𝒱 d k (σo S x) w′ (δ₂ ↑ᴵ e) Vl Vr
    spair : ∀ {X Y} (x : Ψ ∋ X ↔ Y) {w′} (e : w′ ⊒ w) {k}
      → ∀ {Vl Vr} → SealedAt d k w′ (leaf (δ₁ ↑ᴵ e) X) Vl Vr
          ⇔ 𝒱 d k (σ↔ S x) w′ (δ₂ ↑ᴵ e) Vl Vr

open SubI public

-- the right types agree along the substitution
subst-ty : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′) A′
    {d w} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → SubI S d w δ₁ δ₂
  → substᵗ (δr δ₂) (substᵗ (σr S) A′) ≡ substᵗ (δr δ₁) A′
subst-ty S A′ {δ₂ = δ₂} h =
  trans (substᵗ-∘ (δr δ₂) (σr S) A′)
    (substᵗ-cong A′ (λ Y → sym (sr≡ h Y)))

module _ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} {S : PSub Ψ Ψ′} {d}
    {w : World} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} where

  SubI-↑ : ∀ {w′} → SubI S d w δ₁ δ₂ → (e : w′ ⊒ w)
    → SubI S d w′ (δ₁ ↑ᴵ e) (δ₂ ↑ᴵ e)
  sr≡ (SubI-↑ h e) Y =
    trans (δr-ren (ρL e) (ρR e) δ₁ Y)
      (trans (cong (renameᵗ (toRenameᵗ (ρR e))) (sr≡ h Y))
        (trans (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ₂) (σr S Y))
          (substᵗ-cong (σr S Y)
            (λ Y′ → sym (δr-ren (ρL e) (ρR e) δ₂ Y′)))))
  sonly (SubI-↑ h e) {X = X} x e′ {k} =
    iff (λ r →
           𝒱-resp d k (σo S x) _ (sym (↑ᴵ-trans δ₂ e′ e))
             (to (sonly h x (⊒-trans e′ e))
               (entry-≡ d k _ (leaf≡ (↑ᴵ-trans δ₁ e′ e) X) r)))
        (λ r →
           entry-≡ d k _ (sym (leaf≡ (↑ᴵ-trans δ₁ e′ e) X))
             (from (sonly h x (⊒-trans e′ e))
               (𝒱-resp d k (σo S x) _ (↑ᴵ-trans δ₂ e′ e) r)))
  spair (SubI-↑ h e) {X = X} x e′ {k} =
    iff (λ r →
           𝒱-resp d k (σ↔ S x) _ (sym (↑ᴵ-trans δ₂ e′ e))
             (to (spair h x (⊒-trans e′ e))
               (entry-≡ d k _ (leaf≡ (↑ᴵ-trans δ₁ e′ e) X) r)))
        (λ r →
           entry-≡ d k _ (sym (leaf≡ (↑ᴵ-trans δ₁ e′ e) X))
             (from (spair h x (⊒-trans e′ e))
               (𝒱-resp d k (σ↔ S x) _ (↑ᴵ-trans δ₂ e′ e) r)))

  SubI-extPair : ∀ {T′} (l : Entry (ΔL w) (ΔR w)) → SubI S d w δ₁ δ₂
    → SubI (exts-pairˢ S) d w (extPairI l T′ δ₁) (extPairI l T′ δ₂)
  sr≡ (SubI-extPair l h) Fin.zero = refl
  sr≡ (SubI-extPair {T′ = T′} l h) (Fin.suc Y) =
    trans (sr≡ h Y) (sym
      (substᵗ-rename (δr (extPairI l T′ δ₂)) Fin.suc (σr S Y)))
  sonly (SubI-extPair l h) (only-pair x) e {k} =
    ⇔-trans (sonly h x e)
      (𝒱-ren d k wk-pairᴿ (σo S x) _ (RenI-wkPair (ρL e) (ρR e)))
  spair (SubI-extPair l h) ↔-here e {k} = 𝒱-XY d k ↔-here _
  spair (SubI-extPair l h) (↔-pair x) e {k} =
    ⇔-trans (spair h x e)
      (𝒱-ren d k wk-pairᴿ (σ↔ S x) _ (RenI-wkPair (ρL e) (ρR e)))

  SubI-extOnly : ∀ (l : Entry (ΔL w) (ΔR w)) → SubI S d w δ₁ δ₂
    → SubI (exts-onlyˢ S) d w (extOnlyI l δ₁) (extOnlyI l δ₂)
  sr≡ (SubI-extOnly l h) Y = sr≡ h Y
  sonly (SubI-extOnly l h) only-here e {k} =
    𝒱-X★ d k only-here _
  sonly (SubI-extOnly l h) (only-only x) e {k} =
    ⇔-trans (sonly h x e)
      (⇔-trans (𝒱-ren d k wk-onlyᴿ (σo S x) _ (RenI-wkOnly (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-onlyᴿ (σo S x)) _))
  spair (SubI-extOnly l h) (↔-only x) e {k} =
    ⇔-trans (spair h x e)
      (⇔-trans (𝒱-ren d k wk-onlyᴿ (σ↔ S x) _ (RenI-wkOnly (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-onlyᴿ (σ↔ S x)) _))

  -- a dead variable's interpretation extends on the left only
  SubI-extDead : ∀ (l : Entry (ΔL w) (ΔR w)) → SubI S d w δ₁ δ₂
    → SubI (exts-deadˢ S) d w (extOnlyI l δ₁) (extOnlyI l δ₂)
  sr≡ (SubI-extDead l h) Y = sr≡ h Y
  sonly (SubI-extDead l h) (only-dead x) e {k} =
    ⇔-trans (sonly h x e)
      (⇔-trans (𝒱-ren d k wk-deadᴿ (σo S x) _ (RenI-wkDead (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-deadᴿ (σo S x)) _))
  spair (SubI-extDead l h) (↔-dead x) e {k} =
    ⇔-trans (spair h x e)
      (⇔-trans (𝒱-ren d k wk-deadᴿ (σ↔ S x) _ (RenI-wkDead (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-deadᴿ (σ↔ S x)) _))

  -- a linked variable's interpretation extends on the left only
  SubI-extLink : ∀ {Y Y′} (eq : σr S Y ≡ ＇ Y′) (l : Entry (ΔL w) (ΔR w))
    → SubI S d w δ₁ δ₂
    → SubI (exts-linkˢ S eq) d w (extOnlyI l δ₁) (extOnlyI l δ₂)
  sr≡ (SubI-extLink eq l h) Y = sr≡ h Y
  sonly (SubI-extLink eq l h) (only-link x) e {k} =
    ⇔-trans (sonly h x e)
      (⇔-trans (𝒱-ren d k wk-linkᴿ (σo S x) _ (RenI-wkLink (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-linkᴿ (σo S x)) _))
  spair (SubI-extLink eq l h) ↔-link-here e {k} =
    ⇔-trans (𝒱-XY d k ↔-link-here _)
      (𝒱-substR d k (sym eq) (X⊑Y ↔-link-here) _)
  spair (SubI-extLink eq l h) (↔-link x) e {k} =
    ⇔-trans (spair h x e)
      (⇔-trans (𝒱-ren d k wk-linkᴿ (σ↔ S x) _ (RenI-wkLink (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-linkᴿ (σ↔ S x)) _))

  -- a paired variable, read now
  var-⇔ : ∀ {X Y} (x : Ψ ∋ X ↔ Y) {n} → SubI S d w δ₁ δ₂
    → ∀ {Vl Vr} → SealedAt d n w (leaf δ₁ X) Vl Vr
        ⇔ 𝒱 d n (σ↔ S x) w δ₂ Vl Vr
  var-⇔ {X = X} x {n} h =
    iff (λ r →
           𝒱-resp d n (σ↔ S x) w (↑ᴵ-refl {w = w} δ₂)
             (to (spair h x (⊒-refl w))
               (entry-≡ d n w (sym (leaf≡ (↑ᴵ-refl {w = w} δ₁) X)) r)))
        (λ r →
           entry-≡ d n w (leaf≡ (↑ᴵ-refl {w = w} δ₁) X)
             (from (spair h x (⊒-refl w))
               (𝒱-resp d n (σ↔ S x) w (sym (↑ᴵ-refl {w = w} δ₂)) r)))

  -- a left-only variable, read now
  only-⇔ : ∀ {X} (x : Ψ ∋ X only) {n} → SubI S d w δ₁ δ₂
    → ∀ {Vl Vr} → SealedAt d n w (leaf δ₁ X) Vl Vr
        ⇔ 𝒱 d n (σo S x) w δ₂ Vl Vr
  only-⇔ {X = X} x {n} h =
    iff (λ r →
           𝒱-resp d n (σo S x) w (↑ᴵ-refl {w = w} δ₂)
             (to (sonly h x (⊒-refl w))
               (entry-≡ d n w (sym (leaf≡ (↑ᴵ-refl {w = w} δ₁) X)) r)))
        (λ r →
           entry-≡ d n w (leaf≡ (↑ᴵ-refl {w = w} δ₁) X)
             (from (sonly h x (⊒-refl w))
               (𝒱-resp d n (σo S x) w (sym (↑ᴵ-refl {w = w} δ₂)) r)))

𝒱-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′)
    {A B} (p : Ψ ⊢ A ⊑ B) w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → SubI S d w δ₁ δ₂
  → ∀ {Vl Vr} → 𝒱 d n p w δ₁ Vl Vr ⇔ 𝒱 d n (substᵖ S p) w δ₂ Vl Vr

private
  agS : ∀ d {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′)
      {A B} (p : Ψ ⊢ A ⊑ B) w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d w δ₁ δ₂ → Agrees d w p δ₁ (substᵖ S p) δ₂
  agS d S p w h = agrees λ m e → 𝒱-subst d m S p _ (SubI-↑ h e)

  onlyS : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′)
      {A B} → NonVar A → Fin.zero ∈ᵗ A → (p : only Ψ ⊢ A ⊑ B) → ∀ w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d w δ₁ δ₂
    → ∀ {Vl Vr} → allOnly d n p w δ₁ Vl Vr
        ⇔ allOnly d n (substᵖ (exts-onlyˢ S) p) w δ₂ Vl Vr
  onlyS d n S a z p w h =
    allOnly-cong d a z (substNonVar _ a) (subst-∈ᵗ z var-∈) λ {w′} e no t →
      agS d (exts-onlyˢ S) p _
        (SubI-extOnly (entryᴼ no) (SubI-↑ (SubI-↑ h e) (leftW⊒ w′ t)))

𝒱-subst d n S ★⊑★ w h = ⇔-id
𝒱-subst d n S ι⊑ι w h = ⇔-id
𝒱-subst d n S ι⊑★ w h = ⇔-id
𝒱-subst d n S (X⊑Y x) w h {Vl} {Vr} =
  ⇔-trans (⇔-sym (𝒱-XY d n x w {V = Vl} {Vr})) (var-⇔ x h)
𝒱-subst d n S (X⊑★ x) w h {Vl} {Vr} =
  ⇔-trans (⇔-sym (𝒱-X★ d n x w {V = Vl} {Vr})) (only-⇔ x h)
𝒱-subst d n S (⇒⊑⇒ {A′ = A′} p q) w h =
  funRel-cong d (agS d S p w h) (agS d S q w h)
    (λ e → subst-ty S A′ (SubI-↑ h e))
𝒱-subst d n S (⇒⊑★ p q) w h =
  funStar-cong d (funRel-cong d (agS d S p w h) (agS d S q w h) (λ e → refl))
𝒱-subst d n S (∀⊑∀ p) w h =
  allPair-cong d λ {w′} e np t → agS d (exts-pairˢ S) p _
    (SubI-extPair (entryᴺ np) (SubI-↑ (SubI-↑ h e) (pairW⊒ w′ np t)))
𝒱-subst d n S (∀⊑★ p) w h =
  allDeadStar-cong d (allDead-cong d λ {w′} e np t → agS d (exts-deadˢ S) p _
    (SubI-extDead (entryᴺ np) (SubI-↑ (SubI-↑ h e) (pairW⊒ w′ np t))))
𝒱-subst d n S (∀⊑ {B = ★} a z p) w h =
  ×-⇔ (injOf-subst (exts-onlyˢ S) a p) (onlyS d n S a z p w h)
𝒱-subst d n S (∀⊑ {B = ＇ Y} a z p) w h = ⊥-elim (∀⊑-var⊥ a z p)
𝒱-subst d n S (∀⊑ {B = ‵ ι} a z p) w h = onlyS d n S a z p w h
𝒱-subst d n S (∀⊑ {B = B ⇒ C} a z p) w h = onlyS d n S a z p w h
𝒱-subst d n S (∀⊑ {B = `∀ B} a z p) w h = onlyS d n S a z p w h
𝒱-subst d n S (∀⊑ᴸ {Y = Y} y a z p) w {δ₁} {δ₂} h with σrv S y
𝒱-subst d n S (∀⊑ᴸ {Y = Y} y a z p) w {δ₁} {δ₂} h | Y′ , eq , y′ =
  allLink-cong d a z (substNonVar _ a) (subst-∈ᵗ z var-∈)
    (λ e → trans (sr≡ (SubI-↑ h e) Y) (cong (substᵗ (δr (δ₂ ↑ᴵ e))) eq))
    λ {w′} e l t → agS d (exts-linkˢ S eq) p _
      (SubI-extLink eq l (SubI-↑ (SubI-↑ h e) (leftW⊒ w′ t)))
𝒱-subst d n S bot-elim w h = iff (λ ()) (λ ())
𝒱-subst d n S bot⊑★ w h = iff (λ ()) (λ ())
