module experimental.RuntimeImprecision.Extrinsic.IdentityCast where

-- File Charter:
--   * `proof.LR.IdentityCast` over runtime imprecision: the definitions there
--     that depend on worlds or interpretations.  The others are imported.

open import Data.Fin using (suc; zero)
open import Data.Maybe using (nothing)
open import Data.Nat using (_≤_; suc; zero)
open import Data.Nat.Properties using (n≤1+n; ≤-refl)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Types
open import Consistency
import Coercion as C
open import CastTerms using (_⟨_⟩)
open import Reduction using (_—→_; β-id)
open import proof.LR.Precision
open import proof.LR.World using (stay)
open import proof.LR.Relation using (_•ˢ_)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (mvXY;
  mvX★)
open import proof.LR.ConvBase using (stay; step)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (
  ℰ-app-steps; ℰ-steps?)
open import experimental.RuntimeImprecision.Extrinsic.Clauses using (ℰ-zero)
open import proof.LR.SubstLemma using (substᵗ-∘)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (CastRel;
  castRel)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import proof.LR.Relation using (≺; ≻)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-stepR)

private
  variable
    Δ Δ′ : TyCtx

-- opening a body substituted under a binder
open-• : ∀ {Θ Θ′} (σ : Θ ⇒ˢ Θ′) (T : Ty Θ′) (A : Ty (suc Θ))
  → substᵗ (T •ˢ σ) A ≡ (substᵗ (extsᵗ σ) A) [ T ]ᵗ

open-• σ T A =
  sym (trans (substᵗ-∘ (singleSubᵗ T) (extsᵗ σ) A) (substᵗ-cong A eq))
  where
  eq : ∀ X → substᵗ (singleSubᵗ T) (extsᵗ σ X) ≡ (T •ˢ σ) X
  eq zero = refl
  eq (suc X) = shift-openᵗ (σ X) T

------------------------------------------------------------------------
-- Stage plumbing
------------------------------------------------------------------------

-- one left step, then any stage up to n
ℰ-stepL≤ : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml′ Mr}
  → Ml —→ Ml′ → (∀ {s} → s ≤ n → ℰ d s p w δ Ml′ Mr)
  → ℰ d n p w δ Ml Mr
ℰ-stepL≤ d n p w sl k =
  ℰ-app-steps d p w nothing ≤-refl sl refl (λ s≤ _ → k s≤)

-- one right step
ℰ-stepR≤ : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr Mr′}
  → Mr —→ Mr′ → (∀ {s} → s ≤ n → ℰ d s p w δ Ml Mr′)
  → ℰ d n p w δ Ml Mr
ℰ-stepR≤ ≺ n p w sr k = ℰ-stepR ≺ n p w sr (k ≤-refl)
ℰ-stepR≤ ≻ zero p w sr k = ℰ-zero ≻ p w
ℰ-stepR≤ ≻ (suc m) p w sr k = ℰ-stepR ≻ m p w sr (k (n≤1+n m))

------------------------------------------------------------------------
-- The cast lemma's base cases at an identity at a variable
------------------------------------------------------------------------

-- the left cast is the identity at a variable: one step
idVarL : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A A′ B B′}
    (p : Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′) w
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)} {Y}
  → (∀ {V V′} → 𝒱 d k p w δs V V′ → 𝒱 d k r w δt V V′)
  → CastRel d k p r w δs δt (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩) (λ V → V)
idVarL d k p r w f = castRel λ vl vr a →
  ℰ-steps? d k r w (step (β-id vl)) stay vl vr (f a)

-- both casts are identities at variables: one step each
idVarLR : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A A′ B B′}
    (p : Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′) w
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
    {μ′ : Env∼ (storeR w)} {Y Y′}
  → (∀ {V V′} → 𝒱 d k p w δs V V′ → 𝒱 d k r w δt V V′)
  → CastRel d k p r w δs δt (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩)
      (λ V → V ⟨ C.id {μ = μ′} (＇ Y′) ⟩)
idVarLR d k p r w f = castRel λ vl vr a →
  ℰ-steps? d k r w (step (β-id vl)) (step (β-id vr)) vl vr (f a)

-- `VarI.selfO` at a left-only variable whose source and target
-- entries agree and whose cast is the identity at a variable (a `∀`
-- clause's new name)
selfO-id : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {Z} (o : Φs ∋ Z only)
    (o′ : Φt ∋ Z only) w {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → leaf δs Z ≡ leaf δt Z → ∀ {μ : Env∼ (ΔL w)} {Y}
  → CastRel d k (X⊑★ o) (X⊑★ o′) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩) (λ V → V)
selfO-id d k o o′ w {δs} {δt} eq =
  idVarL d k (X⊑★ o) (X⊑★ o′) w
    (λ {V} {V′} → mvX★ d k w o o′ δs δt V V′ eq)

-- `VarI.selfPL` and `VarI.selfP` likewise at a paired variable
selfPL-id : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {Z Y′} (x : Φs ∋ Z ↔ Y′)
    (x′ : Φt ∋ Z ↔ Y′) w {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → leaf δs Z ≡ leaf δt Z → ∀ {μ : Env∼ (ΔL w)} {Y}
  → CastRel d k (X⊑Y x) (X⊑Y x′) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩) (λ V → V)
selfPL-id d k x x′ w {δs} {δt} eq =
  idVarL d k (X⊑Y x) (X⊑Y x′) w
    (λ {V} {V′} → mvXY d k w x x′ δs δt V V′ eq)

selfP-id : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {Z Y′} (x : Φs ∋ Z ↔ Y′)
    (x′ : Φt ∋ Z ↔ Y′) w {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → leaf δs Z ≡ leaf δt Z → ∀ {μ : Env∼ (ΔL w)} {μ′ : Env∼ (storeR w)}
    {Y Y″}
  → CastRel d k (X⊑Y x) (X⊑Y x′) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩) (λ V → V ⟨ C.id {μ = μ′} (＇ Y″) ⟩)
selfP-id d k x x′ w {δs} {δt} eq =
  idVarLR d k (X⊑Y x) (X⊑Y x′) w
    (λ {V} {V′} → mvXY d k w x x′ δs δt V V′ eq)
