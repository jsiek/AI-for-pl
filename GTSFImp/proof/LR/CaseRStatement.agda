module proof.LR.CaseRStatement where

-- File Charter:
--   * The cast lemma with the right cast alone (the rule `⊑⟨⟩` of
--     `LR.CastPrecision`; notes/logrel-dgg.md, "The right cast alone"):
--     the left value does not move.  It replaces the one-correspondence
--     statement of `proof.LR.CastCases` (`VarIR`, `CastHypR`,
--     `CastCaseR`, `CastLemmaR`), which is stale.
--   * Over two correspondences, as the two-sided lemma
--     (`proof.LR.CastLemma`): from the source (Φs, `srcIR h`) to the
--     target (Φt, δ).  Forcing example: a right `gen` alone, left
--     `Λ ƛ x`, right `(ƛ y) ⟨gen ((Y!) ↦ (？Y))⟩`, from
--     `∀X.X→X ⊑ ★→★` to `∀X.X→X ⊑ ∀Y.Y→Y`; its body's cast needs X
--     left-only at the source and paired with Y at the target.
--   * The base cases (`VarIR`), each the right's world cast at a
--     variable against the left value itself:
--       - `selfR`: `self sR Y′` at X ⊑ Y′ on both sides;
--       - `genToR`, `genFromR`: `Y′!` from X ⊑ Y′ to X ⊑ ★, and `？Y′`
--         the other way (a right `gen`'s variable);
--       - `selfOR`: no cast at all, at X ⊑ ★ on both sides: the source's
--         leaf gives the target's.  A left type below a right `★` is not
--         covered by the right cast, so the two interpretations meet at
--         its left-only variables (`proof.LR.CaseRTransfer`).
--   * `CastHypR` is `CastHyp` without the left environment (no left
--     cast), hence without `starFree`; `varR`/`varRF` quantify over every
--     right environment that keeps the store's modes, as `CastHyp.var`.

open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.EagerCast using (Eager)
open import proof.LR.CastSubst using (renAfter)
open import proof.LR.CastLemma using (CastRel; toW; fromW; _⟪_⟫)
open import proof.LR.ConvLemma using (FreshP; FreshO; both; PreB)
open import proof.LR.ConvRight using (FreshR)
open import proof.LR.Monotone using (GoodI)

------------------------------------------------------------------------
-- The base cases
------------------------------------------------------------------------

module _ {Δ Δ′} (Φs Φt : Corr Δ Δ′) (d : Dir) (w : World)
    (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)) where

  record VarIR {ν′ : Env∼ Δ′} {νR : Env∼ (storeR w)}
      {σR : Δ′ ⇒ˢ storeR w} (sR : SubstEnv∼ ν′ νR σR) : Set where
    field
      -- `id Y′` at X ⊑ Y′
      selfR : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) (x′ : Φt ∋ Z ↔ Y′) k
        → CastRel d k (X⊑Y x) (X⊑Y x′) w δs δt (λ V → V)
            (λ V → V ⟨ SubstEnv∼.self sR Y′ ⟩)
      -- `Y′!`, Z paired in the source and left-only in the target, and
      -- `？Y′`, the other way
      genToR : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) (o : Φt ∋ Z only) {v′}
        (eq′ : ν′ ‼ Y′ ≡ v′) (t′ : VarTo★ v′) k
        → CastRel d k (X⊑Y x) (X⊑★ o) w δs δt (λ V → V)
            (λ V → V ⟨ toW sR Y′ eq′ t′ ⟩)
      genFromR : ∀ {Z Y′} (o : Φs ∋ Z only) (x : Φt ∋ Z ↔ Y′) {v′}
        (eq′ : ν′ ‼ Y′ ≡ v′) (t′ : ★ToVar v′) k
        → CastRel d k (X⊑★ o) (X⊑Y x) w δs δt (λ V → V)
            (λ V → V ⟨ fromW sR Y′ eq′ t′ ⟩)
      -- no cast, at a variable left-only on both sides
      selfOR : ∀ {Z} (o : Φs ∋ Z only) (o′ : Φt ∋ Z only) k {Vl Vr}
        → 𝒱 d k (X⊑★ o) w δs Vl Vr → 𝒱 d k (X⊑★ o′) w δt Vl Vr

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

module _ {Δ Δ′} (Φs Φt : Corr Δ Δ′) (d : Dir) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) where

  record CastHypR (ν′ : Env∼ Δ′) : Set₁ where
    field
      {νR} : Env∼ (storeR w)
      σR : Δ′ ⇒ˢ storeR w
      sR : SubstEnv∼ ν′ νR σR
      ls : TyVar Δ → Leaf (ΔL w) (ΔR w)
      good : GoodI δ
      goodS : GoodI (δ ⟪ ls ⟫)
      freshP : ∀ {Z Y′} → Φt ∋ Z ↔ Y′
        → FreshP d both w (leaf δ Z) (δl δ Z) (σR Y′)
      freshO : ∀ {Z} → Φt ∋ Z only → FreshO d w (leaf δ Z) (δl δ Z)
      freshR : ∀ {Z Y′} → Φt ∋ Z ↔ Y′ → FreshR d w (leaf δ Z) (σR Y′)
      freshPS : ∀ {Z Y′} → Φs ∋ Z ↔ Y′
        → FreshP d both w (ls Z) (δl δ Z) (σR Y′)
      freshOS : ∀ {Z} → Φs ∋ Z only → FreshO d w (ls Z) (δl δ Z)
      freshRS : ∀ {Z Y′} → Φs ∋ Z ↔ Y′ → FreshR d w (ls Z) (σR Y′)
      starFreeR : ∀ Y → ν′ ‼ Y ≢ X∼X → σR Y ≢ ★
      varR : ∀ {w″} (e″ : w″ ⊒ w) {νR′ : Env∼ (storeR w″)}
          (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e″) Y ≡ νR ‼ Y)
        → VarIR Φs Φt d w″ ((δ ⟪ ls ⟫) ↑ᴵ e″) (δ ↑ᴵ e″)
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e″)) eν sR)
      varRF : ∀ {w″} (e″ : w″ ⊒ w) {νR′ : Env∼ (storeR w″)}
          (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e″) Y ≡ νR ‼ Y)
        → VarIR Φt Φs d w″ (δ ↑ᴵ e″) ((δ ⟪ ls ⟫) ↑ᴵ e″)
            (flip-SubstEnv∼
              (renAfter {ν′ = νR′} (toRenameᵗ (ρS e″)) eν sR))

  open CastHypR public

-- the source interpretation
srcIR : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′}
  → CastHypR Φs Φt d w δ ν′ → Interp Δ Δ′ (ΔL w) (ΔR w)
srcIR {δ = δ} h = δ ⟪ ls h ⟫

------------------------------------------------------------------------
-- The statement
------------------------------------------------------------------------

-- the lemma at a given right cast: the left value does not move
CastCaseR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ A′ : Ty Δ′} → ν′ ⊢ C′ ∼ A′ → Set₁
CastCaseR {Δ′} {ν′} {C′} {A′} c′ =
  ∀ {Δ} d n {Φs Φt : Corr Δ Δ′} {A} (p : Φs ⊢ A ⊑ C′) (r : Φt ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt d w δ ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) A′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcIR h) Vl Vr
  → ℰ d n r w δ Vl (Vr ⟨ subst∼ (sR h) c′ ⟩)

-- the lemma at a given right cast and two given derivations
CaseAtR : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {C′ A′ : Ty Δ′} → ν′ ⊢ C′ ∼ A′
  → Dir → ℕ → {Φs Φt : Corr Δ Δ′} {A : Ty Δ}
  → Φs ⊢ A ⊑ C′ → Φt ⊢ A ⊑ A′ → Set₁
CaseAtR {Δ} {Δ′} {ν′} {C′} {A′} c′ d n {Φs} {Φt} p r =
  ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt d w δ ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) A′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcIR h) Vl Vr
  → ℰ d n r w δ Vl (Vr ⟨ subst∼ (sR h) c′ ⟩)

CastLemmaR : Set₁
CastLemmaR =
  ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ A′ : Ty Δ′} (c′ : ν′ ⊢ C′ ∼ A′) → Eager c′
  → CastCaseR c′
