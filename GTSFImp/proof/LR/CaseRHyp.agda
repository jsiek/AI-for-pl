module proof.LR.CaseRHyp where

-- File Charter:
--   * Moving the hypotheses of the right cast alone
--     (`proof.LR.CaseRStatement`, `CastHypR`), the mirrors of
--     `proof.LR.CastLemma`'s `VarI-≅`, `flipHyp`, `CastHyp-↑` without the
--     left environment:
--       - `VarIR-≅`: the base cases at equivalent interpretations and
--         agreeing right environments;
--       - `flipHypR`: at a function's domain, the right environment
--         flipped and the source and the target swapped;
--       - `CastHypR-↑`: in a future, the right casts renamed into it;
--       - `VarIR-ext`: under one more variable, left-only on both sides
--         (the clause's variable in the left-only `∀` rows);
--       - `varR₀`: the base cases at the store's own environment.

open import Data.Fin using (zero; suc)
open import Data.Nat using (suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import Types
open import Consistency
open import CastTerms using (Term; _⟨_⟩)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.TermRename using (toRenameᵗ-∘′)
open import proof.DGG.CenterRename using (_∘↪_)
open import proof.LR.WorldProps using (⊒-refl; ⊒-trans)
open import proof.LR.InterpProps using (_≈ᴵ_; ≈ᴵ-refl; ≈ᴵ-sym; ↑ᴵ-trans;
  𝒱-resp; _≈ˡ_; ≈ˡ-sym; leafRel-resp; transportLeaf-resp)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.Monotone using (GoodI-↑)
open import proof.LR.ConvLemma using (_↑ˢ_; FreshP-↑; FreshO-↑; both)
open import proof.LR.ConvRight using (FreshR-↑)
open import proof.LR.CastSubst using (renAfter; Agree; aself; ≅ᶜ-⟨⟩;
  ≅-sym; flip-flip; agree-FLg; agree-FFg; agree-ren; agree-flip)
open import proof.LR.CastLemma using (CastRel; CastRel-map; CastRel-resp;
  toW-≅; fromW-≅; agree-refl; renSE; ren≡★)
open import proof.LR.CaseRStatement

------------------------------------------------------------------------
-- Small facts
------------------------------------------------------------------------

-- `ι ⊑ ι` does not read the correspondence or the interpretation
ιι-at : ∀ d n {Δ Δ′} {Φ₁ Φ₂ : Corr Δ Δ′} {ι} w
    {δ₁ δ₂ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n (ι⊑ι {Φ = Φ₁} {ι = ι}) w δ₁ V V′
  → 𝒱 d n (ι⊑ι {Φ = Φ₂} {ι = ι}) w δ₂ V V′
ιι-at ≺ n w a = a
ιι-at ≻ n w a = a

-- the base case at the store's own environment
varR₀ : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′} (h : CastHypR Φs Φt d w δ ν′)
  → VarIR Φs Φt d w (srcIR h ↑ᴵ ⊒-refl w) (δ ↑ᴵ ⊒-refl w)
      (renAfter {ν′ = renameEnv∼ id↪ᵗ (νR h)} (toRenameᵗ id↪ᵗ)
        (renameEnv∼-preserves id↪ᵗ (νR h)) (sR h))
varR₀ {w = w} h = varR h (⊒-refl w) {νR′ = renameEnv∼ id↪ᵗ (νR h)}
  (renameEnv∼-preserves id↪ᵗ (νR h))

------------------------------------------------------------------------
-- The base cases at equivalent interpretations and environments
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t δ₂s δ₂t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {ν₁′ ν₂′ : Env∼ Δ′} {νR₁ νR₂ : Env∼ (storeR w)}
    {σR₁ σR₂ : Δ′ ⇒ˢ storeR w}
    {sR₁ : SubstEnv∼ ν₁′ νR₁ σR₁} {sR₂ : SubstEnv∼ ν₂′ νR₂ σR₂}
    (hs : δ₁s ≈ᴵ δ₂s) (ht : δ₁t ≈ᴵ δ₂t)
    (eR : ∀ Y → ν₂′ ‼ Y ≡ ν₁′ ‼ Y) (aR : Agree (λ Y → Y) sR₁ sR₂)
  where

  private
    e₁′ : ∀ Y {v} → ν₂′ ‼ Y ≡ v → ν₁′ ‼ Y ≡ v
    e₁′ Y eq = trans (sym (eR Y)) eq

    mv : ∀ {k} {A A′ B B′} (p : Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′)
        {fr₁ fr₂ : Term (storeR w) → Term (storeR w)}
      → (∀ V → fr₁ V ≡ fr₂ V)
      → CastRel d k p r w δ₁s δ₁t (λ V → V) fr₁
      → CastRel d k p r w δ₂s δ₂t (λ V → V) fr₂
    mv {k} p r er c =
      CastRel-resp d k p r w hs ht
        (CastRel-map d k w (λ a → a) (λ w′ e a → a) (λ V → refl) er c)

  VarIR-≅ : VarIR Φs Φt d w δ₁s δ₁t sR₁ → VarIR Φs Φt d w δ₂s δ₂t sR₂
  VarIR.selfR (VarIR-≅ v) {Z} {Y′} x x′ k =
    mv (X⊑Y x) (X⊑Y x′) (λ V → ≅ᶜ-⟨⟩ V (≅-sym (aself aR Y′)))
      (VarIR.selfR v x x′ k)
  VarIR.genToR (VarIR-≅ v) {Z} {Y′} x o eq′ t′ k =
    mv (X⊑Y x) (X⊑★ o)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aR Y′ eq′ (e₁′ Y′ eq′) t′)))
      (VarIR.genToR v x o (e₁′ Y′ eq′) t′ k)
  VarIR.genFromR (VarIR-≅ v) {Z} {Y′} o x eq′ t′ k =
    mv (X⊑★ o) (X⊑Y x)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aR Y′ eq′ (e₁′ Y′ eq′) t′)))
      (VarIR.genFromR v o x (e₁′ Y′ eq′) t′ k)
  VarIR.selfOR (VarIR-≅ v) o o′ k a =
    𝒱-resp d k (X⊑★ o′) w ht
      (VarIR.selfOR v o o′ k (𝒱-resp d k (X⊑★ o) w (≈ᴵ-sym hs) a))

------------------------------------------------------------------------
-- At a function's domain
------------------------------------------------------------------------

flipHypR : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′ : Env∼ Δ′}
  → (h : CastHypR Φs Φt d w δ ν′)
  → CastHypR Φt Φs d w (srcIR h) (flipᵐ ν′)
flipHypR {d = d} {w = w} {δ = δ} {ν′} h = record
  { σR = σR h
  ; sR = flip-SubstEnv∼ (sR h)
  ; ls = leaf δ
  ; good = goodS h
  ; goodS = good h
  ; freshP = freshPS h
  ; freshO = freshOS h
  ; freshR = freshRS h
  ; freshPS = freshP h
  ; freshOS = freshO h
  ; freshRS = freshR h
  ; starFreeR = λ Y ne → starFreeR h Y (λ eq →
      ne (trans (flipᵐ-‼ ν′ Y) (cong flipVar∼ eq)))
  ; varR = λ {w″} e″ {νR′} eν → VarIR-≅ d w″ ≈ᴵ-refl ≈ᴵ-refl
      (λ Y → refl)
      (agree-FLg (toRenameᵗ (ρS e″)) (sR h) {ν₀ = flipᵐ νR′} {νR′}
        (eF (toRenameᵗ (ρS e″)) (νR h) νR′ eν) eν (flip-flip νR′))
      (varRF h e″ {flipᵐ νR′} (eF (toRenameᵗ (ρS e″)) (νR h) νR′ eν))
  ; varRF = λ {w″} e″ {νR′} eν → VarIR-≅ d w″ ≈ᴵ-refl ≈ᴵ-refl
      (λ Y → cong (_‼ Y) (flip-flip ν′))
      (agree-FFg (toRenameᵗ (ρS e″)) (sR h) {ν₀ = flipᵐ νR′} {νR′}
        (eF (toRenameᵗ (ρS e″)) (νR h) νR′ eν) eν (flip-flip νR′))
      (varR h e″ {flipᵐ νR′} (eF (toRenameᵗ (ρS e″)) (νR h) νR′ eν))
  }
  where
  -- the flipped environment keeps the unflipped modes
  eF : ∀ {Θ Θ′} (ρ : Θ ⇒ʳ Θ′) (ν₀ : Env∼ Θ) (ν₁ : Env∼ Θ′)
    → (∀ Y → ν₁ ‼ ρ Y ≡ flipᵐ ν₀ ‼ Y) → ∀ Y → flipᵐ ν₁ ‼ ρ Y ≡ ν₀ ‼ Y
  eF ρ ν₀ ν₁ eν Y =
    trans (flip-rename-env {μ = flipᵐ ν₀} {ν₁} ρ eν Y)
      (cong (_‼ Y) (flip-flip ν₀))

------------------------------------------------------------------------
-- In a future
------------------------------------------------------------------------

CastHypR-↑ : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w w′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′ : Env∼ Δ′}
  → (h : CastHypR Φs Φt d w δ ν′) → (e : w′ ⊒ w)
  → CastHypR Φs Φt d w′ (δ ↑ᴵ e) ν′
CastHypR-↑ {d = d} {w′ = w′} {δ = δ} h e = record
  { σR = σR h ↑ˢ e
  ; sR = renSE (ρS e) (sR h)
  ; ls = λ Z → transportLeaf (ρL e) (ρR e) (ls h Z)
  ; good = GoodI-↑ {δ = δ} (good h) e
  ; goodS = GoodI-↑ {δ = srcIR h} (goodS h) e
  ; freshP = λ {Z} x →
      FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)
  ; freshO = λ {Z} o → FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o)
  ; freshR = λ {Z} x → FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h x)
  ; freshPS = λ {Z} x →
      FreshP-↑ {d = d} e {L = ls h Z} {rk = both} (freshPS h x)
  ; freshOS = λ {Z} o → FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o)
  ; freshRS = λ {Z} x → FreshR-↑ {d = d} e {L = ls h Z} (freshRS h x)
  ; starFreeR = λ Y ne eq →
      starFreeR h Y ne (ren≡★ (toRenameᵗ (ρS e)) eq)
  ; varR = λ {w″} e″ {νR′} eν → VarIR-≅ d w″
      (≈ᴵ-sym (↑ᴵ-trans (srcIR h) e″ e))
      (≈ᴵ-sym (↑ᴵ-trans δ e″ e))
      (λ Y → refl)
      (aT (ρS e″) (ρS e) (sR h) νR′ eν)
      (varR h (⊒-trans e″ e) (eT (ρS e″) (ρS e) (νR h) νR′ eν))
  ; varRF = λ {w″} e″ {νR′} eν → VarIR-≅ d w″
      (≈ᴵ-sym (↑ᴵ-trans δ e″ e))
      (≈ᴵ-sym (↑ᴵ-trans (srcIR h) e″ e))
      (λ Y → refl)
      (agree-flip (aT (ρS e″) (ρS e) (sR h) νR′ eν))
      (varRF h (⊒-trans e″ e) (eT (ρS e″) (ρS e) (νR h) νR′ eν))
  }
  where
  -- the composite renaming keeps the store's modes
  eT : ∀ {Θ₀ Θ₁ Θ₂} (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) (ν₀ : Env∼ Θ₀)
      (ν₂ : Env∼ Θ₂)
    → (∀ Y → ν₂ ‼ toRenameᵗ π₂ Y ≡ renameEnv∼ π₁ ν₀ ‼ Y)
    → ∀ Y → ν₂ ‼ toRenameᵗ (π₂ ∘↪ π₁) Y ≡ ν₀ ‼ Y
  eT π₂ π₁ ν₀ ν₂ eν Y =
    trans (cong (ν₂ ‼_) (sym (toRenameᵗ-∘′ π₂ π₁ Y)))
      (trans (eν (toRenameᵗ π₁ Y)) (renameEnv∼-preserves π₁ ν₀ Y))

  aT : ∀ {Δ₀ Θ₀ Θ₁ Θ₂} {μ₀ : Env∼ Δ₀} {ν₀ : Env∼ Θ₀} {σ₀ : Δ₀ ⇒ˢ Θ₀}
      (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) (s : SubstEnv∼ μ₀ ν₀ σ₀)
      (ν₂ : Env∼ Θ₂)
    → (eν : ∀ Y → ν₂ ‼ toRenameᵗ π₂ Y ≡ renameEnv∼ π₁ ν₀ ‼ Y)
    → Agree (λ Y → Y)
        (renAfter {ν′ = ν₂} (toRenameᵗ (π₂ ∘↪ π₁)) (eT π₂ π₁ ν₀ ν₂ eν) s)
        (renAfter {ν′ = ν₂} (toRenameᵗ π₂) eν (renSE π₁ s))
  aT {ν₀ = ν₀} π₂ π₁ s ν₂ eν =
    agree-ren {ν₂ = ν₂} {ν₂} (toRenameᵗ π₁) (toRenameᵗ π₂)
      (toRenameᵗ (π₂ ∘↪ π₁))
      (renameEnv∼-preserves π₁ ν₀) eν (eT π₂ π₁ ν₀ ν₂ eν) refl
      (toRenameᵗ-∘′ π₂ π₁) (agree-refl (renSE π₁ s))

------------------------------------------------------------------------
-- Under one more variable, left-only on both sides
------------------------------------------------------------------------

-- the base cases under a new left-only variable (the clause's, in the
-- left-only `∀` rows): at the old variables as before, through
-- equivalent leaves and agreeing right environments; at the new one
-- `selfOR` is `new`, and the paired base cases do not arise
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)}
    {ν′ : Env∼ Δ′} {νR₁ νR₂ : Env∼ (storeR w)}
    {σR₁ σR₂ : Δ′ ⇒ˢ storeR w}
    {sR₁ : SubstEnv∼ ν′ νR₁ σR₁} {sR₂ : SubstEnv∼ ν′ νR₂ σR₂}
    (lvs : ∀ Z → leaf δ₁s Z ≈ˡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≈ˡ leaf δ₂t (suc Z))
    (aR : Agree (λ Y → Y) sR₁ sR₂)
  where

  private
    up : ∀ Z {m} w′ (e : w′ ⊒ w) {V V′}
      → leafRel d m w′ (leaf (δ₁t ↑ᴵ e) Z) V V′
      → leafRel d m w′ (leaf (δ₂t ↑ᴵ e) (suc Z)) V V′
    up Z w′ e =
      leafRel-resp d _ w′ (transportLeaf-resp (ρL e) (ρR e) (lvt Z))

    down : ∀ Z {m} {V V′} → leafRel d m w (leaf δ₂s (suc Z)) V V′
      → leafRel d m w (leaf δ₁s Z) V V′
    down Z = leafRel-resp d _ w (≈ˡ-sym (lvs Z))

    vP : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) {m V V′}
      → 𝒱 d m (X⊑Y (↔-only x)) w δ₂s V V′ → 𝒱 d m (X⊑Y x) w δ₁s V V′
    vP x a =
      to (𝒱-XY d _ x w) (down _ (from (𝒱-XY d _ (↔-only x) w) a))

    uP : ∀ {Z Y′} (x : Φt ∋ Z ↔ Y′) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑Y x) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑Y (↔-only x)) w′ (δ₂t ↑ᴵ e) V V′
    uP x w′ e a =
      to (𝒱-XY d _ (↔-only x) w′) (up _ w′ e (from (𝒱-XY d _ x w′) a))

    vO : ∀ {Z} (o : Φs ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ (only-only o)) w δ₂s V V′ → 𝒱 d m (X⊑★ o) w δ₁s V V′
    vO o a =
      to (𝒱-X★ d _ o w) (down _ (from (𝒱-X★ d _ (only-only o) w) a))

    uO : ∀ {Z} (o : Φt ∋ Z only) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑★ o) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑★ (only-only o)) w′ (δ₂t ↑ᴵ e) V V′
    uO o w′ e a =
      to (𝒱-X★ d _ (only-only o) w′)
        (up _ w′ e (from (𝒱-X★ d _ o w′) a))

    uO₀ : ∀ {Z} (o : Φt ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ o) w δ₁t V V′
      → 𝒱 d m (X⊑★ (only-only o)) w δ₂t V V′
    uO₀ o a =
      to (𝒱-X★ d _ (only-only o) w)
        (leafRel-resp d _ w (lvt _) (from (𝒱-X★ d _ o w) a))

  VarIR-ext : VarIR Φs Φt d w δ₁s δ₁t sR₁
    → (∀ k {V V′} → 𝒱 d k (X⊑★ (only-here {Φ = Φs})) w δ₂s V V′
         → 𝒱 d k (X⊑★ (only-here {Φ = Φt})) w δ₂t V V′)
    → VarIR (only Φs) (only Φt) d w δ₂s δ₂t sR₂
  VarIR.selfR (VarIR-ext v new) (↔-only {Y = Y′} x) (↔-only x′) k =
    CastRel-map d k w (vP x) (uP x′) (λ V → refl)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (aself aR Y′)))
      (VarIR.selfR v x x′ k)
  VarIR.genToR (VarIR-ext v new) (↔-only {Y = Y′} x) (only-only o) eq′ t′
      k =
    CastRel-map d k w (vP x) (uO o) (λ V → refl)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aR Y′ eq′ eq′ t′)))
      (VarIR.genToR v x o eq′ t′ k)
  VarIR.genFromR (VarIR-ext v new) (only-only o) (↔-only {Y = Y′} x) eq′
      t′ k =
    CastRel-map d k w (vO o) (uP x) (λ V → refl)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aR Y′ eq′ eq′ t′)))
      (VarIR.genFromR v o x eq′ t′ k)
  VarIR.selfOR (VarIR-ext v new) only-here only-here k a = new k a
  VarIR.selfOR (VarIR-ext v new) (only-only o) (only-only o′) k a =
    uO₀ o′ (VarIR.selfOR v o o′ k (vO o a))
