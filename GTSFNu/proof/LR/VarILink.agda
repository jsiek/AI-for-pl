module proof.LR.VarILink where

-- File Charter:
--   * The cast lemma at the variables under one more left variable that
--     is linked to an existing right variable Y in the source and
--     left-only in the target (option Q, notes/step2-q-check.md, the
--     row `linkToOnly`): `VarI-extLink`, from VarI before the variable;
--     `VarI-extLinkF` is its flip (a function's domain), the source
--     left-only and the target linked; `VarI-extLL`: linked on both
--     sides (`proof.LR.LinkLL`), its premises `selfP` and `selfPL` at
--     the new variable.  The old variables move as in `VarI-ext`
--     (`proof.LR.CastLemma`).
--   * The new variable's one row that is not absurd is a premise:
--     `genTo` (source `↔-link-here`, target `only-here`) in
--     `VarI-extLink`, `genFrom` in the flip.  The left's cast at the new
--     variable has mode `X∼X`, so every row with a tag or a projection
--     on the left is empty.
--   * The right's cast at an `rvar` Y: Y reads as a store name β at
--     which the coercion environment seals (`CastHyp.rvN`), so the cast
--     `Y!` (any evidence from `＇ β` into `★`) embeds as the unseal
--     `β ♭ ★` (`tagAt`), and `？Y` as the seal `β ♯ ★` (`projAt`).
--     Example: evidence `(id (＇ β)) !` at mode `X∼★`, embedded where β
--     is sealed (`sealed⁺`), is `tagVar … (id (＇ β))`, i.e. `β ♭ ★`.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (zero; suc)
open import Data.Product using (Σ-syntax; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)

open import Types
open import Consistency
open import Coercion using (⌈_⌉ˢ; SealEnv; _‼ˢ_; tagVar; projVar;
  sealed-cross)
open import CastTerms using (Term; _⟨_⟩)
open import proof.LR.Precision
open import proof.LR.Desc using (renameEntry)
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.InterpProps using (entry-≡)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.CastSubst using (Agree; aself; ≅-sym)
open import proof.LR.CastLemma using (castˢ; VarI; CastRel; CastRel-map;
  ★⊑★-at; toW; fromW; toW-≅; fromW-≅; ≅ᶜ-⟨⟩ˢ)

------------------------------------------------------------------------
-- The right's casts at a sealed store name
------------------------------------------------------------------------

private
  X♯≢★∼X∼★ : X♯ ≢ ★∼X∼★
  X♯≢★∼X∼★ ()

-- a cast into `★` from a store name at which the coercion environment
-- seals is the unseal there
tagAt : ∀ {Θ} {μ ν : Env∼ Θ} (s : SealEnv μ ν) {T β} (c : μ ⊢ T ∼ ★)
  → T ≡ ＇ β → ν ‼ β ≡ X♯
  → Σ[ eq ∈ μ ‼ β ≡ X∼★ ] Σ[ Ans ∈ NonStar (＇ β) ]
      (∀ (V : Term Θ) → V ⟨ ⌈ c ⌉ˢ s ⟩
        ≡ V ⟨ tagVar s (s ‼ˢ β) eq refl (id (＇ β)) Ans ⟩)
tagAt s (_! ⦃ ＇ _ ⦄ ⦃ X∼★ᵍ eq ⦄ (id (＇ _)) ⦃ Ans ⦄) refl vX =
  eq , Ans , λ V → refl
tagAt s (_! ⦃ ＇ β ⦄ ⦃ X∼★ᶜ eq ⦄ (id (＇ _)) ⦃ Ans ⦄) refl vX =
  ⊥-elim (X♯≢★∼X∼★ (trans (sym vX) (sealed-cross (s ‼ˢ β) eq)))
tagAt s (_! ⦃ ∀★ ⦄ (gen_ ⦃ z∈B = () ⦄ c A≢★)) refl vX

-- a cast out of `★` into such a store name is the seal there
projAt : ∀ {Θ} {μ ν : Env∼ Θ} (s : SealEnv μ ν) {T β} (c : μ ⊢ ★ ∼ T)
  → T ≡ ＇ β → ν ‼ β ≡ X♯
  → Σ[ eq ∈ μ ‼ β ≡ ★∼X ] Σ[ Bns ∈ NonStar (＇ β) ]
      (∀ (V : Term Θ) → V ⟨ ⌈ c ⌉ˢ s ⟩
        ≡ V ⟨ projVar s (s ‼ˢ β) eq refl (id (＇ β)) Bns ⟩)
projAt s (？_ ⦃ ＇ _ ⦄ ⦃ ★∼Xᵍ eq ⦄ (id (＇ _)) ⦃ Bns ⦄) refl vX =
  eq , Bns , λ V → refl
projAt s (？_ ⦃ ＇ β ⦄ ⦃ ★∼Xᶜ eq ⦄ (id (＇ _)) ⦃ Bns ⦄) refl vX =
  ⊥-elim (X♯≢★∼X∼★ (trans (sym vX) (sealed-cross (s ‼ˢ β) eq)))
projAt s (？_ ⦃ ∀★ ⦄ (inst_ ⦃ z∈A = () ⦄ c B≢★)) refl vX

------------------------------------------------------------------------
-- VarI under one more left variable, linked to Y
------------------------------------------------------------------------

private
  mvXY : ∀ d m {Δ₁ Δ₁′ Δ₂ Δ₂′} {Ψ₁ : Corr Δ₁ Δ₁′} {Ψ₂ : Corr Δ₂ Δ₂′} w
      {Z₁ Y₁ Z₂ Y₂} (x₁ : Ψ₁ ∋ Z₁ ↔ Y₁) (x₂ : Ψ₂ ∋ Z₂ ↔ Y₂)
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
      {V V′}
    → leaf δ₁ Z₁ ≡ leaf δ₂ Z₂
    → 𝒱 d m (X⊑Y x₁) w δ₁ V V′ → 𝒱 d m (X⊑Y x₂) w δ₂ V V′
  mvXY d m w x₁ x₂ eq a =
    to (𝒱-XY d m x₂ w) (entry-≡ d m w eq (from (𝒱-XY d m x₁ w) a))

  mvX★ : ∀ d m {Δ₁ Δ₁′ Δ₂ Δ₂′} {Ψ₁ : Corr Δ₁ Δ₁′} {Ψ₂ : Corr Δ₂ Δ₂′} w
      {Z₁ Z₂} (o₁ : Ψ₁ ∋ Z₁ only) (o₂ : Ψ₂ ∋ Z₂ only)
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
      {V V′}
    → leaf δ₁ Z₁ ≡ leaf δ₂ Z₂
    → 𝒱 d m (X⊑★ o₁) w δ₁ V V′ → 𝒱 d m (X⊑★ o₂) w δ₂ V V′
  mvX★ d m w o₁ o₂ eq a =
    to (𝒱-X★ d m o₂ w) (entry-≡ d m w eq (from (𝒱-X★ d m o₁ w) a))

-- the old variables are VarI before the new one, through agreeing
-- environments and equal entries; the right is unchanged
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (Y : TyVar Δ′) (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ σR₂ : Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂} {sR₂ : SubstEnv∼ ν′ νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree (λ Y → Y) sR₁ sR₂)
  where

  private
    vP : ∀ {Ψ : Corr (suc Δ) Δ′} {Z Y′} (x′ : Ψ ∋ suc Z ↔ Y′)
        (x : Φs ∋ Z ↔ Y′) {m V V′}
      → 𝒱 d m (X⊑Y x′) w δ₂s V V′ → 𝒱 d m (X⊑Y x) w δ₁s V V′
    vP x′ x = mvXY d _ w x′ x (sym (lvs _))

    uP : ∀ {Ψ : Corr (suc Δ) Δ′} {Z Y′} (x : Φt ∋ Z ↔ Y′)
        (x′ : Ψ ∋ suc Z ↔ Y′) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑Y x) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑Y x′) w′ (δ₂t ↑ᴵ e) V V′
    uP x x′ w′ e =
      mvXY d _ w′ x x′ (cong (renameEntry (ρL e) (ρR e)) (lvt _))

    vO : ∀ {Ψ : Corr (suc Δ) Δ′} {Z} (o′ : Ψ ∋ suc Z only)
        (o : Φs ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ o′) w δ₂s V V′ → 𝒱 d m (X⊑★ o) w δ₁s V V′
    vO o′ o = mvX★ d _ w o′ o (sym (lvs _))

    uO : ∀ {Ψ : Corr (suc Δ) Δ′} {Z} (o : Φt ∋ Z only)
        (o′ : Ψ ∋ suc Z only) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑★ o) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑★ o′) w′ (δ₂t ↑ᴵ e) V V′
    uO o o′ w′ e =
      mvX★ d _ w′ o o′ (cong (renameEntry (ρL e) (ρR e)) (lvt _))

    starT : ∀ {Ψ : Corr (suc Δ) Δ′} {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (★⊑★ {Φ = Φt}) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (★⊑★ {Φ = Ψ}) w′ (δ₂t ↑ᴵ e) V V′
    starT w′ e a = ★⊑★-at d _ w′ a

    selfL : ∀ Z V → castˢ eL₁ (SubstEnv∼.self sL₁ Z) V
      ≡ castˢ eL₂ (SubstEnv∼.self sL₂ (suc Z)) V
    selfL Z V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (aself aL Z))

    selfR : ∀ Y′ V → castˢ eR₁ (SubstEnv∼.self sR₁ Y′) V
      ≡ castˢ eR₂ (SubstEnv∼.self sR₂ Y′) V
    selfR Y′ V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (aself aR Y′))

    toL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : VarTo★ u) V
      → castˢ eL₁ (toW sL₁ Z eq t) V ≡ castˢ eL₂ (toW sL₂ (suc Z) eq t) V
    toL Z eq t V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (toW-≅ aL Z eq eq t))

    toR : ∀ Y′ {u} (eq : ν′ ‼ Y′ ≡ u) (t : VarTo★ u) V
      → castˢ eR₁ (toW sR₁ Y′ eq t) V ≡ castˢ eR₂ (toW sR₂ Y′ eq t) V
    toR Y′ eq t V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (toW-≅ aR Y′ eq eq t))

    fromL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : ★ToVar u) V
      → castˢ eL₁ (fromW sL₁ Z eq t) V
        ≡ castˢ eL₂ (fromW sL₂ (suc Z) eq t) V
    fromL Z eq t V =
      ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (fromW-≅ aL Z eq eq t))

    fromR : ∀ Y′ {u} (eq : ν′ ‼ Y′ ≡ u) (t : ★ToVar u) V
      → castˢ eR₁ (fromW sR₁ Y′ eq t) V
        ≡ castˢ eR₂ (fromW sR₂ Y′ eq t) V
    fromR Y′ eq t V =
      ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (fromW-≅ aR Y′ eq eq t))

  -- the source links X to Y, the target has X left-only
  VarI-extLink : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k {v′} (eq′ : ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′)
         → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
             (X⊑★ (only-here {Φ = Φt})) w δ₂s δ₂t
             (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
             (castˢ eR₂ (toW sR₂ Y eq′ t′)))
    → VarI (link Y Φs) (only Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extLink v nT) ↔-link-here () k
  VarI.selfP (VarI-extLink v nT) (↔-link {X = Z} {Y = Y′} x) (↔-only x′)
      k =
    CastRel-map d k w (vP (↔-link x) x) (uP x′ (↔-only x′)) (selfL Z)
      (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extLink v nT) ↔-link-here () k
  VarI.selfPL (VarI-extLink v nT) (↔-link {X = Z} x) (↔-only x′) k =
    CastRel-map d k w (vP (↔-link x) x) (uP x′ (↔-only x′)) (selfL Z)
      (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extLink v nT) (only-link {X = Z} o) (only-only o′) k =
    CastRel-map d k w (vO (only-link o) o) (uO o′ (only-only o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extLink v nT) ↔-link-here refl () eq′ t′ k
  VarI.toP (VarI-extLink v nT) (↔-link {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (vP (↔-link x) x) starT (toL Z eq t) (toR Y′ eq′ t′)
      (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extLink v nT) (only-link {X = Z} o) eq t k =
    CastRel-map d k w (vO (only-link o) o) starT (toL Z eq t) (λ V → refl)
      (VarI.toO v o eq t k)
  VarI.fromP (VarI-extLink v nT) (↔-only {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x (↔-only x))
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extLink v nT) only-here refl () k
  VarI.fromO (VarI-extLink v nT) (only-only {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o (only-only o))
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extLink v nT) ↔-link-here only-here eq′ t′ k =
    nT k eq′ t′
  VarI.genTo (VarI-extLink v nT) (↔-link {X = Z} {Y = Y′} x)
      (only-only o) eq′ t′ k =
    CastRel-map d k w (vP (↔-link x) x) (uO o (only-only o)) (selfL Z)
      (toR Y′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extLink v nT) (only-link {X = Z} o)
      (↔-only {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO (only-link o) o) (uP x (↔-only x)) (selfL Z)
      (fromR Y′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

  -- both link X to Y (the left cast alone, `LinkLL`, and `linkToLink`):
  -- the new variable's rows are `selfP`, `selfPL`
  VarI-extLL : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
         (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w δ₂s δ₂t
         (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
         (castˢ eR₂ (SubstEnv∼.self sR₂ Y)))
    → (∀ k → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
         (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w δ₂s δ₂t
         (castˢ eL₂ (SubstEnv∼.self sL₂ zero)) (λ V → V))
    → VarI (link Y Φs) (link Y Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extLL v nP nPL) ↔-link-here ↔-link-here k = nP k
  VarI.selfP (VarI-extLL v nP nPL) (↔-link {X = Z} {Y = Y′} x) (↔-link x′)
      k =
    CastRel-map d k w (vP (↔-link x) x) (uP x′ (↔-link x′)) (selfL Z)
      (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extLL v nP nPL) ↔-link-here ↔-link-here k = nPL k
  VarI.selfPL (VarI-extLL v nP nPL) (↔-link {X = Z} x) (↔-link x′) k =
    CastRel-map d k w (vP (↔-link x) x) (uP x′ (↔-link x′)) (selfL Z)
      (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extLL v nP nPL) (only-link {X = Z} o) (only-link o′) k =
    CastRel-map d k w (vO (only-link o) o) (uO o′ (only-link o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extLL v nP nPL) ↔-link-here refl () eq′ t′ k
  VarI.toP (VarI-extLL v nP nPL) (↔-link {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (vP (↔-link x) x) starT (toL Z eq t) (toR Y′ eq′ t′)
      (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extLL v nP nPL) (only-link {X = Z} o) eq t k =
    CastRel-map d k w (vO (only-link o) o) starT (toL Z eq t) (λ V → refl)
      (VarI.toO v o eq t k)
  VarI.fromP (VarI-extLL v nP nPL) ↔-link-here refl () eq′ t′ k
  VarI.fromP (VarI-extLL v nP nPL) (↔-link {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x (↔-link x))
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extLL v nP nPL) (only-link {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o (only-link o))
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extLL v nP nPL) (↔-link {X = Z} {Y = Y′} x)
      (only-link o) eq′ t′ k =
    CastRel-map d k w (vP (↔-link x) x) (uO o (only-link o)) (selfL Z)
      (toR Y′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extLL v nP nPL) (only-link {X = Z} o)
      (↔-link {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO (only-link o) o) (uP x (↔-link x)) (selfL Z)
      (fromR Y′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

  -- the flip: the source has X left-only, the target links it to Y
  VarI-extLinkF : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k {v′} (eq′ : ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
         → CastRel d k (X⊑★ (only-here {Φ = Φs}))
             (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w δ₂s δ₂t
             (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
             (castˢ eR₂ (fromW sR₂ Y eq′ t′)))
    → VarI (only Φs) (link Y Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extLinkF v nF) (↔-only {X = Z} {Y = Y′} x) (↔-link x′)
      k =
    CastRel-map d k w (vP (↔-only x) x) (uP x′ (↔-link x′)) (selfL Z)
      (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extLinkF v nF) (↔-only {X = Z} x) (↔-link x′) k =
    CastRel-map d k w (vP (↔-only x) x) (uP x′ (↔-link x′)) (selfL Z)
      (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extLinkF v nF) only-here () k
  VarI.selfO (VarI-extLinkF v nF) (only-only {X = Z} o) (only-link o′) k =
    CastRel-map d k w (vO (only-only o) o) (uO o′ (only-link o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extLinkF v nF) (↔-only {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (vP (↔-only x) x) starT (toL Z eq t) (toR Y′ eq′ t′)
      (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extLinkF v nF) only-here refl () k
  VarI.toO (VarI-extLinkF v nF) (only-only {X = Z} o) eq t k =
    CastRel-map d k w (vO (only-only o) o) starT (toL Z eq t) (λ V → refl)
      (VarI.toO v o eq t k)
  VarI.fromP (VarI-extLinkF v nF) ↔-link-here refl () eq′ t′ k
  VarI.fromP (VarI-extLinkF v nF) (↔-link {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x (↔-link x))
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extLinkF v nF) (only-link {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o (only-link o))
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extLinkF v nF) (↔-only {X = Z} {Y = Y′} x)
      (only-link o) eq′ t′ k =
    CastRel-map d k w (vP (↔-only x) x) (uO o (only-link o)) (selfL Z)
      (toR Y′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extLinkF v nF) only-here ↔-link-here eq′ t′ k =
    nF k eq′ t′
  VarI.genFrom (VarI-extLinkF v nF) (only-only {X = Z} o)
      (↔-link {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO (only-only o) o) (uP x (↔-link x)) (selfL Z)
      (fromR Y′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)
