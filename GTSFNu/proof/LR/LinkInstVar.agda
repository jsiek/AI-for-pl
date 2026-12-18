module proof.LR.LinkInstVar where

-- File Charter:
--   * The cast lemma at the variables under one more left variable of
--     any mode v that is linked to an existing right variable Y on one
--     side and left-only on the other (option Q,
--     notes/step2-q-check.md): `VarI-extLinkV` (source linked, target
--     left-only) and its flip `VarI-extLinkFV`.  They generalize
--     `proof.LR.VarILink`'s `VarI-extLink` and `VarI-extLinkF` (mode
--     `X∼X`) to the modes of a left `inst` (`X∼★`) and a left `gen`
--     (`★∼X`), where the new variable also has a tag or a projection.
--   * The new variable's rows that are not empty are premises: `genTo`
--     (`id α` against `Y!`), `toP` (`α!` against `Y!`) and `fromO`
--     (`？α` alone) in `VarI-extLinkV`; `genFrom`, `fromP` and `toO` in
--     the flip.  Example (`proof.LR.LinkInst`): left `inst`, α sealed,
--     `toP` is `α ♭` against `β ♭`, both undoing the link entry's seals.
--     The old variables move as in `VarI-ext` (`proof.LR.CastLemma`).

open import Data.Fin using (zero; suc)
open import Data.Nat using (suc)
open import Data.Vec using () renaming (_∷_ to _∷ᵛ_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong)

open import Types
open import Consistency
open import Coercion using (SealEnv)
open import CastTerms using (Term)
open import proof.LR.Precision
open import proof.LR.Desc using (renameEntry)
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.InterpProps using (entry-≡)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.CastSubst using (Agree; aself; ≅-sym)
open import proof.LR.CastLemma using (castˢ; VarI; CastRel; CastRel-map;
  ★⊑★-at; toW; fromW; toW-≅; fromW-≅; ≅ᶜ-⟨⟩ˢ)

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
    {δ₂s δ₂t : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {v : Var∼}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ σR₂ : Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (v ∷ᵛ ν) νL₂ σL₂} {sR₂ : SubstEnv∼ ν′ νR₂ σR₂}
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
  VarI-extLinkV : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k {v′} (eq′ : ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′)
         → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
             (X⊑★ (only-here {Φ = Φt})) w δ₂s δ₂t
             (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
             (castˢ eR₂ (toW sR₂ Y eq′ t′)))
    → (∀ k {u} (eq : v ≡ u) (t : VarTo★ u) {v′} (eq′ : ν′ ‼ Y ≡ v′)
         (t′ : VarTo★ v′)
         → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
             (★⊑★ {Φ = only Φt}) w δ₂s δ₂t
             (castˢ eL₂ (toW sL₂ zero eq t))
             (castˢ eR₂ (toW sR₂ Y eq′ t′)))
    → (∀ k {u} (eq : v ≡ u) (t : ★ToVar u)
         → CastRel d k (★⊑★ {Φ = link Y Φs}) (X⊑★ (only-here {Φ = Φt}))
             w δ₂s δ₂t (castˢ eL₂ (fromW sL₂ zero eq t)) (λ V → V))
    → VarI (link Y Φs) (only Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extLinkV v nT nTP nFO) ↔-link-here () k
  VarI.selfP (VarI-extLinkV v nT nTP nFO) (↔-link {X = Z} {Y = Y′} x)
      (↔-only x′) k =
    CastRel-map d k w (vP (↔-link x) x) (uP x′ (↔-only x′)) (selfL Z)
      (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extLinkV v nT nTP nFO) ↔-link-here () k
  VarI.selfPL (VarI-extLinkV v nT nTP nFO) (↔-link {X = Z} x) (↔-only x′)
      k =
    CastRel-map d k w (vP (↔-link x) x) (uP x′ (↔-only x′)) (selfL Z)
      (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extLinkV v nT nTP nFO) (only-link {X = Z} o)
      (only-only o′) k =
    CastRel-map d k w (vO (only-link o) o) (uO o′ (only-only o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extLinkV v nT nTP nFO) ↔-link-here eq t eq′ t′ k =
    nTP k eq t eq′ t′
  VarI.toP (VarI-extLinkV v nT nTP nFO) (↔-link {X = Z} {Y = Y′} x) eq t
      eq′ t′ k =
    CastRel-map d k w (vP (↔-link x) x) starT (toL Z eq t) (toR Y′ eq′ t′)
      (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extLinkV v nT nTP nFO) (only-link {X = Z} o) eq t k =
    CastRel-map d k w (vO (only-link o) o) starT (toL Z eq t) (λ V → refl)
      (VarI.toO v o eq t k)
  VarI.fromP (VarI-extLinkV v nT nTP nFO) (↔-only {X = Z} {Y = Y′} x) eq t
      eq′ t′ k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x (↔-only x))
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extLinkV v nT nTP nFO) only-here eq t k = nFO k eq t
  VarI.fromO (VarI-extLinkV v nT nTP nFO) (only-only {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o (only-only o))
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extLinkV v nT nTP nFO) ↔-link-here only-here eq′ t′ k =
    nT k eq′ t′
  VarI.genTo (VarI-extLinkV v nT nTP nFO) (↔-link {X = Z} {Y = Y′} x)
      (only-only o) eq′ t′ k =
    CastRel-map d k w (vP (↔-link x) x) (uO o (only-only o)) (selfL Z)
      (toR Y′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extLinkV v nT nTP nFO) (only-link {X = Z} o)
      (↔-only {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO (only-link o) o) (uP x (↔-only x)) (selfL Z)
      (fromR Y′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

  -- the flip: the source has X left-only, the target links it to Y
  VarI-extLinkFV : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k {v′} (eq′ : ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
         → CastRel d k (X⊑★ (only-here {Φ = Φs}))
             (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w δ₂s δ₂t
             (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
             (castˢ eR₂ (fromW sR₂ Y eq′ t′)))
    → (∀ k {u} (eq : v ≡ u) (t : ★ToVar u) {v′} (eq′ : ν′ ‼ Y ≡ v′)
         (t′ : ★ToVar v′)
         → CastRel d k (★⊑★ {Φ = only Φs})
             (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w δ₂s δ₂t
             (castˢ eL₂ (fromW sL₂ zero eq t))
             (castˢ eR₂ (fromW sR₂ Y eq′ t′)))
    → (∀ k {u} (eq : v ≡ u) (t : VarTo★ u)
         → CastRel d k (X⊑★ (only-here {Φ = Φs})) (★⊑★ {Φ = link Y Φt})
             w δ₂s δ₂t (castˢ eL₂ (toW sL₂ zero eq t)) (λ V → V))
    → VarI (only Φs) (link Y Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extLinkFV v nF nFP nTO) (↔-only {X = Z} {Y = Y′} x)
      (↔-link x′) k =
    CastRel-map d k w (vP (↔-only x) x) (uP x′ (↔-link x′)) (selfL Z)
      (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extLinkFV v nF nFP nTO) (↔-only {X = Z} x) (↔-link x′)
      k =
    CastRel-map d k w (vP (↔-only x) x) (uP x′ (↔-link x′)) (selfL Z)
      (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extLinkFV v nF nFP nTO) only-here () k
  VarI.selfO (VarI-extLinkFV v nF nFP nTO) (only-only {X = Z} o)
      (only-link o′) k =
    CastRel-map d k w (vO (only-only o) o) (uO o′ (only-link o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extLinkFV v nF nFP nTO) (↔-only {X = Z} {Y = Y′} x) eq t
      eq′ t′ k =
    CastRel-map d k w (vP (↔-only x) x) starT (toL Z eq t) (toR Y′ eq′ t′)
      (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extLinkFV v nF nFP nTO) only-here eq t k = nTO k eq t
  VarI.toO (VarI-extLinkFV v nF nFP nTO) (only-only {X = Z} o) eq t k =
    CastRel-map d k w (vO (only-only o) o) starT (toL Z eq t) (λ V → refl)
      (VarI.toO v o eq t k)
  VarI.fromP (VarI-extLinkFV v nF nFP nTO) ↔-link-here eq t eq′ t′ k =
    nFP k eq t eq′ t′
  VarI.fromP (VarI-extLinkFV v nF nFP nTO) (↔-link {X = Z} {Y = Y′} x) eq
      t eq′ t′ k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x (↔-link x))
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extLinkFV v nF nFP nTO) (only-link {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o (only-link o))
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extLinkFV v nF nFP nTO) (↔-only {X = Z} {Y = Y′} x)
      (only-link o) eq′ t′ k =
    CastRel-map d k w (vP (↔-only x) x) (uO o (only-link o)) (selfL Z)
      (toR Y′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extLinkFV v nF nFP nTO) only-here ↔-link-here eq′ t′
      k = nF k eq′ t′
  VarI.genFrom (VarI-extLinkFV v nF nFP nTO) (only-only {X = Z} o)
      (↔-link {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO (only-only o) o) (uP x (↔-link x)) (selfL Z)
      (fromR Y′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)
