module proof.LR.CaseGenGen where

-- File Charter:
--   * Case 1 of the cast lemma: a left `gen` against a right `gen`,
--     into a target `∀⊑∀` (X paired with the right's variable).
--     Example: both `gen ((Y!) ↦ (？Y)) : ★→★ ∼ ∀Y.Y→Y` on `ƛ y`.
--   * Both sides are values (`genValueL`).  At a clause of the target's
--     pair clause (a future w′, new names α and β), the producer tags α
--     by β with α's own leaf, `(just β , entryᴺ np)` (there is no source
--     clause to copy a tag from); both sides take `β-ν•` (`stepG`), and
--     the induction hypothesis is at the bodies, the source p weakened
--     past the new names on both sides (`wk-pairᴿ`).
--   * `hypGG`: the hypotheses under the binders.  The bound variable is
--     α against β, of mode `★∼X` on both sides, kept.  `？α` against
--     `？β` untag on both sides, or the left blames at another ground
--     (`fromKeptP`); flipped, `α!` against `β!` are values related at
--     `★` through α's tag (`toKeptP`).  The old variables are the
--     hypotheses' own (`VarI-extPG`, `Case7Pair.VarI-extP` at any modes
--     of the bound variables).

open import Data.Fin using (zero; suc; _≟_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_)
open import Data.Nat.Properties using (≤-trans; ≤′⇒≤; <⇒≤)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Vec using () renaming (_∷_ to _∷ᵛ_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (⌈_⌉ˢ; SealEnv; Sealed; kept; sealed⁺;
  sealed⁻; _‼ˢ_; flipˢ; keepˢ; tagVar; projVar)
import Coercion as C
open import CastTerms using (Term; Value; _⟨_⟩; _•; renameᵗᵐ; ⇑ᵗᵐ; _《_》;
  inj)
open import Reduction using (_—→_; tag-untag)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.EagerCast using (Eager; NotInst)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst using (wk-pairᴿ; renᵖ)
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps using (⊒-trans; pairW⊒; renameEntry-∘)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰ-resp; 𝒱-resp; Typedᴿ-≡;
  entry-≡)
open import proof.LR.Monotone using (𝒱-mono; 𝒱-down)
open import proof.LR.Expression using (ℰ-value; Typedᴿ-mono)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; stay; step)
open import proof.LR.IdentityCast using (fromℰ; selfP-id; selfPL-id)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★; 𝒱-ren; RenI;
  rl≡; rr≡; rleaf)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastSubst using (Agree; aself; agree-flip; ≅-sym)
open import proof.LR.CastSubst using (ig-gen)
open import proof.LR.CastLemma using (okR; igR; sealok-bind; rvN-pair)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; σR; eL;
  eR; starFree; starFreeR; var; varF; srcI; castˢ; EnvAt; evC; keepC;
  sealE; VarI; CastRel; CastRel-map; ★⊑★-at; toW; fromW; toW-≅; fromW-≅;
  ≅ᶜ-⟨⟩ˢ; CastHyp-↑; ren≡★; _⟪_⟫)
open import proof.LR.CastCases using (ℰ-blameStep)
open import proof.LR.CastCases2 using (castRen; ℰ-both)
open import proof.LR.CastCases3 using (StarView; tagged; starView;
  untagBad)
open import proof.LR.Case7Body using (wkAt; pair→𝒱)
open import proof.LR.Case7Pair using (δTP; δSP; δBP; δBP≈; srcPair≈;
  PreB-pair)
open import proof.LR.Case6Var using (PreB-⇑)
open import proof.LR.CaseLGen using (genValueL; stepG; genEnvAt; genAgree;
  star★)

------------------------------------------------------------------------
-- The new names, kept
------------------------------------------------------------------------

-- `★` values tagged at α and at β′, read through α's tag
tagStarP : ∀ d k w {Δ Δ′} {Φ : Corr Δ Δ′} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {α β′} {μ : Env∼ (ΔL w)} {g : μ ⊢ ＇ α ∼★} {μ′ : Env∼ (storeR w)}
    {g′ : μ′ ⊢ ＇ β′ ∼★} {W Wr}
  → tagRel d k w (tag w α) W
      (Wr ⟨ C._! ⦃ ＇ β′ ⦄ ⦃ g′ ⦄ (C.id (＇ β′)) ⦃ nonstar-X ⦄ ⟩)
  → 𝒱 d k (★⊑★ {Φ = Φ}) w δ
      (W ⟨ C._! ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
      (Wr ⟨ C._! ⦃ ＇ β′ ⦄ ⦃ g′ ⦄ (C.id (＇ β′)) ⦃ nonstar-X ⦄ ⟩)
tagStarP ≺ k w r = r
tagStarP ≻ zero w r = tt
tagStarP ≻ (suc j) w r = r

-- the tags at the new names, kept on both sides: values related at `★`
-- through α's tag
toKeptP : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φs ∋ X₀ ↔ Y₀) {α Y β′}
  → tag w α ≡ (just Y , leaf δs X₀) → toRenameᵗ (ιʷ w) β′ ≡ Y
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (xs : Sealed u v)
    (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X∼★ → ∀ {Ans}
  → ∀ {μ′ ν′ : Env∼ (storeR w)} (s′ : SealEnv μ′ ν′) {u′ v′}
    (xr : Sealed u′ v′) (eq′ : u′ ≡ X∼★) (νX′ : ν′ ‼ β′ ≡ v′) → v′ ≡ X∼★
  → ∀ {Ans′}
  → CastRel d k (X⊑Y x) (★⊑★ {Φ = Φt}) w δs δt
      (λ V → V ⟨ tagVar {X = α} s xs eq νX (id (＇ α)) Ans ⟩)
      (λ V → V ⟨ tagVar {X = β′} s′ xr eq′ νX′ (id (＇ β′)) Ans′ ⟩)
toKeptP d k w x {α} {β′ = β′} eqT eα s kept refl νX vX {nonstar-X} s′ kept
    refl νX′ vX′ {nonstar-X} vl vr a =
  ℰ-value d k ★⊑★ w
    (vl 《 inj ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = X∼★ᵍ (trans νX refl) ⦄
      ⦃ Gns = nonstar-X ⦄ 》)
    (vr 《 inj ⦃ Gᵍ = ＇ β′ ⦄ ⦃ G∼★ = X∼★ᵍ (trans νX′ refl) ⦄
      ⦃ Gns = nonstar-X ⦄ 》)
    (tagStarP d k w (subst (λ t → tagRel d k w t _ _) (sym eqT)
      (eα , from (𝒱-XY d k x w) a)))
toKeptP d k w x eqT eα s kept refl νX vX s′ sealed⁺ refl νX′ () vl vr a
toKeptP d k w x eqT eα s kept refl νX vX s′ sealed⁻ () νX′ vX′ vl vr a
toKeptP d k w x eqT eα s sealed⁺ refl νX () s′ xr eq′ νX′ vX′ vl vr a
toKeptP d k w x eqT eα s sealed⁻ () νX vX s′ xr eq′ νX′ vX′ vl vr a

-- the right's value tagged at β′, untagged in one step
untagR : ∀ d k w {E : Entry (ΔL w) (ΔR w)} {Y β′} {W Vr}
    {μ′ : Env∼ (storeR w)} {g : μ′ ⊢★∼ ＇ β′}
  → toRenameᵗ (ιʷ w) β′ ≡ Y
  → Value Vr → tagRel d k w (just Y , E) W Vr
  → Σ[ Wr ∈ Term (storeR w) ] (Value Wr × entry d k w E W Wr
      × (Vr ⟨ C.？_ ⦃ ＇ β′ ⦄ ⦃ g ⦄ (C.id (＇ β′)) ⦃ nonstar-X ⦄ ⟩ —→ Wr))
untagR d k w {g = g} eα (_《_》 {V = Wr} vW
    (inj ⦃ Gᵍ = ＇ Y′ ⦄ ⦃ G∼★ = g′ ⦄ ⦃ Gns = nonstar-X ⦄)) (eY , r)
    with toRenameᵗ-injective (ιʷ w) (trans eY (sym eα))
untagR d k w {g = g} eα (_《_》 {V = Wr} vW
    (inj ⦃ Gᵍ = ＇ Y′ ⦄ ⦃ G∼★ = g′ ⦄ ⦃ Gns = nonstar-X ⦄)) (eY , r)
    | refl =
  Wr , vW , r , tag-untag ⦃ G∼★ = g′ ⦄ ⦃ ★∼G = g ⦄ vW

-- `？α` against `？β′`: both untag, or the left blames
untagP : ∀ d j w {Δ Δ′} {Φt : Corr Δ Δ′}
    {δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φt ∋ X₀ ↔ Y₀) {α Y β′}
  → tag w α ≡ (just Y , leaf δt X₀) → toRenameᵗ (ιʷ w) β′ ≡ Y
  → ∀ {μ : Env∼ (ΔL w)} {g : μ ⊢★∼ ＇ α} {μ′ : Env∼ (storeR w)}
    {g′ : μ′ ⊢★∼ ＇ β′} {Vl Vr}
  → Value Vr → StarView d (suc j) w Vl Vr
  → ℰ d (suc j) (X⊑Y x) w δt
      (Vl ⟨ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
      (Vr ⟨ C.？_ ⦃ ＇ β′ ⦄ ⦃ g′ ⦄ (C.id (＇ β′)) ⦃ nonstar-X ⦄ ⟩)
untagP d j w x {α} eqT eα vr
    (tagged {Hᵍ = ＇ γ} {H∼★ = h₀} {Hns = nonstar-X} wv a)
    with γ ≟ α
untagP d j w x {α} eqT eα vr
    (tagged {Hᵍ = ＇ γ} {H∼★ = h₀} {Hns = nonstar-X} wv a) | no ne =
  ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ { refl → ne refl }))
untagP d j w x {α} eqT eα {g = g} {g′ = g′} vr
    (tagged {Hᵍ = ＇ .α} {H∼★ = h₀} {Hns = nonstar-X} wv a) | yes refl
    with untagR d (suc j) w {g = g′} eα vr
           (subst (λ t → tagRel d (suc j) w t _ _) eqT a)
untagP d j w x {α} eqT eα {g = g} {g′ = g′} vr
    (tagged {Hᵍ = ＇ .α} {H∼★ = h₀} {Hns = nonstar-X} wv a) | yes refl
    | Wr , vW , r , ut =
  ℰ-steps? d (suc j) (X⊑Y x) w
    (step (tag-untag ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = h₀ ⦄ ⦃ ★∼G = g ⦄
      ⦃ Gns = nonstar-X ⦄ wv))
    (step ut) wv vW (to (𝒱-XY d (suc j) x w) r)
untagP d j w x eqT eα vr (tagged {Hᵍ = ‵ ι} wv a) =
  ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ ()))
untagP d j w x eqT eα vr (tagged {Hᵍ = ★⇒★} wv a) =
  ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ ()))
untagP d j w x eqT eα vr (tagged {Hᵍ = ∀★} wv a) =
  ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ ()))

-- the projections at the new names, kept on both sides
fromKeptP : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φt ∋ X₀ ↔ Y₀)
    {α Y β′}
  → tag w α ≡ (just Y , leaf δt X₀) → toRenameᵗ (ιʷ w) β′ ≡ Y
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (xs : Sealed u v)
    (eq : u ≡ ★∼X) (νX : ν ‼ α ≡ v) → v ≡ ★∼X → ∀ {Bns}
  → ∀ {μ′ ν′ : Env∼ (storeR w)} (s′ : SealEnv μ′ ν′) {u′ v′}
    (xr : Sealed u′ v′) (eq′ : u′ ≡ ★∼X) (νX′ : ν′ ‼ β′ ≡ v′) → v′ ≡ ★∼X
  → ∀ {Bns′}
  → CastRel d k (★⊑★ {Φ = Φs}) (X⊑Y x) w δs δt
      (λ V → V ⟨ projVar {X = α} s xs eq νX (id (＇ α)) Bns ⟩)
      (λ V → V ⟨ projVar {X = β′} s′ xr eq′ νX′ (id (＇ β′)) Bns′ ⟩)
fromKeptP d zero w x eqT eα s xs eq νX vX s′ xr eq′ νX′ vX′ vl vr a =
  ℰ-zero d (X⊑Y x) w
fromKeptP d (suc j) w x eqT eα s kept refl νX vX {nonstar-X} s′ kept refl
    νX′ vX′ {nonstar-X} vl vr a =
  untagP d j w x eqT eα vr (starView d (suc j) w vl (star★ d j w a))
fromKeptP d (suc j) w x eqT eα s kept refl νX vX s′ sealed⁻ refl νX′ ()
    vl vr a
fromKeptP d (suc j) w x eqT eα s kept refl νX vX s′ sealed⁺ () νX′ vX′
    vl vr a
fromKeptP d (suc j) w x eqT eα s sealed⁻ refl νX () s′ xr eq′ νX′ vX′
    vl vr a
fromKeptP d (suc j) w x eqT eα s sealed⁺ () νX vX s′ xr eq′ νX′ vX′
    vl vr a

------------------------------------------------------------------------
-- VarI under one more paired variable on both sides, at any modes
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {v v′ : Var∼} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (v ∷ᵛ ν) νL₂ σL₂}
    {sR₂ : SubstEnv∼ (v′ ∷ᵛ ν′) νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    vP : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) {m V V′}
      → 𝒱 d m (X⊑Y (↔-pair x)) w δ₂s V V′ → 𝒱 d m (X⊑Y x) w δ₁s V V′
    vP x a = to (𝒱-XY d _ x w)
      (entry-≡ d _ w (sym (lvs _)) (from (𝒱-XY d _ (↔-pair x) w) a))

    uP : ∀ {Z Y′} (x : Φt ∋ Z ↔ Y′) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑Y x) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑Y (↔-pair x)) w′ (δ₂t ↑ᴵ e) V V′
    uP x w′ e a = to (𝒱-XY d _ (↔-pair x) w′)
      (entry-≡ d _ w′ (cong (renameEntry (ρL e) (ρR e)) (lvt _))
        (from (𝒱-XY d _ x w′) a))

    vO : ∀ {Z} (o : Φs ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ (only-pair o)) w δ₂s V V′ → 𝒱 d m (X⊑★ o) w δ₁s V V′
    vO o a = to (𝒱-X★ d _ o w)
      (entry-≡ d _ w (sym (lvs _)) (from (𝒱-X★ d _ (only-pair o) w) a))

    uO : ∀ {Z} (o : Φt ∋ Z only) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑★ o) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑★ (only-pair o)) w′ (δ₂t ↑ᴵ e) V V′
    uO o w′ e a = to (𝒱-X★ d _ (only-pair o) w′)
      (entry-≡ d _ w′ (cong (renameEntry (ρL e) (ρR e)) (lvt _))
        (from (𝒱-X★ d _ o w′) a))

    selfL : ∀ Z V → castˢ eL₁ (SubstEnv∼.self sL₁ Z) V
      ≡ castˢ eL₂ (SubstEnv∼.self sL₂ (suc Z)) V
    selfL Z V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (aself aL Z))

    selfR : ∀ Y V → castˢ eR₁ (SubstEnv∼.self sR₁ Y) V
      ≡ castˢ eR₂ (SubstEnv∼.self sR₂ (suc Y)) V
    selfR Y V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (aself aR Y))

    toL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : VarTo★ u) V
      → castˢ eL₁ (toW sL₁ Z eq t) V ≡ castˢ eL₂ (toW sL₂ (suc Z) eq t) V
    toL Z eq t V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (toW-≅ aL Z eq eq t))

    toR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : VarTo★ u) V
      → castˢ eR₁ (toW sR₁ Y eq t) V ≡ castˢ eR₂ (toW sR₂ (suc Y) eq t) V
    toR Y eq t V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (toW-≅ aR Y eq eq t))

    fromL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : ★ToVar u) V
      → castˢ eL₁ (fromW sL₁ Z eq t) V
        ≡ castˢ eL₂ (fromW sL₂ (suc Z) eq t) V
    fromL Z eq t V =
      ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (fromW-≅ aL Z eq eq t))

    fromR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : ★ToVar u) V
      → castˢ eR₁ (fromW sR₁ Y eq t) V
        ≡ castˢ eR₂ (fromW sR₂ (suc Y) eq t) V
    fromR Y eq t V =
      ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (fromW-≅ aR Y eq eq t))

  VarI-extPG : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt}))
         w δ₂s δ₂t (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
         (castˢ eR₂ (SubstEnv∼.self sR₂ zero)))
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt}))
         w δ₂s δ₂t (castˢ eL₂ (SubstEnv∼.self sL₂ zero)) (λ V → V))
    → (∀ k {u u′} (eq : v ≡ u) (t : VarTo★ u) (eq′ : v′ ≡ u′)
         (t′ : VarTo★ u′)
         → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (★⊑★ {Φ = pair Φt})
             w δ₂s δ₂t (castˢ eL₂ (toW sL₂ zero eq t))
             (castˢ eR₂ (toW sR₂ zero eq′ t′)))
    → (∀ k {u u′} (eq : v ≡ u) (t : ★ToVar u) (eq′ : v′ ≡ u′)
         (t′ : ★ToVar u′)
         → CastRel d k (★⊑★ {Φ = pair Φs}) (X⊑Y (↔-here {Φ = Φt}))
             w δ₂s δ₂t (castˢ eL₂ (fromW sL₂ zero eq t))
             (castˢ eR₂ (fromW sR₂ zero eq′ t′)))
    → VarI (pair Φs) (pair Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extPG v nP nPL nT nF) ↔-here ↔-here k = nP k
  VarI.selfP (VarI-extPG v nP nPL nT nF) (↔-pair {X = Z} {Y = Y′} x)
      (↔-pair x′) k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (selfR Y′)
      (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extPG v nP nPL nT nF) ↔-here ↔-here k = nPL k
  VarI.selfPL (VarI-extPG v nP nPL nT nF) (↔-pair {X = Z} x) (↔-pair x′)
      k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (λ V → refl)
      (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extPG v nP nPL nT nF) (only-pair {X = Z} o)
      (only-pair o′) k =
    CastRel-map d k w (vO o) (uO o′) (selfL Z) (λ V → refl)
      (VarI.selfO v o o′ k)
  VarI.toP (VarI-extPG v nP nPL nT nF) ↔-here eq t eq′ t′ k =
    nT k eq t eq′ t′
  VarI.toP (VarI-extPG v nP nPL nT nF) (↔-pair {X = Z} {Y = Y′} x) eq t
      eq′ t′ k =
    CastRel-map d k w (vP x) (λ w′ e a → ★⊑★-at d _ w′ a)
      (toL Z eq t) (toR Y′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extPG v nP nPL nT nF) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (vO o) (λ w′ e a → ★⊑★-at d _ w′ a)
      (toL Z eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extPG v nP nPL nT nF) ↔-here eq t eq′ t′ k =
    nF k eq t eq′ t′
  VarI.fromP (VarI-extPG v nP nPL nT nF) (↔-pair {X = Z} {Y = Y′} x) eq t
      eq′ t′ k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x)
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extPG v nP nPL nT nF) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o)
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extPG v nP nPL nT nF) ↔-here () eq′ t′ k
  VarI.genTo (VarI-extPG v nP nPL nT nF) (↔-pair {X = Z} {Y = Y′} x)
      (only-pair o) eq′ t′ k =
    CastRel-map d k w (vP x) (uO o) (selfL Z) (toR Y′ eq′ t′)
      (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extPG v nP nPL nT nF) (only-pair {X = Z} o)
      (↔-pair {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO o) (uP x) (selfL Z) (fromR Y′ eq′ t′)
      (VarI.genFrom v o x eq′ t′ k)

------------------------------------------------------------------------
-- The hypotheses under the two `gen` binders
------------------------------------------------------------------------

-- α's tag: β, with α's own leaf
tP : (w : World) (np : NewPair w) → Tag (suc (ΔL w)) (ΔRᴺ np)
tP w np = just (βᴺ np) , entryᴺ np

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (np : NewPair w) where

  private
    t = tP w np

    W₀ : World
    W₀ = pairW w np t

  hypGG : CastHyp (pair Φs) (pair Φt) d W₀ (δBP h np t) (genᵐ ν)
    (genᵐ ν′)
  hypGG = record
    { sL = gen-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = extsᵗ (σR h)
    ; sR = gen-SubstEnv∼ (sR h)
    ; eR = keepˢ (eR h)
    ; ls = leaf (δSP h np t)
    ; starFree = λ
        { zero ne ()
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = λ
        { zero ne ()
        ; (suc Y) ne eq → starFreeR h Y ne (ren≡★ suc eq) }
    ; okR = sealok-bind (okR h)
    ; igR = ig-gen (igR h)
    ; rvN = λ { (inj₁ (rv-pair y)) → rvN-pair h np t ★∼X (inj₁ y)
              ; (inj₂ (rv-pair y)) → rvN-pair h np t ★∼X (inj₂ y) }
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ W₀)
        (kL : EnvAt (ρL e‴) (genᵐ (CastHyp.νL h)) (genᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (genᵐ (CastHyp.νR h)) (genᵐ (CastHyp.νCR h)))
      where

      E : w‴ ⊒ w
      E = ⊒-trans e‴ (pairW⊒ w np t)

      kL₁ = genEnvAt (ρL E) (wkAt (ρL e‴)) kL
      kR₁ = genEnvAt (ρS E) (wkAt (ρS e‴)) kR
      aL = genAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)
      aR = genAgree (ρS E) (wkAt (ρS e‴)) kR (sR h)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
        ≡ leaf ((δBP h np t ⟪ leaf (δSP h np t) ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np)
        (CastHyp.ls h Z))

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δBP h np t ↑ᴵ e‴) (suc Z)
      lvt Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) (leaf δ Z))

      -- the new names in w‴
      α = toRenameᵗ (ρL e‴) zero
      β′ = toRenameᵗ (ρS e‴) zero

      eα : toRenameᵗ (ιʷ w‴) β′ ≡ renameVar (ρR e‴) (βᴺ np)
      eα = sym (coh e‴ zero)

      vF : flipᵐ (evC kL) ‼ α ≡ X∼★
      vF = trans (flipᵐ-‼ (evC kL) α) (cong flipVar∼ (keepC kL zero))

      vF′ : flipᵐ (evC kR) ‼ β′ ≡ X∼★
      vF′ = trans (flipᵐ-‼ (evC kR) β′) (cong flipVar∼ (keepC kR zero))

      var₂ = VarI-extPG d w‴ lvs lvt aL aR (var h E kL₁ kR₁)
        (λ k → selfP-id d k ↔-here ↔-here w‴ refl)
        (λ k → selfPL-id d k ↔-here ↔-here w‴ refl)
        (λ k → λ { refl () eq′ t′ })
        (λ k → λ { refl from★-dynamic refl from★-dynamic →
          fromKeptP d k w‴ ↔-here (tags≡ e‴ zero) eα (sealE kL)
            (sealE kL ‼ˢ α) _ refl (keepC kL zero) (sealE kR)
            (sealE kR ‼ˢ β′) _ refl (keepC kR zero) })

      varF₂ = VarI-extPG d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)
        (λ k → selfP-id d k ↔-here ↔-here w‴ refl)
        (λ k → selfPL-id d k ↔-here ↔-here w‴ refl)
        (λ k → λ { refl to★-dynamic refl to★-dynamic →
          toKeptP d k w‴ ↔-here (tags≡ e‴ zero) eα (flipˢ (sealE kL))
            (flipˢ (sealE kL) ‼ˢ α) _ refl vF (flipˢ (sealE kR))
            (flipˢ (sealE kR) ‼ˢ β′) _ refl vF′ })
        (λ k → λ { refl () eq′ t′ })

------------------------------------------------------------------------
-- Case 1
------------------------------------------------------------------------

module MainGG {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C′ : Ty Δ′} {D : Ty (suc Δ′)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★) (ih : CastCase c c′)
    (d : Dir) {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′)
    (r₁ : pair Φt ⊢ B ⊑ D) (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (δr δ) (σR h) C′)
    (preA : PreB w (δr δ) (σR h) (`∀ D))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (tyR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  cG = (gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★
  cG′ = (gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c′) C≢★

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) cG) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) cG′) Vr

  module Clause {n} (a : 𝒱 d n p w (srcI h) Vl Vr) {w′} (e : w′ ⊒ w)
      {n′} (le : n′ ≤′ n) (np : NewPair w′) where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
    t = tP w′ np
    W₀ = pairW w′ np t
    h₂ = hypGG h′ np

    RI : RenI (wk-pairᴿ {Ψ = Φs}) (srcI h′ ↑ᴾ np) (δSP h′ np t)
    rl≡ RI X = refl
    rr≡ RI Y = refl
    rleaf RI X = refl

    -- the source, weakened past the new names
    src : ∀ {s} → s ≤ n′
      → 𝒱 d s (renᵖ wk-pairᴿ p) W₀ (srcI h₂) (⇑ᵗᵐ Vl′) (⇑ᵗᵐ Vr′)
    src {s} s≤ =
      𝒱-resp d s (renᵖ wk-pairᴿ p) W₀ (srcPair≈ h′ np t)
        (to (𝒱-ren d s wk-pairᴿ p W₀ RI)
          (𝒱-mono d s p (pairW⊒ w′ np t)
            (𝒱-mono d s p e (𝒱-down d (≤-trans s≤ (≤′⇒≤ le)) p w a))))

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) (⇑ᵗ C′)) (⇑ᵗᵐ Vr′)
    typedH = Typedᴿ-≡
      (trans (renameᵗ-subst (toRenameᵗ (ρᴺ np)) (δr (δ ↑ᴵ e)) C′)
        (sym (substᵗ-rename (δr (δBP h′ np t)) suc C′)))
      (Typedᴿ-mono (pairW⊒ w′ np t)
        (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′)
          (Typedᴿ-mono e tyR)))

    K : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δBP h′ np t)
          (castˢ (eL h₂) (subst∼ (sL h₂) c) (⇑ᵗᵐ Vl′))
          (castˢ (eR h₂) (subst∼ (sR h₂) c′) (⇑ᵗᵐ Vr′))
    K {s} s≤ =
      ih d s (renᵖ wk-pairᴿ p) r₁ W₀ h₂
        (PreB-⇑ np t (PreB-↑ preC e))
        (PreB-pair h′ np t (PreB-↑ preA e))
        (renameᵗᵐ-preserves-Value wk↪ᵗ vl′)
        (renameᵗᵐ-preserves-Value wk↪ᵗ vr′) (typedH , src s≤)

    body : ℰ d n′ r₁ W₀ (δTP h′ np t)
      (castˢ (eL h′) (subst∼ (sL h′) cG) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) cG′) Vr′ •)
    body =
      ℰ-both d n′ r₁ W₀ (stepG c A≢★ (sL h′) (eL h′) vl′)
        (stepG c′ C≢★ (sR h′) (eR h′) vr′)
        (λ s< → ℰ-resp d _ r₁ W₀ (δBP≈ h′ np t) (K (<⇒≤ s<)))

    out : Σ[ t′ ∈ Tag (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t′)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
          (extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np)
            ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr •)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) cG Vl′)))
      (sym (cong _• (castRen (ρS e) (sR h) (eR h) cG′ Vr′)))
      (fromℰ d le r₁ W₀ body)

-- case 1: a left `gen` against a right `gen`, into `∀⊑∀`
caseGenGen : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C′ : Ty Δ′} {D : Ty (suc Δ′)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → Eager c → NotInst c
  → (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★) → Eager c′ → NotInst c′
  → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′) (r₁ : pair Φt ⊢ B ⊑ D) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n (∀⊑∀ r₁) w δ (castˢ (eL h) (subst∼ (sL h) ((gen c) A≢★)) Vl)
      (castˢ (eR h) (subst∼ (sR h) ((gen c′) C≢★)) Vr)
caseGenGen c A≢★ ec ni c′ C≢★ ec′ ni′ ih p r₁ d n w h pC pA vl vr
    (ty , a) =
  ℰ-value d n (∀⊑∀ r₁) w (genValueL c A≢★ ec ni (sL h) (eL h) vl)
    (genValueL c′ C≢★ ec′ ni′ (sR h) (eR h) vr)
    (pair→𝒱 d n r₁ w (λ e le np →
      MainGG.Clause.out c A≢★ c′ C≢★ ih d p r₁ w h pC pA vl vr ty a e le
        np))
