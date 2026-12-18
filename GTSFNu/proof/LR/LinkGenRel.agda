module proof.LR.LinkGenRel where

-- File Charter:
--   * The new variable's rows for `proof.LR.LinkGen` (a left `gen` into
--     a target `∀⊑ᴸ`, option Q of notes/step2-q-check.md).  The left's
--     new name α has mode `★∼X`, kept: its casts really tag and untag.
--     The target's link entry `E = seals α Xs (rseal β ∷ Ys) c` is
--     given by the link clause; α's tag is E without its right seal,
--     `(nothing , seals α Xs Ys c)`.  Example: E =
--     `seals α [] [rseal β] (ι⊑★)`, values `3 ⟨α♯⟩` against
--     `3 ⟨ℕ!⟩ ⟨β♯⟩`; α's tag relates `3 ⟨α♯⟩` to `3 ⟨ℕ!⟩`.
--   * `toKeptLink`: `α!` against the right's unseal `β ♭` (Y's `Y!`),
--     from E into `★`: the tagged left value is read through α's tag.
--     `fromKeptLink`: `？α` against the right's seal `β ♯` (Y's `？Y`),
--     from `★` into E: the untag gives back the tag's entry, and the
--     right's seal is E's right seal.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc; _≟_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Vec using (Vec; lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
import Coercion as C
open import Coercion using (SealEnv; Sealed; kept; sealed⁺; sealed⁻;
  tagVar; projVar)
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; ƛ_; Λ_; $; seal;
  inj; fun; all; νᵥ)
open import Reduction using (tag-untag)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.InterpProps using (entry-≡)
open import proof.LR.Expression using (ℰ-stepR; ℰ-value)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; step; stay)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY)
open import proof.LR.CastLemma using (CastRel; ren≡★)
open import proof.LR.CastCases using (ℰ-blameStep)
open import proof.LR.CastCases3 using (StarView; tagged; starView; untagBad)
open import proof.LR.CaseLGen using (tagStar; star★)
open import proof.LR.Case6Var using (entry-out; unsealStep; toLater; 𝒱→G)
open import proof.LR.LemmaL using (rightStar)

------------------------------------------------------------------------
-- `α!` against `β ♭`
------------------------------------------------------------------------

private
  -- after the right's unseal step, the tagged left value is read
  -- through α's tag
  tkFin : ∀ d k w {Δ Δ′} {Ψ : Corr Δ Δ′} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {α Xs β} Ys (c : Desc (ΔL w) (ΔR w))
    → RightStar Ys c → tag w α ≡ (nothing , seals α Xs Ys c)
    → ∀ {Y Y′ R′} → Y′ ≡ Y → R′ ≡ ★
    → ∀ {μ ν μ₀ : Env∼ (storeR w)} (s : SealEnv μ ν) {u v}
      (x : Sealed u v) (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯
    → ∀ {Ans} {μL : Env∼ (ΔL w)} {g : μL ⊢ ＇ α ∼★} {Vl U W}
      ⦃ m : μ₀ ‼ Y′ ≡ X♯ ⦄
    → Value (Vl ⟨ C._! ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
    → Value W
    → peelR d k w (modeOf d (rseal β ∷ Ys)) Ys c U W
    → (∀ {n′ Ys′ Vr′} → peelR d n′ w (modeOf d Ys′) Ys′ c U Vr′
         → entry d n′ w (seals α Xs Ys′ c) Vl Vr′)
    → ℰ d k (★⊑★ {Φ = Ψ}) w δ
        (Vl ⟨ C._! ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
        ((W ⟨ C._♯_ {μ = μ₀} Y′ R′ ⦃ m ⦄ ⟩)
          ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩)
  tkFin ≺ k w {Ψ = Ψ} {δ} {α = α} Ys c rs eqT refl refl s x eq νY vX {μL = μL}
      {g = g} vl vW pr back =
    ℰ-steps? ≺ k ★⊑★ w stay (step (unsealStep s x eq νY vX vW)) vl vW
      (tagStar ≺ k w {Φ = Ψ} {δ} {α} {μL} {g}
        (subst (λ tg → tagRel ≺ k w tg _ _) (sym eqT)
        (back pr)))
  tkFin ≻ k w {Ψ = Ψ} {δ} {α = α} (W₀ ∷ Ys) c rs eqT refl refl s x eq νY vX {μL
      = μL} {g = g} vl vW pr back =
    ℰ-steps? ≻ k ★⊑★ w stay (step (unsealStep s x eq νY vX vW)) vl vW
      (tagStar ≻ k w {Φ = Ψ} {δ} {α} {μL} {g}
        (subst (λ tg → tagRel ≻ k w tg _ _) (sym eqT)
        (back pr)))
  tkFin ≻ zero w [] (desc q env envR) refl eqT refl refl s x eq νY vX {μL = μL}
      {g = g} vl vW pr back =
    ℰ-zero ≻ ★⊑★ w
  tkFin ≻ (suc j) w {Ψ = Ψ} {δ} {α = α} [] (desc q env envR) refl eqT refl refl
      s x eq νY vX {μL = μL} {g = g} vl vW pr back =
    ℰ-stepR ≻ j ★⊑★ w (unsealStep s x eq νY vX vW)
      (ℰ-value ≻ j ★⊑★ w vl vW
        (tagStar ≻ j w {Φ = Ψ} {δ} {α} {μL} {g}
          (subst (λ tg → tagRel ≻ j w tg _ _) (sym eqT)
          (back (𝒱→G q j w pr)))))

-- `toP` at the new name: the left's tag against the right's unseal
toKeptLink : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φs ∋ X₀ ↔ Y₀)
    {α β Xs Ys} {c : Desc (ΔL w) (ΔR w)}
  → RightStar Ys c → tag w α ≡ (nothing , seals α Xs Ys c)
  → leaf δs X₀ ≡ seals α Xs (rseal β ∷ Ys) c
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (xs : Sealed u v)
    (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X∼★ → ∀ {Ans}
  → ∀ {μ′ ν′ : Env∼ (storeR w)} (s′ : SealEnv μ′ ν′) {u′ v′}
    (xr : Sealed u′ v′) (eq′ : u′ ≡ X∼★) (νY : ν′ ‼ Y ≡ v′) → v′ ≡ X♯
  → ∀ {Ans′}
  → CastRel d k (X⊑Y x) (★⊑★ {Φ = Φt}) w δs δt
      (λ V → V ⟨ tagVar {X = α} s xs eq νX (id (＇ α)) Ans ⟩)
      (λ V → V ⟨ tagVar {X = Y} s′ xr eq′ νY (id (＇ Y)) Ans′ ⟩)
toKeptLink d k w x {Ys = Ys} {c} rs eqT lq αeq s kept refl νX vX
    {nonstar-X} s′ xr eq′ νY vY vl (vW 《 seal 》) a =
  tkFin d k w Ys c rs eqT
    (toRenameᵗ-injective (ιʷ w) (trans (proj₁ (proj₁ (proj₁ (proj₂ o′))))
      (sym αeq)))
    (ren≡★ (toRenameᵗ (ιʷ w))
      (trans (proj₂ (proj₁ (proj₁ (proj₂ o′)))) (rightStar Ys c rs)))
    s′ xr eq′ νY vY
    (vl 《 inj ⦃ Gᵍ = ＇ _ ⦄ ⦃ G∼★ = X∼★ᵍ (trans νX refl) ⦄
      ⦃ Gns = nonstar-X ⦄ 》) vW
    (proj₂ (proj₁ (proj₂ o′))) (proj₂ (proj₂ o′))
  where
  o′ = entry-out d k w c vl (entry-≡ d k w lq (from (𝒱-XY d k x w) a))
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (ƛ N) a
    with entry-out d k w c vl (entry-≡ d k w lq (from (𝒱-XY d k x w) a))
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (ƛ N) a | U , () , back
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (Λ v) a
    with entry-out d k w c vl (entry-≡ d k w lq (from (𝒱-XY d k x w) a))
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (Λ v) a | U , () , back
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl ($ κ) a
    with entry-out d k w c vl (entry-≡ d k w lq (from (𝒱-XY d k x w) a))
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl ($ κ) a | U , () , back
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (vW 《 inj 》) a
    with entry-out d k w c vl (entry-≡ d k w lq (from (𝒱-XY d k x w) a))
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (vW 《 inj 》) a | U , (() , pr) , back
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (vW 《 fun 》) a
    with entry-out d k w c vl (entry-≡ d k w lq (from (𝒱-XY d k x w) a))
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (vW 《 fun 》) a | U , (() , pr) , back
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (vW 《 all 》) a
    with entry-out d k w c vl (entry-≡ d k w lq (from (𝒱-XY d k x w) a))
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (vW 《 all 》) a | U , (() , pr) , back
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (vW 《 νᵥ ne gs 》) a
    with entry-out d k w c vl (entry-≡ d k w lq (from (𝒱-XY d k x w) a))
toKeptLink d k w x {c = c} rs eqT lq αeq s kept refl νX vX s′ xr eq′ νY vY
    vl (vW 《 νᵥ ne gs 》) a | U , (() , pr) , back
toKeptLink d k w x rs eqT lq αeq s sealed⁺ refl νX () s′ xr eq′ νY vY vl
  vr a
toKeptLink d k w x rs eqT lq αeq s sealed⁻ () νX vX s′ xr eq′ νY vY vl vr
  a

------------------------------------------------------------------------
-- `？α` against `β ♯`
------------------------------------------------------------------------

private
  -- the left's untag at α, or blame at another ground; the right's
  -- sealed value is read by f
  untagLink : ∀ d j w {Δ Δ′} {Φt : Corr Δ Δ′}
      {δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φt ∋ X₀ ↔ Y₀)
      {α Xs Ys Ys′} {c : Desc (ΔL w) (ΔR w)}
    → tag w α ≡ (nothing , seals α Xs Ys c)
    → leaf δt X₀ ≡ seals α Xs Ys′ c
    → ∀ {μ : Env∼ (ΔL w)} {g : μ ⊢★∼ ＇ α} {Vl Vr Vr′}
    → Value Vr′
    → (∀ {U} → peelR d (suc j) w (modeOf d Ys) Ys c U Vr
         → peelR d (suc j) w (modeOf d Ys′) Ys′ c U Vr′)
    → StarView d (suc j) w Vl Vr
    → ℰ d (suc j) (X⊑Y x) w δt
        (Vl ⟨ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩) Vr′
  untagLink d j w x {α} eqT lt vr′ f
      (tagged {Hᵍ = ＇ γ} {H∼★ = g′} {Hns = nonstar-X} wv a)
      with γ ≟ α
  untagLink d j w x {α} eqT lt vr′ f
      (tagged {Hᵍ = ＇ γ} {H∼★ = g′} {Hns = nonstar-X} wv a) | no ne =
    ℰ-blameStep d (suc j) (X⊑Y x) w
      (untagBad wv (λ { refl → ne refl }))
  untagLink d j w x {α} {c = c} eqT lt {g = g} vr′ f
      (tagged {Hᵍ = ＇ .α} {H∼★ = g′} {Hns = nonstar-X} wv a)
      | yes refl =
    ℰ-steps? d (suc j) (X⊑Y x) w
      (step (tag-untag ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g′ ⦄ ⦃ ★∼G = g ⦄
        ⦃ Gns = nonstar-X ⦄ wv))
      stay wv vr′
      (to (𝒱-XY d (suc j) x w) (entry-≡ d (suc j) w (sym lt)
        (proj₂ (proj₂ o′) (f (proj₁ (proj₂ o′))))))
    where
    o′ = entry-out d (suc j) w c wv
      (subst (λ tg → tagRel d (suc j) w tg _ _) eqT a)
  untagLink d j w x eqT lt vr′ f (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ ()))
  untagLink d j w x eqT lt vr′ f (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ ()))
  untagLink d j w x eqT lt vr′ f (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ ()))

-- `fromP` at the new name: the left's untag against the right's seal
fromKeptLink : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φt ∋ X₀ ↔ Y₀)
    {α β Xs Ys} {c : Desc (ΔL w) (ΔR w)}
  → RightStar Ys c → tag w α ≡ (nothing , seals α Xs Ys c)
  → leaf δt X₀ ≡ seals α Xs (rseal β ∷ Ys) c
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (xs : Sealed u v)
    (eq : u ≡ ★∼X) (νX : ν ‼ α ≡ v) → v ≡ ★∼X → ∀ {Bns}
  → ∀ {μ′ ν′ : Env∼ (storeR w)} (s′ : SealEnv μ′ ν′) {u′ v′}
    (xr : Sealed u′ v′) (eq′ : u′ ≡ ★∼X) (νY : ν′ ‼ Y ≡ v′) → v′ ≡ X♯
  → ∀ {Bns′}
  → CastRel d k (★⊑★ {Φ = Φs}) (X⊑Y x) w δs δt
      (λ V → V ⟨ projVar {X = α} s xs eq νX (id (＇ α)) Bns ⟩)
      (λ V → V ⟨ projVar {X = Y} s′ xr eq′ νY (id (＇ Y)) Bns′ ⟩)
fromKeptLink d zero w x rs eqT lt αeq s xs eq νX vX s′ xr eq′ νY vY vl vr
    a = ℰ-zero d (X⊑Y x) w
fromKeptLink d (suc j) w x {Ys = Ys} {c} rs eqT lt αeq s kept refl νX vX
    {nonstar-X} s′ sealed⁻ refl νY refl vl vr a =
  untagLink d j w x eqT lt (vr 《 seal ⦃ νY ⦄ 》)
    (λ pr → (αeq , sym (rightStar Ys c rs)) , toLater d (suc j) w Ys c rs pr)
    (starView d (suc j) w vl (star★ d j w a))
fromKeptLink d (suc j) w x rs eqT lt αeq s kept refl νX vX s′ kept refl νY
  () vl vr a
fromKeptLink d (suc j) w x rs eqT lt αeq s kept refl νX vX s′ sealed⁺ ()
  νY vY vl vr a
fromKeptLink d (suc j) w x rs eqT lt αeq s sealed⁻ refl νX () s′ xr eq′ νY
  vY vl vr a
fromKeptLink d (suc j) w x rs eqT lt αeq s sealed⁺ () νX vX s′ xr eq′ νY
  vY vl vr a
