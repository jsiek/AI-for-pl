module proof.LR.Case6Var where

-- File Charter:
--   * Unsealing and sealing a right value at a variable whose source
--     and target entries differ by one right seal (used by
--     `proof.LR.LinkToOnly`).  `unsealRel`: the left cast `id α` takes
--     `β-id`; the right value, sealed by α″ in the source's pair entry,
--     is unsealed by the right
--     cast `α″ ♭ ★` (`seal-unseal`), and its contents are related at the
--     target's left-only entry, the same entry without that seal.
--     Example: source entry `sealᴸ α R (sealᴿ D α″ ★)`, values
--     `V ⟨ α ♯ R ⟩` against `W ⟨ α″ ♯ ★ ⟩`; after the steps, `V ⟨ α ♯ R ⟩`
--     against `W` at `sealᴸ α R D`.
--   * Its flip, `sealRel`: the right cast is the seal `α″ ♯ ★`, so
--     `W ⟨ α″ ♯ ★ ⟩` is a value; the target's pair entry is the source's
--     left-only entry with that seal.
--   * `unsealEntry` and `sealEntry` say the same of the entry alone, at
--     one stage.
--   * A preimage of a body's right type (`PreB-⇑`), and an
--     environment's `inst` extension agrees with it (`agree-inst`,
--     `instAgree`).

open import Data.Fin using (suc)
open import Data.Nat using (suc)
open import Data.Product using (_,_; _×_; Σ-syntax)
open import Data.Vec as Vec using (Vec; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym;
  trans)
open import Types
open import Consistency
import Coercion as C
open import Coercion using (SealEnv; Sealed; kept; projVar; sealed⁺; sealed⁻;
  tagVar)
open import CastTerms using (Term; Value; _⟨_⟩)
open import Reduction using (β-id; _—→_)
open import proof.TypeInTermSubst using (toRename-wk-eq)
open import Data.List using (_∷_; map)
open import Data.Vec using (Vec) renaming (_∷_ to _∷ᵛ_)
open import proof.LR.Precision
open import proof.LR.InterpProps using (sealedL-inv; entry-≡; 𝒱-XY; 𝒱-X★;
  SealedAt)
open import proof.LR.ConvBase using (stay; step; ℰ-steps?)
open import proof.LR.Iff using (to)
open import proof.LR.CaseLInst using (inner; seal-value; unseal-at)
open import proof.LR.ConvLemma using (PreB; pre≡)
open import proof.LR.TyAppReveal using (sealᴿ-inv)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.StoreSteps using (stay)
open import proof.LR.Relation
open import proof.LR.CastSubst using (renAfter; Agree; aself; ato; afrom; acto;
  acfrom; agree-ren; ren-≅; irr; hrefl)
open import proof.LR.CastLemma using (EnvAt; envAt; evE; evC; keepE; keepC;
  sealE; atE)

------------------------------------------------------------------------
-- Environments under the right's `inst` binder, read in a future
------------------------------------------------------------------------

-- an environment's `inst` extension has the environment's casts, shifted
agree-inst : ∀ {Δ Θ} {μ : Env∼ Δ} {νE : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ νE σ)
  → Agree suc (renAfter {ν′ = instᵐ νE} suc (λ Y → refl) s)
      (inst-SubstEnv∼ s)
aself (agree-inst s) X = hrefl
ato (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.to-★ s X) e e′)
afrom (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.from-★ s X) e e′)
acto (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-to-★ s X) e e′)
acfrom (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-from-★ s X) e e′)

-- environments that keep the modes under a binder keep them at the old
-- variables, along π
sucEnvAt : ∀ {Θ Θ′} {νE νC : Env∼ Θ} {u u′ : Var∼} {ρ : suc Θ ↪ᵗ Θ′}
    (π : Θ ↪ᵗ Θ′) → (∀ X → toRenameᵗ ρ (suc X) ≡ toRenameᵗ π X)
  → EnvAt ρ (u ∷ᵛ νE) (u′ ∷ᵛ νC) → EnvAt π νE νC
sucEnvAt π hπ k = envAt
  (λ X → trans (cong (evE k ‼_) (sym (hπ X))) (keepE k (suc X)))
  (λ X → trans (cong (evC k ‼_) (sym (hπ X))) (keepC k (suc X)))
  (sealE k)

-- there the `inst` extension has the casts of the environment
instAgree : ∀ {Θ Θ′} {νE νC : Env∼ Θ} {u′ : Var∼} {ρ : suc Θ ↪ᵗ Θ′}
    (π : Θ ↪ᵗ Θ′) (hπ : ∀ X → toRenameᵗ ρ (suc X) ≡ toRenameᵗ π X)
    (k : EnvAt ρ (instᵐ νE) (u′ ∷ᵛ νC)) {Δ} {μ : Env∼ Δ} {σ}
    (s : SubstEnv∼ μ νE σ)
  → Agree suc (atE (sucEnvAt π hπ k) s) (atE k (inst-SubstEnv∼ s))
instAgree {ρ = ρ} π hπ k s =
  agree-ren {ν₂ = evE k} {evE k} suc (toRenameᵗ ρ) (toRenameᵗ π)
    (λ Y → refl) (keepE k) (keepE (sucEnvAt π hπ k)) refl hπ
    (agree-inst s)

------------------------------------------------------------------------
-- An entry sealed on the right at a linked name
------------------------------------------------------------------------

linkE : ∀ {ΘL ΘR} → TyVar ΘR → Entry ΘL ΘR → Entry ΘL ΘR
linkE β (sealᴸ α A D) = sealᴸ α A (sealᴿ D β ★)

-- the right's unseal, in one step
unsealEntry : ∀ d k w E {β Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {Vl : Term (ΔL w)} {Vr} → Value Vr → SealedAt d k w (linkE β E) Vl Vr
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯ → ∀ {Ans}
  → Σ[ W ∈ Term (storeR w) ] (Value W
      × (Vr ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩ —→ W)
      × SealedAt d k w E Vl W)
unsealEntry d k w (sealᴸ α A D) eY vr a s x eq νY vX
    with sealedL-inv a
unsealEntry d k w (sealᴸ α A D) eY vr a s x eq νY vX
    | V , (μ₀ , m , refl) , q
    with sealᴿ-inv d k w {D} eY refl vr q
unsealEntry d k w (sealᴸ α A D) eY vr a s x eq νY vX
    | V , (μ₀ , m , refl) , q | W , (μ₁ , m′ , refl) , r =
  W , inner vr , unseal-at s x eq νY vX ⦃ m′ ⦄ (inner vr) ,
  (refl , refl) , r

-- the right's seal
sealEntry : ∀ d k w E {β Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νY : ν ‼ Y ≡ v) → v ≡ X♯ → ∀ {Bns}
  → ∀ {Vl : Term (ΔL w)} {Vr} → SealedAt d k w E Vl Vr
  → SealedAt d k w (linkE β E) Vl (Vr ⟨ projVar s x eq νY (id (＇ Y)) Bns ⟩)
sealEntry d k w E eY s kept refl νY ()
sealEntry d k w E eY s sealed⁺ () νY vX
sealEntry d k w (sealᴸ α A D) eY s sealed⁻ refl νY refl a
    with sealedL-inv a
sealEntry d k w (sealᴸ α A D) eY s sealed⁻ refl νY refl a
    | V , (μ₀ , m , refl) , r = (refl , refl) , (eY , refl) , r

-- `genTo` at the new variable
unsealRel : ∀ d k w {Δ Δ′} {Ψ : Corr Δ Δ′} {Z} (o : Ψ ∋ Z only)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} E {β} → leaf δ Z ≡ E
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Ans} {μL : Env∼ (ΔL w)} {Z′} {Vl Vr} → Value Vl → Value Vr
  → SealedAt d k w (linkE β E) Vl Vr
  → ℰ d k (X⊑★ o) w δ (Vl ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (Vr ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩)
unsealRel d k w o E lt eY s x eq νY vX vl vr a
    with unsealEntry d k w E eY vr a s x eq νY vX
unsealRel d k w o E lt eY s x eq νY vX vl vr a | W , vW , st , r =
  ℰ-steps? d k (X⊑★ o) w (step (β-id vl)) (step st) vl vW
    (to (𝒱-X★ d k o w) (entry-≡ d k w (sym lt) r))

-- `genFrom` at the new variable
sealRel : ∀ d k w {Δ Δ′} {Ψ : Corr Δ Δ′} {Z Y₀} (x₀ : Ψ ∋ Z ↔ Y₀)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} E {β} → leaf δ Z ≡ linkE β E
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Bns} {μL : Env∼ (ΔL w)} {Z′} {Vl Vr} → Value Vl → Value Vr
  → SealedAt d k w E Vl Vr
  → ℰ d k (X⊑Y x₀) w δ (Vl ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (Vr ⟨ projVar s x eq νY (id (＇ Y)) Bns ⟩)
sealRel d k w x₀ E lt eY s x eq νY vX vl vr a =
  ℰ-steps? d k (X⊑Y x₀) w (step (β-id vl)) stay vl
    (seal-value s x eq νY vX vr)
    (to (𝒱-XY d k x₀ w) (entry-≡ d k w (sym lt)
      (sealEntry d k w E eY s x eq νY vX a)))

------------------------------------------------------------------------
-- Preimages of the bodies' right types
------------------------------------------------------------------------

-- a type that does not mention the new right name
PreB-⇑ : ∀ {w : World} (np : NewPair w) (t : Entry (suc (ΔL w)) (ΔRᴺ np))
    {Δ′} {Bs : Vec (Ty (ΔR w)) Δ′} {σ : Δ′ ⇒ˢ storeR w} {B}
  → PreB w Bs σ B
  → PreB (pairW w np t)
      ((＇ βᴺ np) ∷ Vec.map (renameᵗ (toRenameᵗ (ρᴺ np))) Bs)
      (extsᵗ σ) (⇑ᵗ B)
pre≡ (PreB-⇑ {w} np t {Bs = Bs} {σ} {B} pb) =
  trans (substᵗ-rename _ suc B)
    (trans (sym (ren-rights (ρᴺ np) Bs B))
      (trans (cong (renameᵗ (toRenameᵗ (ρᴺ np))) (pre≡ pb))
        (trans (renameᵗ-comp (toRenameᵗ (ιʷ w)) (toRenameᵗ (ρᴺ np))
                 (substᵗ σ B))
          (trans (renameᵗ-cong (substᵗ σ B) eι)
            (trans (sym (renameᵗ-comp suc ι₀ (substᵗ σ B)))
              (cong (renameᵗ ι₀) (sym (substᵗ-shift σ B))))))))
  where
  ι₀ = toRenameᵗ (ιʷ (pairW w np t))

  eι : ∀ Y → toRenameᵗ (ρᴺ np) (toRenameᵗ (ιʷ w) Y) ≡ ι₀ (suc Y)
  eι Y = trans (coh (pairW⊒ w np t) Y) (cong ι₀ (toRename-wk-eq Y))
