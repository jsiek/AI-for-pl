module proof.LR.DropId where

-- File Charter:
--   * Dropping a right identity cast, or a right identity function
--     proxy, from the cast lemma (notes/logrel-dgg.md, "The cast lemma:
--     the case table": the rows `↦` against `id ★` and `!` against
--     `(idᵍ G)!`).
--   * In `≻` a drop is not free: the right's steps are counted, and a
--     right side that takes fewer steps must be related at a higher
--     stage.  Two checked counterexamples:
--       - `idDrop-holds`, `idDrop-fails`: `1!` against `0! ⟨ id ★ ⟩` is
--         related by `ℰ ≻ 1`, `1!` against `0!` is not;
--       - `proxy-holds`, `proxy-fails`: `ƛ 1!` against the proxy
--         `(ƛ x) ⟨ id ★ ↦ id ★ ⟩` is related by `𝒱 ≻ 4` at
--         `★→★ ⊑ ★→★`, but `ƛ 1!` against `ƛ x` is not related by
--         `𝒱 ≻ 2`: every application of the proxy takes three counted
--         right steps more than one of `ƛ x`.
--     So neither row follows from the induction hypothesis at c against
--     the right identity, which relates `Vl ⟨ c ⟩` to the right value
--     behind identity steps.
--   * What the rows need instead: the cast lemma with the left cast
--     alone (`proof.LR.CastLemma`, `CastCaseL`; the right value does
--     not move).  Both rows follow from it: `dropIdR` (any left cast
--     against `id ★`) and `proof.LR.CastCases4`, `row⇒`, `row∀`.
--   * Its `↦` heads, from `CastCaseL` at the two halves, with no stage
--     lost (the step that the hypothesis at c against `id ★` could not
--     give): `caseL↦` into `⇒⊑⇒`, `caseL↦★` into `⇒⊑★` (the right's
--     function behind its injection, typed by `typed⇒`); both through
--     `funL`.

open import Level using (lift)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _≤_; s≤s; _≤′_; ≤′-refl; ≤′-step;
  ≤′-reflexive)
open import Data.Nat.Properties using (≤′⇒≤; n≤1+n; ≤-trans)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl;
  sym; cong)
open import Relation.Nullary using (¬_)

open import Types
open import TyStore using (store-empty)
open import Consistency
open import Coercion using (⌈_⌉; ⌈_⌉ˢ; _⊢_⇝_; renameᵐ⇝; ♯-!; ♯-id)
open import CastTerms
open import Primitives using (κℕ)
open import Reduction
open import proof.LR.Desc using (tt)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Steps
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.Reduction.Determinism using (det-value-run; det-value-↠;
  value-run-stops; det; blame-no-step)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.LR.WorldProps using (⊒-refl)
open import proof.LR.Monotone using (𝒱-down; 𝒱≤-cast; funRel-mono;
  funRel-down)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ; runs-prefix;
  Typedᴿ-mono)
open import proof.LR.ConvBase using (app-core)
open import proof.LR.ConvLemma using (PreB; preB; pre≡; PreB-↑; pre-typed)
open import proof.LR.IdentityCast using (ℰ-stepL≤; fromℰ)
open import proof.LR.InterpProps using (ℰᵍ-≡; Typedᴿ-≡)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.CastLemma using (CastCaseL; CastHyp; sL; σR; eL;
  castˢ; srcI; flipHyp; CastHyp-↑)
open import proof.LR.CastCases2 using (to⇒; from⇒; castRen; PreB-dom;
  PreB-cod)

------------------------------------------------------------------------
-- Closed examples
------------------------------------------------------------------------

-- the initial world: both stores empty
w₀ : World
w₀ = mkWorld 0 0 (λ ()) 0 pid store-empty

-- a constant injected at ℕ
injℕ : ∀ {Δ} → idᶜ {Δ} ⊢ ‵ `ℕ ∼ ★
injℕ = (id (‵ `ℕ)) !

nℕ : ∀ {Δ} → ℕ → Term Δ
nℕ k = $ (κℕ k) ⟨ ⌈ injℕ ⌉ ⟩

-- a term that reaches a value does not reach blame
val-vs-blame : ∀ {Δ Δ₁ Δ₂ j} {M : Term Δ} {χs₁ : StoreChanges Δ Δ₁}
    {V : Term Δ₁} {χs₂ : StoreChanges Δ Δ₂}
  → M —→^ j [ χs₁ ] V → Value V → M —↠[ χs₂ ] blame → ⊥
val-vs-blame none () ↠-refl
val-vs-blame none v (↠-step s _) = value-no-step v s
val-vs-blame (more s ss) v ↠-refl = blame-no-step s
val-vs-blame (more s ss) v (↠-step s′ rest) with det s s′
val-vs-blame (more s ss) v (↠-step s′ rest) | refl =
  val-vs-blame ss v rest

no21 : ¬ (2 ≤ 1)
no21 (s≤s ())

------------------------------------------------------------------------
-- In `≻`, dropping a right `id ★` step costs a stage
------------------------------------------------------------------------

-- the right takes its one counted step, so stage 1 holds
idDrop-holds : ℰ ≻ 1 (★⊑★ {Φ = []}) w₀ closedI (nℕ 1)
  ((nℕ 0) ⟨ ⌈ id {μ = idᶜ} ★ ⌉ ⟩)
idDrop-holds =
  inj₁ (_ , _ , _ , more (pure-step (β-id ($ _ 《 inj 》))) none)

-- without that step the value is read at stage 1: `1` against `0`
idDrop-fails : ¬ ℰ ≻ 1 (★⊑★ {Φ = []}) w₀ closedI (nℕ 1) (nℕ 0)
idDrop-fails (inj₁ (_ , _ , _ , more s _)) = value-no-step ($ _ 《 inj 》) s
idDrop-fails (inj₂ (inj₁ (_ , _ , bl))) =
  val-vs-blame none ($ _ 《 inj 》) bl
idDrop-fails (inj₂ (inj₂ (_ , _ , _ , _ , _ , _ , _ , _ , _ ,
    _ , _ , more s _ , _ , _ , _))) = value-no-step ($ _ 《 inj 》) s
idDrop-fails (inj₂ (inj₂ (_ , _ , _ , _ , _ , _ , _ , _ , _ ,
    _ , ↠-step s _ , none , _ , _ , _))) = value-no-step ($ _ 《 inj 》) s
idDrop-fails (inj₂ (inj₂ (zero , _ , ≤′-refl , _ , _ , _ , _ , _ , _ ,
    refl , ↠-refl , none , _ , _ , (_ , _ , _ , _ , _ , _ , lift (_ , ())))))
idDrop-fails (inj₂ (inj₂ (zero , _ , ≤′-step (≤′-reflexive ()) ,
    _ , _ , _ , _ , _ , _ , refl , ↠-refl , none , _ , _ , _)))

------------------------------------------------------------------------
-- In `≻`, dropping a right identity function proxy costs three stages
-- per application
------------------------------------------------------------------------

-- the identity function, its identity proxy, and the constant `1!`
Vid Vone : Term 0
Vid = ƛ (` 0)
Vone = ƛ (nℕ 1)

prox : idᶜ {0} ⊢ ★ ⇒ ★ ∼ ★ ⇒ ★
prox = id ★ ↦ id ★

P : Term 0
P = Vid ⟨ ⌈ prox ⌉ ⟩

-- an application of the proxy, in any future: four counted steps
-- (`β-⇒`, `β-id` on the argument, `β`, `β-id` on the result)
run4 : ∀ {Θ} (ρ : 0 ↪ᵗ Θ) {Wr : Term Θ} → Value Wr
  → renameᵗᵐ ρ P · Wr —→^ 4 [ keep ∷ keep ∷ keep ∷ keep ∷ [] ] Wr
run4 ρ w =
  more (pure-step (β-⇒ (ƛ _) w))
    (more (ξ-⟨⟩ (ξ-·₂ (ƛ _) (pure-step (β-id w)) refl) refl)
      (more (ξ-⟨⟩ (pure-step (β w)) refl)
        (more (pure-step (β-id w)) none)))

-- so at stage 4 the proxy is related to any function: its
-- applications run out of stages
proxy-holds : 𝒱 ≻ 4 (⇒⊑⇒ (★⊑★ {Φ = []}) ★⊑★) w₀ closedI Vone P
proxy-holds e le Wl Wr wl wr a t =
  inj₁ (runs-prefix (run4 (ρS e) wr) (≤′⇒≤ le))

-- the applications at `0!`
runL : renameᵗᵐ id↪ᵗ Vone · nℕ 0 —→^ 1 [ keep ∷ [] ] nℕ 1
runL = more (pure-step (β ($ _ 《 inj 》))) none

runR : renameᵗᵐ id↪ᵗ Vid · nℕ 0 —→^ 1 [ keep ∷ [] ] nℕ 0
runR = more (pure-step (β ($ _ 《 inj 》))) none

-- without the proxy, stage 2 reads the results at stage 1: `1` against
-- `0`
proxy-fails : ¬ 𝒱 ≻ 2 (⇒⊑⇒ (★⊑★ {Φ = []}) ★⊑★) w₀ closedI Vone Vid
proxy-fails f
    with f (⊒-refl w₀) ≤′-refl (nℕ 0) (nℕ 0) ($ _ 《 inj 》) ($ _ 《 inj 》)
      (lift (refl , refl)) (typedᴿ ★ refl
        (⊢⟨⟩ (⊢$ (κℕ 0)) ⌈ injℕ ⌉ (♯-! ♯-id)))
proxy-fails f | inj₁ (_ , _ , _ , r2) =
  no21 (value-run-stops runR ($ _ 《 inj 》) r2)
proxy-fails f | inj₂ (inj₁ (_ , _ , bl)) =
  val-vs-blame runL ($ _ 《 inj 》) bl
proxy-fails f | inj₂ (inj₂ (k , n₂ , le₂ , _ , _ , _ , _ , _ , _ ,
    eq₂ , sl₂ , sr₂ , vl₂ , vr₂ , arr₂))
    with det-value-run runR ($ _ 《 inj 》) sr₂ vr₂
proxy-fails f | inj₂ (inj₂ (k , n₂ , le₂ , _ , _ , _ , _ , _ , _ ,
    eq₂ , sl₂ , sr₂ , vl₂ , vr₂ , arr₂)) | refl , refl
    with det-value-↠ runL ($ _ 《 inj 》) sl₂ vl₂
proxy-fails f | inj₂ (inj₂ (k , n₂ , ≤′-step ≤′-refl , _ , _ , _ , _ , _ ,
    _ , refl , sl₂ , sr₂ , vl₂ , vr₂ ,
    (_ , _ , _ , _ , _ , _ , lift (_ , ()))))
    | refl , refl | refl
proxy-fails f | inj₂ (inj₂ (k , n₂ , ≤′-step (≤′-step (≤′-reflexive ())) ,
    _ , _ , _ , _ , _ , _ , refl , sl₂ , sr₂ , vl₂ , vr₂ , arr₂))
    | refl , refl | refl

------------------------------------------------------------------------
-- The left cast alone at a function cast: no stage is lost (the left's
-- `β-⇒` is counted in `≺` only, and the right applies its function to
-- the argument itself)
------------------------------------------------------------------------

-- the wrapped left function against the same right function
funL : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {C D : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
  → CastCaseL c → CastCaseL d
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ C) (p₂ : Φs ⊢ B ⊑ D)
      (r₁ : Φt ⊢ A′ ⊑ C) (r₂ : Φt ⊢ B′ ⊑ D) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (δr δ) (σR h) (C ⇒ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → Typedᴿ w (substᵗ (δr δ) (C ⇒ D)) Vr
  → funRel dr n p₁ p₂ w (srcI h) Vl Vr
  → funRel dr n r₁ r₂ w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
funL {C = C} {D} c d ihc ihd dr n p₁ p₂ r₁ r₂ w {δ} h pC {Vl} {Vr}
    vl vr t f′ {w′} e {n′} le Wl Wr wl wr a tW =
  ℰᵍ-≡ (sym (cong (_· Wl) (castRen (ρL e) (sL h) (eL h) (c ↦ d) Vl′))) refl
    (fromℰ dr le r₂ w′
      (ℰ-stepL≤ dr n′ r₂ w′ (β-⇒ vl′ wl) (λ {s} s≤ →
        ℰ-bind₂ᵀ dr s p₂ r₂ w′ {δ₁ = δ′s} {δ₂ = δ′}
          (just (cast (⌈ dL ⌉ˢ (eL h′)))) nothing tApp
          (app-core dr s p₁ p₂ w′ vl′ vr′ nothing nothing tW
            (inner s≤) (funAt s≤)
            (λ e″ k≤ ql qr r → ℰ-value dr _ p₂ _ ql qr r))
          (Kd s))))
  where
  δ′ = δ ↑ᴵ e
  δ′s = srcI h ↑ᴵ e
  h′ = CastHyp-↑ h e
  Vl′ = renameᵗᵐ (ρL e) Vl
  Vr′ = renameᵗᵐ (ρS e) Vr
  vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
  vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
  cL = subst∼ (sL (flipHyp h′)) c
  dL = subst∼ (sL h′) d

  pC′ = PreB-↑ pC e
  pCdom = PreB-dom pC′
  pCcod = PreB-cod pC′

  tF : Typedᴿ w′ (substᵗ (δr δ′) (C ⇒ D)) Vr′
  tF = Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) (C ⇒ D))
    (Typedᴿ-mono e t)

  tApp : Typedᴿ w′ (substᵗ (δr δ′) D) (Vr′ · Wr)
  tApp = typedᴿ (substᵗ (σR h′) D) (pre≡ pCcod)
    (⊢· (pre-typed pC′ tF) (pre-typed pCdom tW))

  inner : ∀ {s} → s ≤ n′
    → ℰ dr s p₁ w′ δ′s (castˢ (eL (flipHyp h′)) cL Wl) Wr
  inner {s} s≤ =
    ihc dr s r₁ p₁ w′ (flipHyp h′) pCdom wl wr
      (tW , 𝒱-down dr s≤ r₁ w′ (𝒱≤-cast dr le ≤′-refl r₁ w′ a))

  funAt : ∀ {s} → s ≤ n′ → funRel dr s p₁ p₂ w′ δ′s Vl′ Vr′
  funAt s≤ = funRel-down dr (≤-trans s≤ (≤′⇒≤ le)) p₁ p₂ w′
    (funRel-mono dr n p₁ p₂ e f′)

  Kd : ∀ s {w″} (e″ : w″ ⊒ w′) {k} → k ≤ s → ∀ {Ql Qr}
    → Value Ql → Value Qr → 𝒱 dr k p₂ w″ (δ′s ↑ᴵ e″) Ql Qr
    → Typedᴿ w″ (substᵗ (δr (δ′ ↑ᴵ e″)) D) Qr
    → ℰ dr k r₂ w″ (δ′ ↑ᴵ e″)
        (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ dL ⌉ˢ (eL h′)) ⟩) Qr
  Kd s e″ {k} k≤ {Ql} {Qr} ql qr r tq =
    ℰᵍ-≡ (sym (castRen (ρL e″) (sL h′) (eL h′) d Ql)) refl
      (ihd dr k p₂ r₂ _ (CastHyp-↑ h′ e″) (PreB-↑ pCcod e″) ql qr
        (tq , r))

-- into `⇒⊑⇒`
caseL↦ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {C D : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
  → CastCaseL c → CastCaseL d
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ C) (p₂ : Φs ⊢ B ⊑ D)
      (r₁ : Φt ⊢ A′ ⊑ C) (r₂ : Φt ⊢ B′ ⊑ D) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (δr δ) (σR h) (C ⇒ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ dr n (⇒⊑⇒ p₁ p₂) w (srcI h) Vl Vr
  → ℰ dr n (⇒⊑⇒ r₁ r₂) w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
caseL↦ c d ihc ihd dr n p₁ p₂ r₁ r₂ w h pC vl vr (t , f) =
  ℰ-value dr n (⇒⊑⇒ r₁ r₂) w (vl 《 fun 》) vr
    (to⇒ dr (funL c d ihc ihd dr n p₁ p₂ r₁ r₂ w h pC vl vr t
      (from⇒ dr f)))

-- a right value injected at `★ ⇒ ★` holds a function of type `★ ⇒ ★`
typed⇒ : ∀ {w : World} {Wr : Term (storeR w)} {μ} {A B}
    {cr : μ ⊢ A ⇝ B} → Inert cr → IsInj⇒ cr
  → Typedᴿ w ★ (Wr ⟨ cr ⟩) → Typedᴿ w (★ ⇒ ★) Wr
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ ★ refl (⊢⟨⟩ tw _ _)) =
  typedᴿ (★ ⇒ ★) refl tw
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (＇ X) () tr)
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (‵ ι) () tr)
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (A ⇒ B) () tr)
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (`∀ A) () tr)
typed⇒ (inj ⦃ Gᵍ = ＇ X ⦄) () t
typed⇒ (inj ⦃ Gᵍ = ‵ ι ⦄) () t
typed⇒ (inj ⦃ Gᵍ = ∀★ ⦄) () t

-- into `⇒⊑★`: the right's function behind its injection at `★ ⇒ ★`,
-- read one stage down in `≻` on both sides (R1)
caseL↦★ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
  → CastCaseL c → CastCaseL d
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ ★) (p₂ : Φs ⊢ B ⊑ ★)
      (r₁ : Φt ⊢ A′ ⊑ ★) (r₂ : Φt ⊢ B′ ⊑ ★) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ dr n (⇒⊑★ p₁ p₂) w (srcI h) Vl Vr
  → ℰ dr n (⇒⊑★ r₁ r₂) w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
caseL↦★ c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h vl vr@(wv 《 i 》)
    (t , ij , f) =
  ℰ-value ≺ n (⇒⊑★ r₁ r₂) w (vl 《 fun 》) vr
    (ij , funL c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h (preB refl) vl wv
      (typed⇒ i ij t) f)
caseL↦★ c d ihc ihd ≻ zero p₁ p₂ r₁ r₂ w h vl vr hyp =
  ℰ-value ≻ zero (⇒⊑★ r₁ r₂) w (vl 《 fun 》) vr tt
caseL↦★ c d ihc ihd ≻ (suc k) p₁ p₂ r₁ r₂ w h vl vr@(wv 《 i 》)
    (t , ij , f) =
  ℰ-value ≻ (suc k) (⇒⊑★ r₁ r₂) w (vl 《 fun 》) vr
    (ij , funL c d ihc ihd ≻ k p₁ p₂ r₁ r₂ w h (preB refl) vl wv
      (typed⇒ i ij t) f)
caseL↦★ c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h vl (ƛ N) (t , ())
caseL↦★ c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h vl (Λ v) (t , ())
caseL↦★ c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h vl ($ κ) (t , ())
caseL↦★ c d ihc ihd ≻ (suc k) p₁ p₂ r₁ r₂ w h vl (ƛ N) (t , ())
caseL↦★ c d ihc ihd ≻ (suc k) p₁ p₂ r₁ r₂ w h vl (Λ v) (t , ())
caseL↦★ c d ihc ihd ≻ (suc k) p₁ p₂ r₁ r₂ w h vl ($ κ) (t , ())
