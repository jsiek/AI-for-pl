module proof.LR.CastCases where

-- File Charter:
--   * Cases of the cast lemma (`proof.LR.CastLemma`, `CastCase`) that
--     need no world change and no induction hypothesis
--     (notes/logrel-dgg.md, "The cast lemma: the case table"):
--       - `caseBotL`, `caseBotR`: a source `∀X.X` on either side.  The
--         hypothesis is empty: at `bot-elim` and `bot⊑★` by the value
--         relation, at `∀X.X ⊑ ∀Y.Y` because the right value is typed
--         and no value has type `∀X.X` (`no-bot-value`).
--       - `caseBotIntroL`: a left `bot-intro` blames in one step.
--       - `caseAllVar`: a left `∀ᶜ` into `∀X.X`; its body cast ends in
--         X of mode `X∼X`, so it is `id X` (`castVar`) and the source
--         is `∀X.X` (empty).  Used against a right `inst` into
--         `∀X.X ⊑ ∀★` and, with `belowBot`, against a right
--         `bot-intro` (`caseAllBotIntro`).
--       - `rowId`: every right cast against a left `id`.  Besides the
--         cases of `proof.LR.CastLemma` (`id` against `id` at `★`, at
--         base types and at variables), a left `id ι` against a right
--         `id ★`, `ι!` and `？ι`.
--       - `instTgt≢★`, `subst∼-inst`: an `inst`'s target is never a
--         variable (`instNotVar`), so no substitution sends it to `★`,
--         and `subst∼` of an `inst` is an `inst`.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (zero; suc)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (⌈_⌉)
open import CastTerms using (Term; Value; _⟨_⟩; $; _《_》; inj; blame)
open import Reduction using (_—→_; β-id; tag-untag; blame-bot-intro)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.TypeSafety.Progress using (no-bot-value)
open import proof.LR.Expression using (ℰ-stepL; ℰᵍ-blame)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; stay; step;
  ↔-only-⊥)
open import proof.LR.CastLemma using (CastCase; good; ℰ-ids; varR;
  caseId★; caseIdι; caseVarP; caseVarO; ren-refl; varAt; VarI; sL; sR;
  νL; νR; toW; fromW; ι★-at)
open import proof.LR.WorldProps using (⊒-refl)

------------------------------------------------------------------------
-- A source `∀X.X`: the hypothesis is empty
------------------------------------------------------------------------

-- no typed right value has type `∀X.X`
noBotR : ∀ {w : World} {Vr : Term (storeR w)}
  → Value Vr → Typedᴿ w (`∀ (＇ zero)) Vr → ⊥
noBotR v (typedᴿ (`∀ (＇ zero)) refl t) = no-bot-value v t
noBotR v (typedᴿ (`∀ (＇ suc X)) () t)
noBotR v (typedᴿ (`∀ (‵ ι)) () t)
noBotR v (typedᴿ (`∀ ★) () t)
noBotR v (typedᴿ (`∀ (A ⇒ B)) () t)
noBotR v (typedᴿ (`∀ (`∀ A)) () t)
noBotR v (typedᴿ (＇ X) () t)
noBotR v (typedᴿ (‵ ι) () t)
noBotR v (typedᴿ ★ () t)
noBotR v (typedᴿ (A ⇒ B) () t)

-- a left source `∀X.X` (a left `bot-elim`, or `∀ᶜ` over `id X`)
caseBotL : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A} {C′ A′}
    (c : ν ⊢ `∀ (＇ zero) ∼ A) (c′ : ν′ ⊢ C′ ∼ A′)
  → CastCase c c′
caseBotL c c′ d n (∀⊑∀ (X⊑Y ↔-here)) r w h pC pA vl vr (t , a) =
  ⊥-elim (noBotR vr t)
caseBotL c c′ d n (∀⊑ () z q) r w h pC pA vl vr hyp
caseBotL c c′ d n (∀⊑★ (X⊑★ ())) r w h pC pA vl vr hyp
caseBotL c c′ ≺ n bot-elim r w h pC pA vl vr (t , ())
caseBotL c c′ ≻ n bot-elim r w h pC pA vl vr (t , ())
caseBotL c c′ ≺ n bot⊑★ r w h pC pA vl vr (t , ())
caseBotL c c′ ≻ n bot⊑★ r w h pC pA vl vr (t , ())

-- a right source `∀Y.Y`
caseBotR : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A} {A′}
    (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ `∀ (＇ zero) ∼ A′)
  → CastCase c c′
caseBotR c c′ d n p r w h pC pA vl vr (t , a) = ⊥-elim (noBotR vr t)

------------------------------------------------------------------------
-- A left `∀ᶜ` into `∀X.X`
------------------------------------------------------------------------

-- a cast into a variable is its identity, or a projection from `★`
-- at a mode that allows it (an `inst` would need its body to be the
-- variable, against `NonVar`, or `★`, against the occurrence)
castVar : ∀ {Δ} {μ : Env∼ Δ} {A X} → μ ⊢ A ∼ ＇ X
  → A ≡ ＇ X ⊎ (A ≡ ★ × (μ ‼ X ≡ ★∼X ⊎ μ ‼ X ≡ ★∼X∼★))
castVar (id (＇ X)) = inj₁ refl
castVar (？_ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c) with castVar c
castVar (？_ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c) | inj₁ refl = inj₂ (refl , inj₁ eq)
castVar (？_ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c) | inj₂ (() , m)
castVar (？_ ⦃ ★∼G = ★∼Xᶜ eq ⦄ c) with castVar c
castVar (？_ ⦃ ★∼G = ★∼Xᶜ eq ⦄ c) | inj₁ refl = inj₂ (refl , inj₂ eq)
castVar (？_ ⦃ ★∼G = ★∼Xᶜ eq ⦄ c) | inj₂ (() , m)
castVar (？_ ⦃ ★∼G = ★∼ι ⦄ c) with castVar c
castVar (？_ ⦃ ★∼G = ★∼ι ⦄ c) | inj₁ ()
castVar (？_ ⦃ ★∼G = ★∼ι ⦄ c) | inj₂ (() , m)
castVar (？_ ⦃ ★∼G = ★∼⇒ ⦄ c) with castVar c
castVar (？_ ⦃ ★∼G = ★∼⇒ ⦄ c) | inj₁ ()
castVar (？_ ⦃ ★∼G = ★∼⇒ ⦄ c) | inj₂ (() , m)
castVar (？_ ⦃ ★∼G = ★∼∀ ⦄ c) with castVar c
castVar (？_ ⦃ ★∼G = ★∼∀ ⦄ c) | inj₁ ()
castVar (？_ ⦃ ★∼G = ★∼∀ ⦄ c) | inj₂ (() , m)
castVar (inst_ ⦃ Anv = Anv ⦄ ⦃ z∈A = z ⦄ c n) with castVar c
castVar (inst_ ⦃ Anv = () ⦄ ⦃ z∈A = z ⦄ c n) | inj₁ refl
castVar (inst_ ⦃ Anv = Anv ⦄ ⦃ z∈A = () ⦄ c n) | inj₂ (refl , m)

-- a left-only variable does not occur in a type below a right variable
onlyNotIn : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X A Y}
  → Φ ∋ X only → Φ ⊢ A ⊑ ＇ Y → X ∈ᵗ A → ⊥
onlyNotIn o (X⊑Y x) var-∈ = ↔-only-⊥ x o
onlyNotIn o (∀⊑ nv z q) (∈-all i) = onlyNotIn (only-only o) q i

-- no variable occurs in a type below a base type
onlyNotInι : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X A ι}
  → Φ ⊢ A ⊑ ‵ ι → X ∈ᵗ A → ⊥
onlyNotInι (∀⊑ nv z q) (∈-all i) = onlyNotInι q i

-- an `inst` never targets a variable (`castVar` at its body)
instNotVar : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {Z : TyVar Δ}
  → NonVar A → zero ∈ᵗ A → instᵐ ν ⊢ A ∼ ⇑ᵗ (＇ Z) → ⊥
instNotVar Anv zA c with castVar c
instNotVar () zA c | inj₁ refl
instNotVar Anv () c | inj₂ (refl , m)

-- so no substitution sends an `inst`'s target to `★`: the subcase
-- `δl B ≡ ★` of a left `inst` (and `σR B′ ≡ ★` of a right one) does
-- not arise
instTgt≢★ : ∀ {Δ Θ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
  → NonVar A → zero ∈ᵗ A → instᵐ ν ⊢ A ∼ ⇑ᵗ B → B ≢ ★
  → (σ : Δ ⇒ˢ Θ) → substᵗ σ B ≢ ★
instTgt≢★ {B = ＇ Z} Anv zA c B≢★ σ eq = instNotVar Anv zA c
instTgt≢★ {B = ‵ ι} Anv zA c B≢★ σ ()
instTgt≢★ {B = ★} Anv zA c B≢★ σ eq = B≢★ refl
instTgt≢★ {B = B₁ ⇒ B₂} Anv zA c B≢★ σ ()
instTgt≢★ {B = `∀ B₁} Anv zA c B≢★ σ ()

-- an `inst` read through a substitution is an `inst`
subst∼-inst : ∀ {Δ Θ} {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    {A : Ty (suc Δ)} {B : Ty Δ} ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    (s : SubstEnv∼ μ ν σ) (c : instᵐ μ ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★)
  → Σ (substᵗ σ B ≢ ★) λ ne →
      subst∼ s ((inst c) B≢★)
      ≡ inst_ ⦃ substNonVar (extsᵗ σ) Anv ⦄ ⦃ subst-∈ᵗ zA var-∈ ⦄
          (subst-right-∼ (substᵗ-shift σ B) (subst∼ (inst-SubstEnv∼ s) c))
          ne
subst∼-inst {σ = σ} {B = B} s c B≢★ with substᵗ σ B ≟Ty ★
subst∼-inst {σ = σ} {B = B} ⦃ Anv ⦄ ⦃ zA ⦄ s c B≢★ | yes eq =
  ⊥-elim (instTgt≢★ Anv zA c B≢★ σ eq)
subst∼-inst {σ = σ} {B = B} s c B≢★ | no ne = ne , refl

-- no variable occurs in a type below `∀Y.Y`
belowBot : ∀ {Δ Δ′} {Ψ : Corr Δ Δ′} {A X}
  → Ψ ⊢ A ⊑ `∀ (＇ zero) → X ∈ᵗ A → ⊥
belowBot (∀⊑∀ (X⊑Y ↔-here)) (∈-all ())
belowBot (∀⊑∀ (∀⊑ nv z q)) i = onlyNotIn only-here q z
belowBot (∀⊑ nv z q) (∈-all i) = belowBot q i

-- left `∀ᶜ` into `∀X.X ⊑ ∀Y.Y`: the left source is `∀X.X` (empty)
caseAllVar : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ : Ty (suc Δ)}
    {C′ A′} (c₁ : extᵐ ν ⊢ C₁ ∼ ＇ zero) (c′ : ν′ ⊢ C′ ∼ A′)
  → CastCase (∀ᶜ c₁) c′
caseAllVar c₁ c′ with castVar c₁
caseAllVar c₁ c′ | inj₁ refl = caseBotL (∀ᶜ c₁) c′
caseAllVar c₁ c′ | inj₂ (refl , inj₁ ())
caseAllVar c₁ c′ | inj₂ (refl , inj₂ ())

-- left `∀ᶜ` against a right `bot-intro`
caseAllBotIntro : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
    (c₁ : extᵐ ν ⊢ C₁ ∼ A₁)
  → CastCase (∀ᶜ c₁) (bot-intro {μ = ν′})
caseAllBotIntro c₁ d n p (∀⊑∀ (X⊑Y ↔-here)) =
  caseAllVar c₁ bot-intro d n p (∀⊑∀ (X⊑Y ↔-here))
caseAllBotIntro c₁ d n p (∀⊑∀ (∀⊑ nv z q)) =
  ⊥-elim (onlyNotIn only-here q z)
caseAllBotIntro c₁ d n p (∀⊑ nv z q) = ⊥-elim (belowBot q z)

------------------------------------------------------------------------
-- A left `bot-intro` blames
------------------------------------------------------------------------

ℰ-blameStep : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (r : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → Ml —→ blame → ℰ d n r w δ Ml Mr
ℰ-blameStep ≺ zero r w s = ℰ-zero ≺ r w
ℰ-blameStep ≺ (suc m) r w {δ} s =
  ℰ-stepL ≺ m r w {δ} s (ℰᵍ-blame ≺ m w
    {VR = λ le w′ e → 𝒱≤ ≺ le r w′ (δ ↑ᴵ e)})
ℰ-blameStep ≻ n r w {δ} s =
  ℰ-stepL ≻ n r w {δ} s
    (ℰᵍ-blame ≻ n w {VR = λ le w′ e → 𝒱≤ ≻ le r w′ (δ ↑ᴵ e)})

caseBotIntroL : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C′ A′}
    (c′ : ν′ ⊢ C′ ∼ A′)
  → CastCase (bot-intro {μ = ν}) c′
caseBotIntroL c′ d n p r w h pC pA vl vr hyp =
  ℰ-blameStep d n r w (blame-bot-intro vl)

------------------------------------------------------------------------
-- A left `id ι`
------------------------------------------------------------------------

-- against `id ★`, at `ι ⊑ ★`
caseIdι★ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {ι}
  → CastCase (id {μ = ν} (‵ ι)) (id {μ = ν′} ★)
caseIdι★ {ι = ι} d n ι⊑★ ι⊑★ w h pC pA vl vr (t , r) =
  ℰ-ids d n ι⊑★ w (‵ ι) ★ (good h) vl vr (ι★-at d n w r)

-- against the injection `ι!`: the right is already a value
caseIdιInj : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {ι}
    ⦃ g : ν′ ⊢ ‵ ι ∼★ ⦄ ⦃ ns : NonStar (‵ ι) ⦄
  → CastCase (id {μ = ν} (‵ ι))
      (_! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = g ⦄ (id (‵ ι)) ⦃ Ans = ns ⦄)
caseIdιInj ≺ zero ι⊑ι ι⊑★ w h pC pA vl vr hyp = ℰ-zero ≺ ι⊑★ w
caseIdιInj ≺ (suc m) ι⊑ι ι⊑★ w h pC pA ($ κ) vr (t , κ , refl , refl) =
  ℰ-steps? ≺ (suc m) ι⊑★ w (good h) (step (β-id ($ κ))) stay ($ κ)
    (($ κ) 《 inj 》) (refl , refl)
caseIdιInj ≻ zero ι⊑ι ι⊑★ w h pC pA vl vr hyp = ℰ-zero ≻ ι⊑★ w
caseIdιInj ≻ (suc m) ι⊑ι ι⊑★ w h pC pA ($ κ) vr (t , κ , refl , refl) =
  ℰ-steps? ≻ (suc m) ι⊑★ w (good h) (step (β-id ($ κ))) stay ($ κ)
    (($ κ) 《 inj 》) (refl , refl)

-- the projection after the injection, when the proofs that the ground
-- is not `★` are given separately
untag : ∀ {Δ} {μ ν : Env∼ Δ} {ι} {V : Term Δ}
    ⦃ g : μ ⊢ ‵ ι ∼★ ⦄ ⦃ g′ : ν ⊢★∼ ‵ ι ⦄ (ns ns′ : NonStar (‵ ι))
  → Value V
  → V ⟨ ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = g ⦄ (id (‵ ι)) ⦃ Ans = ns ⦄ ⌉ ⟩
      ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = g′ ⦄ (id (‵ ι)) ⦃ Bns = ns′ ⦄ ⌉ ⟩
    —→ V
untag ⦃ g ⦄ ⦃ g′ ⦄ nonstar-ι nonstar-ι v =
  tag-untag ⦃ G∼★ = g ⦄ ⦃ ★∼G = g′ ⦄ ⦃ Gns = nonstar-ι ⦄ v

-- against the projection `？ι`: the right takes the projection step
caseIdιProj : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {ι}
    ⦃ g : ν′ ⊢★∼ ‵ ι ⦄ ⦃ ns : NonStar (‵ ι) ⦄
  → CastCase (id {μ = ν} (‵ ι))
      (？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = g ⦄ (id (‵ ι)) ⦃ Bns = ns ⦄)
caseIdιProj ≺ zero ι⊑★ ι⊑ι w h pC pA vl vr hyp = ℰ-zero ≺ ι⊑ι w
caseIdιProj ≺ (suc m) ι⊑★ ι⊑ι w h pC pA ($ κ)
    (_《_》 ($ κ′) (inj ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = g₀ ⦄ ⦃ Gns = ns₀ ⦄))
    (t , refl , refl) =
  ℰ-steps? ≺ (suc m) ι⊑ι w (good h) (step (β-id ($ κ)))
    (step (untag ⦃ g = g₀ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ _ ($ κ))) ($ κ) ($ κ)
    (κ , refl , refl)
caseIdιProj ≻ zero ι⊑★ ι⊑ι w h pC pA vl vr hyp = ℰ-zero ≻ ι⊑ι w
caseIdιProj ≻ (suc m) ι⊑★ ι⊑ι w h pC pA ($ κ)
    (_《_》 ($ κ′) (inj ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = g₀ ⦄ ⦃ Gns = ns₀ ⦄))
    (t , refl , refl) =
  ℰ-steps? ≻ (suc m) ι⊑ι w (good h) (step (β-id ($ κ)))
    (step (untag ⦃ g = g₀ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ _ ($ κ))) ($ κ) ($ κ)
    (κ , refl , refl)

------------------------------------------------------------------------
-- The row of a left `id`
------------------------------------------------------------------------

rowId : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A} (a : Atom A) {C′ A′}
    (c′ : ν′ ⊢ C′ ∼ A′)
  → CastCase (id {μ = ν} a) c′
rowId ★ (id ★) = caseId★
rowId ★ (_! c ⦃ () ⦄) d n ★⊑★ r
rowId ★ (？_ c ⦃ () ⦄) d n p ★⊑★
rowId (‵ ι) (id (‵ ι′)) d n ι⊑ι ι⊑ι = caseIdι d n ι⊑ι ι⊑ι
rowId (‵ ι) (id ★) d n ι⊑★ ι⊑★ = caseIdι★ d n ι⊑★ ι⊑★
rowId (‵ ι) (_! ⦃ Gᵍ = ‵ ι′ ⦄ ⦃ G∼★ = g ⦄ (id (‵ ι″)) ⦃ Ans = ns ⦄) d n
    ι⊑ι ι⊑★ =
  caseIdιInj ⦃ g = g ⦄ ⦃ ns = ns ⦄ d n ι⊑ι ι⊑★
rowId (‵ ι) (_! ⦃ Gᵍ = ＇ X ⦄ ()) d n ι⊑ι r
rowId (‵ ι) (_! ⦃ Gᵍ = ★⇒★ ⦄ ()) d n ι⊑ι r
rowId (‵ ι) (_! ⦃ Gᵍ = ∀★ ⦄ ((gen_ ⦃ z∈B = () ⦄ c) ne)) d n ι⊑ι r
rowId (‵ ι) (？_ ⦃ Gᵍ = ‵ ι′ ⦄ ⦃ ★∼G = g ⦄ (id (‵ ι″)) ⦃ Bns = ns ⦄) d n
    ι⊑★ ι⊑ι =
  caseIdιProj ⦃ g = g ⦄ ⦃ ns = ns ⦄ d n ι⊑★ ι⊑ι
rowId (‵ ι) (？_ ⦃ Gᵍ = ＇ X ⦄ ()) d n p ι⊑ι
rowId (‵ ι) (？_ ⦃ Gᵍ = ★⇒★ ⦄ ()) d n p ι⊑ι
rowId (‵ ι) (？_ ⦃ Gᵍ = ∀★ ⦄ ((inst_ ⦃ z∈A = () ⦄ c) ne)) d n p ι⊑ι
rowId (＇ X) (id (＇ Y)) d n (X⊑Y x) (X⊑Y y) = caseVarP d n (X⊑Y x) (X⊑Y y)
rowId (＇ X) (id ★) d n (X⊑★ o) (X⊑★ o′) = caseVarO d n (X⊑★ o) (X⊑★ o′)
-- X paired in the source, left-only in the target: `Y!` (case 7's
-- domain), and the other way: `？Y` (case 7's codomain)
rowId (＇ X) (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ _))) d n
    (X⊑Y x) (X⊑★ o) w h pC pA vl vr (t , r) =
  varAt h (X⊑Y x) (X⊑★ o)
    (ren-refl {μ = νL h} (SubstEnv∼.self (sL h) X))
    (ren-refl {μ = νR h} (toW (sR h) Y eq to★-dynamic))
    (VarI.genTo (varR h (⊒-refl w)) x o eq to★-dynamic n) vl vr r
rowId (＇ X) (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ _))) d n
    (X⊑Y x) (X⊑★ o) w h pC pA vl vr (t , r) =
  varAt h (X⊑Y x) (X⊑★ o)
    (ren-refl {μ = νL h} (SubstEnv∼.self (sL h) X))
    (ren-refl {μ = νR h} (toW (sR h) Y eq to★-cross))
    (VarI.genTo (varR h (⊒-refl w)) x o eq to★-cross n) vl vr r
rowId (＇ X) (_! ⦃ Gᵍ = ‵ ι ⦄ ()) d n (X⊑Y x) (X⊑★ o)
rowId (＇ X) (_! ⦃ Gᵍ = ★⇒★ ⦄ ()) d n (X⊑Y x) (X⊑★ o)
rowId (＇ X) (_! ⦃ Gᵍ = ∀★ ⦄ ((gen_ ⦃ z∈B = () ⦄ c) ne)) d n (X⊑Y x)
    (X⊑★ o)
rowId (＇ X) (？_ ⦃ Gᵍ = ＇ Y ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ _))) d n
    (X⊑★ o) (X⊑Y x) w h pC pA vl vr (t , r) =
  varAt h (X⊑★ o) (X⊑Y x)
    (ren-refl {μ = νL h} (SubstEnv∼.self (sL h) X))
    (ren-refl {μ = νR h} (fromW (sR h) Y eq from★-dynamic))
    (VarI.genFrom (varR h (⊒-refl w)) o x eq from★-dynamic n) vl vr r
rowId (＇ X) (？_ ⦃ Gᵍ = ＇ Y ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ _))) d n
    (X⊑★ o) (X⊑Y x) w h pC pA vl vr (t , r) =
  varAt h (X⊑★ o) (X⊑Y x)
    (ren-refl {μ = νL h} (SubstEnv∼.self (sL h) X))
    (ren-refl {μ = νR h} (fromW (sR h) Y eq from★-cross))
    (VarI.genFrom (varR h (⊒-refl w)) o x eq from★-cross n) vl vr r
rowId (＇ X) (？_ ⦃ Gᵍ = ‵ ι ⦄ ()) d n (X⊑★ o) (X⊑Y x)
rowId (＇ X) (？_ ⦃ Gᵍ = ★⇒★ ⦄ ()) d n (X⊑★ o) (X⊑Y x)
rowId (＇ X) (？_ ⦃ Gᵍ = ∀★ ⦄ ((inst_ ⦃ z∈A = () ⦄ c) ne)) d n (X⊑★ o)
    (X⊑Y x)
