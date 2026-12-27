module experimental.RuntimeImprecision.Extrinsic.CastCases where

-- File Charter:
--   * `proof.LR.CastCases` over runtime imprecision: the definitions there
--     that depend on worlds or interpretations.  The others are imported.

open import Level using (lift)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Nat using (suc; zero)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)
open import Types
open import Consistency
open import CastTerms using ($; Term; Value; _《_》; blame; inj)
open import Reduction using (_—→_; blame-bot-intro; β-id)
open import proof.LR.Precision
open import proof.TypeSafety.Progress using (no-bot-value)
open import proof.LR.Positions using (nvVar)
open import proof.LR.World using (stay)
open import proof.LR.Relation using (≺; ≻)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-stepL; ℰᵍ-blame)
open import proof.LR.ConvBase using (stay; step)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-steps?;
  ℰ-zero)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCase; VarI; caseIdι; caseId★; caseVarO; caseVarP; varW; ι★-at; ℰ-ids)
open import proof.LR.CastCases using (belowBot; castVar; onlyNotIn; untag)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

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
caseAllBotIntro c₁ d n p (∀⊑∀ (∀⊑ᴸ y nv z q)) = ⊥-elim (nvVar nv q)
caseAllBotIntro c₁ d n p (∀⊑ nv z q) = ⊥-elim (belowBot q z)
caseAllBotIntro c₁ d n p (∀⊑ᴸ y nv z q) = ⊥-elim (belowBot q z)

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
  ℰ-ids d n ι⊑★ w (‵ ι) ★ vl vr (ι★-at d n w r)

-- against the injection `ι!`: the right is already a value
caseIdιInj : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {ι}
    ⦃ g : ν′ ⊢ ‵ ι ∼★ ⦄ ⦃ ns : NonStar (‵ ι) ⦄
  → CastCase (id {μ = ν} (‵ ι))
      (_! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = g ⦄ (id (‵ ι)) ⦃ Ans = ns ⦄)
caseIdιInj ≺ zero ι⊑ι ι⊑★ w h pC pA vl vr hyp = ℰ-zero ≺ ι⊑★ w
caseIdιInj ≺ (suc m) ι⊑ι ι⊑★ w h pC pA ($ κ) vr (t , lift (κ , refl , refl)) =
  ℰ-steps? ≺ (suc m) ι⊑★ w (step (β-id ($ κ))) stay ($ κ)
    (($ κ) 《 inj 》) (lift (refl , refl))
caseIdιInj ≻ zero ι⊑ι ι⊑★ w h pC pA vl vr hyp = ℰ-zero ≻ ι⊑★ w
caseIdιInj ≻ (suc m) ι⊑ι ι⊑★ w h pC pA ($ κ) vr (t , lift (κ , refl , refl)) =
  ℰ-steps? ≻ (suc m) ι⊑★ w (step (β-id ($ κ))) stay ($ κ)
    (($ κ) 《 inj 》) (lift (refl , refl))

-- against the projection `？ι`: the right takes the projection step
caseIdιProj : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {ι}
    ⦃ g : ν′ ⊢★∼ ‵ ι ⦄ ⦃ ns : NonStar (‵ ι) ⦄
  → CastCase (id {μ = ν} (‵ ι))
      (？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = g ⦄ (id (‵ ι)) ⦃ Bns = ns ⦄)
caseIdιProj ≺ zero ι⊑★ ι⊑ι w h pC pA vl vr hyp = ℰ-zero ≺ ι⊑ι w
caseIdιProj ≺ (suc m) ι⊑★ ι⊑ι w h pC pA ($ κ)
    (_《_》 ($ κ′) (inj ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Gns = ns₀ ⦄))
    (t , lift (refl , refl)) =
  ℰ-steps? ≺ (suc m) ι⊑ι w (step (β-id ($ κ)))
    (step (untag ⦃ g = ι∼★ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ _ ($ κ))) ($ κ) ($ κ)
    (lift (κ , refl , refl))
caseIdιProj ≻ zero ι⊑★ ι⊑ι w h pC pA vl vr hyp = ℰ-zero ≻ ι⊑ι w
caseIdιProj ≻ (suc m) ι⊑★ ι⊑ι w h pC pA ($ κ)
    (_《_》 ($ κ′) (inj ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Gns = ns₀ ⦄))
    (t , lift (refl , refl)) =
  ℰ-steps? ≻ (suc m) ι⊑ι w (step (β-id ($ κ)))
    (step (untag ⦃ g = ι∼★ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ _ ($ κ))) ($ κ) ($ κ)
    (lift (κ , refl , refl))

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
  VarI.genTo (varW h) x o eq to★-dynamic n vl vr r
rowId (＇ X) (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ _))) d n
    (X⊑Y x) (X⊑★ o) w h pC pA vl vr (t , r) =
  VarI.genTo (varW h) x o eq to★-cross n vl vr r
rowId (＇ X) (_! ⦃ Gᵍ = ‵ ι ⦄ ()) d n (X⊑Y x) (X⊑★ o)
rowId (＇ X) (_! ⦃ Gᵍ = ★⇒★ ⦄ ()) d n (X⊑Y x) (X⊑★ o)
rowId (＇ X) (_! ⦃ Gᵍ = ∀★ ⦄ ((gen_ ⦃ z∈B = () ⦄ c) ne)) d n (X⊑Y x)
    (X⊑★ o)
rowId (＇ X) (？_ ⦃ Gᵍ = ＇ Y ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ _))) d n
    (X⊑★ o) (X⊑Y x) w h pC pA vl vr (t , r) =
  VarI.genFrom (varW h) o x eq from★-dynamic n vl vr r
rowId (＇ X) (？_ ⦃ Gᵍ = ＇ Y ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ _))) d n
    (X⊑★ o) (X⊑Y x) w h pC pA vl vr (t , r) =
  VarI.genFrom (varW h) o x eq from★-cross n vl vr r
rowId (＇ X) (？_ ⦃ Gᵍ = ‵ ι ⦄ ()) d n (X⊑★ o) (X⊑Y x)
rowId (＇ X) (？_ ⦃ Gᵍ = ★⇒★ ⦄ ()) d n (X⊑★ o) (X⊑Y x)
rowId (＇ X) (？_ ⦃ Gᵍ = ∀★ ⦄ ((inst_ ⦃ z∈A = () ⦄ c) ne)) d n (X⊑★ o)
    (X⊑Y x)
