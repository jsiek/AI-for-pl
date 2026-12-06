module proof.LR.CaseRProj where

-- File Charter:
--   * The right cast alone (`proof.LR.CaseRStatement`) at a right
--     projection `？ c` (`projR`), by the ground G:
--       - a variable: c is `id Y`, the source has the left variable
--         left-only and the target pairs it with Y: the base case
--         `VarIR.genFromR`;
--       - `ι`, `★ ⇒ ★`, `∀★`: the left type has G's shape (read off the
--         target), so the source lifts to the ground (`Lift`; at `ι` the
--         left type is `ι`).  The right untags (`projRι`, and
--         `proof.LR.CaseBRows`'s `projRF`, `projRA` from `projTop`: one
--         counted step in `≻`, paid by the source's guard: `G` at `ι ⊑ ★`
--         and `⇒⊑★`, F2's `Gᵇ` at a left-only `∀` into `★`).  If c is the
--         identity at G, the lifted source's relation moves to the target
--         (`trRF`, `trRA`); otherwise the right first takes its `expand`
--         step and the lemma at c follows the untag.  The collapse of c is
--         excluded by `CastHypR.starFreeR`.
--   * The left-only `∀⊑` shapes need no recursion on the derivation:
--     the lift keeps the left `∀` and the lemma at c takes it.
--   * Example: left `Λ ƛ x`, right `(ƛ y) ⟨★⇒★!⟩ ⟨？ (id ★ ↦ id ★)⟩`,
--     from `∀X.X→X ⊑ ★` to `∀X.X→X ⊑ ★→★`.  In `≻` at stage k + 1 the
--     source is the guarded clause, its body read by `Gᵇ` at `funStar`
--     one stage down; the right's `tag-untag` takes k + 1 to k, where the
--     target's clause reads the body at k (`projTop`).

open import Data.Empty using (⊥-elim)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≢_; refl; sym; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; inj; $)
open import Reduction using (expand)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.TypeSafety.Progress using (from-ground; same; other)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰ-resp; 𝒱-resp; ↑ᴵ-refl;
  ≈ᴵ-sym)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-value; ℰ-stepR; ℰ-bind₂;
  ℰ-bind₂ᵀ)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (PreB; preB; PreB-↑)
open import proof.LR.GroundAgree using (ShapeRel; shapeOf; shape-cast;
  shape-prec)
open import proof.LR.CastLemma using (fromW; ren-refl)
open import proof.LR.CastCases using (untag)
open import proof.LR.CastCases2 using (castRen; typedCast)
open import proof.LR.CastCases3 using (collapse？ι; collapse？⇒;
  collapse？∀)
open import proof.LR.CaseBInst using (sbOf; sfOf; saOf; shape-sb)
open import proof.LR.CaseBInj using (Lift; kf; ka; lift⇒; lift∀)
open import proof.LR.CaseBRows using (projRF; projRA)
open import proof.LR.Positions using (nvVar)
open import proof.LR.CaseRStatement
open import proof.LR.CaseRHyp using (varR₀; CastHypR-↑)
open import proof.LR.CaseRTransfer using (trRF; trRA)

-- the left type has the shape of the ground, read off the target
shapeP : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {Φ : Corr Δ Δ′} {A G D′}
  → Φ ⊢ A ⊑ D′ → ν′ ⊢ G ∼ D′ → G ≢ ★ → D′ ≢ ★
  → ShapeRel Φ (shapeOf A) (shapeOf G)
shapeP r c ng nd =
  subst (ShapeRel _ _) (sym (shape-cast c ng nd)) (shape-prec r nd)

------------------------------------------------------------------------
-- The right's untag at `ι`
------------------------------------------------------------------------

projRι : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} w
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)} {ι}
    {ns : NonStar {storeR w} (‵ ι)} {Vl Vr}
  → Value Vl → Value Vr → 𝒱 d n (ι⊑★ {Φ = Φs} {ι = ι}) w δs Vl Vr
  → ℰ d n (ι⊑ι {Φ = Φt} {ι = ι}) w δt Vl
      (Vr ⟨ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = μ′} (‵ ι))
              ⦃ Bns = ns ⦄ ⟩)
projRι ≺ n w ($ κ)
    (_《_》 ($ κ′) (inj ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = g₀ ⦄ ⦃ Gns = ns₀ ⦄))
    (refl , refl) =
  ℰ-stepR ≺ n ι⊑ι w (untag ⦃ g = g₀ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ _ ($ κ))
    (ℰ-value ≺ n ι⊑ι w ($ κ) ($ κ) (κ , refl , refl))
projRι ≻ zero w vl vr a = ℰ-zero ≻ ι⊑ι w
projRι ≻ (suc m) w ($ κ)
    (_《_》 ($ κ′) (inj ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = g₀ ⦄ ⦃ Gns = ns₀ ⦄))
    (refl , refl) =
  ℰ-stepR ≻ m ι⊑ι w (untag ⦃ g = g₀ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ _ ($ κ))
    (ℰ-value ≻ m ι⊑ι w ($ κ) ($ κ) (κ , refl , refl))

------------------------------------------------------------------------
-- After the right's `expand`: the untag, then the lemma at c
------------------------------------------------------------------------

module _ {Δ Δ′} {ν′ : Env∼ Δ′} {G D′ : Ty Δ′} (c : ν′ ⊢ G ∼ D′)
    (ih : CastCaseR c) where

  -- the untag related at a derivation q into the ground
  thenR : ∀ dr s {Φs Φt : Corr Δ Δ′} {A} (q : Φs ⊢ A ⊑ G)
      (r : Φt ⊢ A ⊑ D′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHypR Φs Φt dr w δ ν′)
    → PreB w (δr δ) (σR h) G → PreB w (δr δ) (σR h) D′
    → ∀ {Vl M} → Typedᴿ w (substᵗ (δr δ) G) M
    → ℰ dr s q w (srcIR h) Vl M
    → ℰ dr s r w δ Vl (M ⟨ subst∼ (sR h) c ⟩)
  thenR dr s q r w {δ} h pG pA t R =
    ℰ-bind₂ᵀ dr s q r w {δ₁ = srcIR h} {δ₂ = δ}
      nothing (just (cast (subst∼ (sR h) c))) t R
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ refl (sym (castRen (ρS e) (sR h) c Qr))
          (ih dr k q r _ (CastHypR-↑ h e) (PreB-↑ pG e) (PreB-↑ pA e)
            ql qr (tq , a′)))

------------------------------------------------------------------------
-- A right `？ c` at a closed ground
------------------------------------------------------------------------

projRιCase : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {D′ : Ty Δ′} {ι : Base}
    (c : ν′ ⊢ ‵ ι ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCaseR c
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (r : Φt ⊢ ‵ ι ⊑ D′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt dr w δ ν′)
  → PreB w (δr δ) (σR h) D′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ dr n (ι⊑★ {Φ = Φs} {ι = ι}) w (srcIR h) Vl Vr
  → ℰ dr n r w δ Vl
      (Vr ⟨ subst∼ (sR h) (？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ⦃ Bns = Dns ⦄) ⟩)
projRιCase {ι = ι} c ih dr n r w h pA vl vr hyp with from-ground (‵ ι) c
projRιCase .(id _) ih dr n ι⊑ι w h pA vl vr (t , a) | same =
  projRι dr n w vl vr a
projRιCase {D′ = D′} {ι = ι} c ih dr n r w h pA vl vr hyp | other D≢
    with substᵗ (σR h) D′ ≟Ty ‵ ι
projRιCase {D′ = D′} {ι = ι} c ih dr n r w h pA vl vr hyp | other D≢
    | yes eq = ⊥-elim (collapse？ι (starFreeR h) c D≢ (sym eq))
projRιCase {D′ = D′} {ι = ι} c ih ≺ n {Φs = Φs} r w {δ} h pA vl vr
    (t , a) | other D≢ | no ne =
  ℰ-stepR ≺ n r w
    (expand ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄
      vr (λ eq → ne (sym eq)))
    (thenR c ih ≺ n (ι⊑ι {Φ = Φs} {ι = ι}) r w h (preB refl) pA
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = ‵ ι} (preB refl)
        (preB refl) t
        (？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ (‵ ι)) ⦃ Bns = nonstar-ι ⦄))
      (projRι ≺ n {Φs = Φs} w {δs = srcIR h} vl vr a))
projRιCase {D′ = D′} {ι = ι} c ih ≻ zero r w h pA vl vr hyp
    | other D≢ | no ne = ℰ-zero ≻ r w
projRιCase {D′ = D′} {ι = ι} c ih ≻ (suc m) {Φs = Φs} r w {δ} h pA vl
    vr (t , a) | other D≢ | no ne =
  ℰ-stepR ≻ m r w
    (expand ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄
      vr (λ eq → ne (sym eq)))
    (thenR c ih ≻ m (ι⊑ι {Φ = Φs} {ι = ι}) r w h (preB refl) pA
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = ‵ ι} (preB refl)
        (preB refl) t
        (？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ (‵ ι)) ⦃ Bns = nonstar-ι ⦄))
      (projRι ≻ m {Φs = Φs} w {δs = srcIR h} vl vr
        (𝒱-down ≻ (n≤1+n m) (ι⊑★ {Φ = Φs} {ι = ι}) w (goodS h) a)))

projRF? : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {D′ : Ty Δ′}
    (c : ν′ ⊢ ★ ⇒ ★ ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCaseR c
  → ∀ dr n {Φs Φt : Corr Δ Δ′} {A} {p : Φs ⊢ A ⊑ ★} {p′} → Lift kf p p′
  → (r : Φt ⊢ A ⊑ D′) → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHypR Φs Φt dr w δ ν′)
  → PreB w (δr δ) (σR h) D′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcIR h) Vl Vr
  → ℰ dr n r w δ Vl
      (Vr ⟨ subst∼ (sR h)
              (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ Bns = Dns ⦄) ⟩)
projRF? c ih dr n Lp r w h pA vl vr hyp with from-ground ★⇒★ c
projRF? .(id ★ ↦ id ★) ih dr n {p′ = p′} Lp r w {δ} h pA vl vr (t , a)
    | same =
  ℰ-bind₂ dr n p′ r w {δ₁ = srcIR h} {δ₂ = δ} nothing nothing
    (projRF Lp dr n w vl vr a)
    (λ e k≤ ql qr a′ →
      ℰ-value dr _ r _ ql qr (trRF dr _ p′ r _ (CastHypR-↑ h e) a′))
projRF? {D′ = D′} c ih dr n Lp r w h pA vl vr hyp | other D≢
    with substᵗ (σR h) D′ ≟Ty ★ ⇒ ★
projRF? {D′ = D′} c ih dr n Lp r w h pA vl vr hyp | other D≢ | yes eq =
  ⊥-elim (collapse？⇒ (starFreeR h) c D≢ (sym eq))
projRF? c ih ≺ n {p′ = p′} Lp r w {δ} h pA vl vr (t , a) | other D≢
    | no ne =
  ℰ-stepR ≺ n r w
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vr (λ eq → ne (sym eq)))
    (thenR c ih ≺ n p′ r w h (preB refl) pA
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★} (preB refl)
        (preB refl) t
        (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ ★⇒★) ⦃ Bns = nonstar-⇒ ⦄))
      (projRF Lp ≺ n w vl vr a))
projRF? c ih ≻ zero Lp r w h pA vl vr hyp | other D≢ | no ne =
  ℰ-zero ≻ r w
projRF? c ih ≻ (suc m) {p = p} {p′} Lp r w {δ} h pA vl vr (t , a)
    | other D≢ | no ne =
  ℰ-stepR ≻ m r w
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vr (λ eq → ne (sym eq)))
    (thenR c ih ≻ m p′ r w h (preB refl) pA
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★} (preB refl)
        (preB refl) t
        (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ ★⇒★) ⦃ Bns = nonstar-⇒ ⦄))
      (projRF Lp ≻ m w vl vr (𝒱-down ≻ (n≤1+n m) p w (goodS h) a)))

projRA? : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {D′ : Ty Δ′}
    (c : ν′ ⊢ `∀ ★ ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCaseR c
  → ∀ dr n {Φs Φt : Corr Δ Δ′} {A} {p : Φs ⊢ A ⊑ ★} {p′} → Lift ka p p′
  → (r : Φt ⊢ A ⊑ D′) → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHypR Φs Φt dr w δ ν′)
  → PreB w (δr δ) (σR h) D′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcIR h) Vl Vr
  → ℰ dr n r w δ Vl
      (Vr ⟨ subst∼ (sR h)
              (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ⦃ Bns = Dns ⦄) ⟩)
projRA? c ih dr n Lp r w h pA vl vr hyp with from-ground ∀★ c
projRA? .(∀ᶜ (id ★)) ih dr n {p′ = p′} Lp r w {δ} h pA vl vr (t , a)
    | same =
  ℰ-bind₂ dr n p′ r w {δ₁ = srcIR h} {δ₂ = δ} nothing nothing
    (projRA Lp dr n w vl vr a)
    (λ e k≤ ql qr a′ →
      ℰ-value dr _ r _ ql qr (trRA dr _ p′ r _ (CastHypR-↑ h e) a′))
projRA? {D′ = D′} c ih dr n Lp r w h pA vl vr hyp | other D≢
    with substᵗ (σR h) D′ ≟Ty `∀ ★
projRA? {D′ = D′} c ih dr n Lp r w h pA vl vr hyp | other D≢ | yes eq =
  ⊥-elim (collapse？∀ (starFreeR h) c D≢ (sym eq))
projRA? c ih ≺ n {p′ = p′} Lp r w {δ} h pA vl vr (t , a) | other D≢
    | no ne =
  ℰ-stepR ≺ n r w
    (expand ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄
      vr (λ eq → ne (sym eq)))
    (thenR c ih ≺ n p′ r w h (preB refl) pA
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = `∀ ★} (preB refl)
        (preB refl) t
        (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (∀ᶜ (id ★)) ⦃ Bns = nonstar-∀ ⦄))
      (projRA Lp ≺ n w vl vr a))
projRA? c ih ≻ zero Lp r w h pA vl vr hyp | other D≢ | no ne =
  ℰ-zero ≻ r w
projRA? c ih ≻ (suc m) {p = p} {p′} Lp r w {δ} h pA vl vr (t , a)
    | other D≢ | no ne =
  ℰ-stepR ≻ m r w
    (expand ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄
      vr (λ eq → ne (sym eq)))
    (thenR c ih ≻ m p′ r w h (preB refl) pA
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = `∀ ★} (preB refl)
        (preB refl) t
        (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (∀ᶜ (id ★)) ⦃ Bns = nonstar-∀ ⦄))
      (projRA Lp ≻ m w vl vr (𝒱-down ≻ (n≤1+n m) p w (goodS h) a)))

------------------------------------------------------------------------
-- A right `？`, by the ground
------------------------------------------------------------------------

projR : ∀ {Δ′} {ν′ : Env∼ Δ′} {G D′ : Ty Δ′} ⦃ Gᵍ : Ground G ⦄
    ⦃ ★∼G : ν′ ⊢★∼ G ⦄ (c : ν′ ⊢ G ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCaseR c → CastCaseR (？ c)
-- a ground variable: the base case
projR ⦃ Gᵍ = ＇ Y ⦄ (_! c) ⦃ Dns = () ⦄ ih
projR ⦃ Gᵍ = ＇ Y ⦄ c@((gen c₀) A≢★) ⦃ Dns = b ⦄ ih =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-all b)
projR ⦃ Gᵍ = ＇ Y ⦄ (id (＇ _)) ih d n p (∀⊑ a z r₁) w h pC pA vl vr hyp =
  ⊥-elim (nvVar a r₁)
projR ⦃ Gᵍ = ＇ Y ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ _)) ih d n (X⊑★ o) (X⊑Y x)
    w {δ} h pC pA vl vr (t , a) =
  ℰᵍ-≡ refl (ren-refl {μ = νR h} (fromW (sR h) Y eq from★-dynamic) _)
    (ℰ-resp d n (X⊑Y x) w (↑ᴵ-refl {w = w} δ)
      (VarIR.genFromR (varR₀ h) o x eq from★-dynamic n vl vr
        (𝒱-resp d n (X⊑★ o) w (≈ᴵ-sym (↑ᴵ-refl {w = w} (srcIR h))) a)))
projR ⦃ Gᵍ = ＇ Y ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ _)) ih d n (X⊑★ o) (X⊑Y x)
    w {δ} h pC pA vl vr (t , a) =
  ℰᵍ-≡ refl (ren-refl {μ = νR h} (fromW (sR h) Y eq from★-cross) _)
    (ℰ-resp d n (X⊑Y x) w (↑ᴵ-refl {w = w} δ)
      (VarIR.genFromR (varR₀ h) o x eq from★-cross n vl vr
        (𝒱-resp d n (X⊑★ o) w (≈ᴵ-sym (↑ᴵ-refl {w = w} (srcIR h))) a)))
-- a base type: the left type is `ι`
projR ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ⦃ Dns ⦄ ih d n {A = A} p r w h pC pA
    vl vr hyp
    with shape-sb A {ι} (sbOf (shapeP r c (λ ()) (nonStar≢★ Dns)))
projR ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ⦃ Dns ⦄ ih d n ι⊑★ r w h pC pA vl vr
    hyp | refl = projRιCase c ih d n r w h pA vl vr hyp
-- `★ ⇒ ★`
projR ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ Dns ⦄ ih d n p r w h pC pA =
  projRF? c ih d n (proj₂ (lift⇒ p eqF)) r w h pA
  where
  eqF = sfOf (shapeP r c (λ ()) (nonStar≢★ Dns))
-- `∀★`
projR ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ⦃ Dns ⦄ ih d n p r w h pC pA =
  projRA? c ih d n (proj₂ (lift∀ p eqA)) r w h pA
  where
  eqA = saOf (shapeP r c (λ ()) (nonStar≢★ Dns))
