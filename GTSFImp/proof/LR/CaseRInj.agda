module proof.LR.CaseRInj where

-- File Charter:
--   * The right cast alone (`proof.LR.CaseRStatement`) at a right
--     injection `c !` (`injR`), by the ground G:
--       - a variable: c is `id Y`, the source pairs the left variable
--         with Y and the target has it left-only: the base case
--         `VarIR.genToR`;
--       - `ι`, `★ ⇒ ★`, `∀★`: the left type has G's shape (`shapeG`), so
--         the target lifts to the ground (`proof.LR.CaseBInj`, `Lift`;
--         at `ι` the left type is `ι`).  If c is the identity at G the
--         right is already an injection: the source's relation moves to
--         the lifted target (`proof.LR.CaseRTransfer`, `trRF`, `trRA`: a
--         left type below a closed right type), then `injTop`.
--         Otherwise the right takes its `ground` step (counted in `≻`,
--         paid by downward closure), the lemma at c into the lifted
--         target, and the injection (`injTop`).  If c is not the
--         identity but its source and G are equal after the
--         interpretation, a variable at which c injects or projects is
--         read as `★`, which `CastHypR.starFreeR` excludes.
--   * The left-only `∀⊑` shapes need no recursion on the derivation:
--     the lift keeps the left `∀` (`l-all`) and the lemma at c takes it.
--   * Example: left `Λ ƛ x`, right `(ƛ y) ⟨(id ★ ↦ id ★) !⟩`, from
--     `∀X.X→X ⊑ ★→★` to `∀X.X→X ⊑ ★`: the right is an injection; the
--     source's clause lifts to the target's (both bodies `X→X ⊑ ★→★`),
--     and `injTop` adds the injection.

open import Data.Empty using (⊥-elim)
open import Data.Nat using (zero; suc)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≢_; refl; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; inj)
open import Reduction using (ground)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.TypeSafety.Progress using (to-ground; same; other)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰ-resp; 𝒱-resp; ↑ᴵ-refl;
  ≈ᴵ-sym)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-value; ℰ-stepR)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (PreB; preB)
open import proof.LR.GroundAgree using (ShapeRel; shapeOf; shape-cast;
  shape-prec)
open import proof.LR.CastLemma using (toW; ren-refl)
open import proof.LR.CastCases3 using (collapse!ι; collapse!⇒; collapse!∀)
open import proof.LR.CaseBInst using (injAfterι; injAfter∀; injRι; sbOf;
  sfOf; saOf; shape-sb)
open import proof.LR.CaseBRows using (injAfterF)
open import proof.LR.CaseBInj using (lift⇒; lift∀; injTop)
open import proof.LR.Positions using (nvVar)
open import proof.LR.CaseRStatement
open import proof.LR.CaseRHyp using (ιι-at; varR₀)
open import proof.LR.CaseRTransfer using (trRF; trRA)

-- the left type has the shape of the ground
shapeG : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {Φ : Corr Δ Δ′} {A C′ G}
  → Φ ⊢ A ⊑ C′ → ν′ ⊢ C′ ∼ G → C′ ≢ ★ → G ≢ ★
  → ShapeRel Φ (shapeOf A) (shapeOf G)
shapeG p c nc ng = subst (ShapeRel _ _) (shape-cast c nc ng) (shape-prec p nc)

------------------------------------------------------------------------
-- At a closed ground
------------------------------------------------------------------------

bangRι : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} {ι : Base}
    (c : ν′ ⊢ C′ ∼ ‵ ι) ⦃ Cns : NonStar C′ ⦄
  → CastCaseR c
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ ‵ ι ⊑ C′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt dr w δ ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcIR h) Vl Vr
  → ℰ dr n (ι⊑★ {Φ = Φt} {ι = ι}) w δ Vl
      (Vr ⟨ subst∼ (sR h) (_! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ⦃ Ans = Cns ⦄) ⟩)
bangRι {ι = ι} c ih dr n p w h pC vl vr hyp with to-ground (‵ ι) c
bangRι .(id _) ih dr n ι⊑ι w h pC vl vr (t , a) | same =
  ℰ-value dr n ι⊑★ w vl (vr 《 inj 》) (injRι dr n w (ιι-at dr n w a))
bangRι {C′ = C′} {ι = ι} c ih dr n p w h pC vl vr hyp | other C≢
    with substᵗ (σR h) C′ ≟Ty ‵ ι
bangRι {C′ = C′} {ι = ι} c ih dr n p w h pC vl vr hyp | other C≢
    | yes eq = ⊥-elim (collapse!ι (starFreeR h) c C≢ eq)
bangRι {C′ = C′} {ι = ι} c ih ≺ n {Φt = Φt} p w h pC vl vr hyp
    | other C≢ | no ne =
  ℰ-stepR ≺ n ι⊑★ w
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vr ne)
    (injAfterι ≺ n (ι⊑ι {Φ = Φt}) ι⊑★ w
      (λ {k} {w₁} {δ₁} {μ₁} →
        injRι {Φ = Φt} ≺ k w₁ {δ = δ₁} {μ′ = μ₁})
      (ih ≺ n p ι⊑ι w h pC (preB refl) vl vr hyp))
bangRι {C′ = C′} {ι = ι} c ih ≻ zero p w h pC vl vr hyp | other C≢
    | no ne = ℰ-zero ≻ ι⊑★ w
bangRι {C′ = C′} {ι = ι} c ih ≻ (suc m) {Φt = Φt} p w h pC vl vr
    (t , a) | other C≢ | no ne =
  ℰ-stepR ≻ m ι⊑★ w
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vr ne)
    (injAfterι ≻ m (ι⊑ι {Φ = Φt}) ι⊑★ w
      (λ {k} {w₁} {δ₁} {μ₁} →
        injRι {Φ = Φt} ≻ k w₁ {δ = δ₁} {μ′ = μ₁})
      (ih ≻ m p ι⊑ι w h pC (preB refl) vl vr
        (t , 𝒱-down ≻ (n≤1+n m) p w (goodS h) a)))

bangR⇒ : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} (c : ν′ ⊢ C′ ∼ ★ ⇒ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCaseR c
  → ∀ dr n {Φs Φt : Corr Δ Δ′} {A} (p : Φs ⊢ A ⊑ C′)
      (r′ : Φt ⊢ A ⊑ ★ ⇒ ★) (r : Φt ⊢ A ⊑ ★)
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 dr k r′ w₁ δ₁ Ql Qr
     → 𝒱 dr k r w₁ δ₁ Ql
         (Qr ⟨ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (idᵍ {μ = μ₁} ★⇒★)
                 ⦃ Ans = nonstar-⇒ ⦄ ⟩))
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt dr w δ ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcIR h) Vl Vr
  → ℰ dr n r w δ Vl
      (Vr ⟨ subst∼ (sR h)
              (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ Ans = Cns ⦄) ⟩)
bangR⇒ c ih dr n p r′ r f w h pC vl vr hyp with to-ground ★⇒★ c
bangR⇒ .(id ★ ↦ id ★) ih dr n p r′ r f w h pC vl vr (t , a) | same =
  ℰ-value dr n r w vl (vr 《 inj 》) (f (trRF dr n p r′ w h a))
bangR⇒ {C′ = C′} c ih dr n p r′ r f w h pC vl vr hyp | other C≢
    with substᵗ (σR h) C′ ≟Ty ★ ⇒ ★
bangR⇒ {C′ = C′} c ih dr n p r′ r f w h pC vl vr hyp | other C≢
    | yes eq = ⊥-elim (collapse!⇒ (starFreeR h) c C≢ eq)
bangR⇒ {C′ = C′} c ih ≺ n p r′ r f w h pC vl vr hyp | other C≢
    | no ne =
  ℰ-stepR ≺ n r w
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vr ne)
    (injAfterF ≺ n r′ r w f (ih ≺ n p r′ w h pC (preB refl) vl vr hyp))
bangR⇒ {C′ = C′} c ih ≻ zero p r′ r f w h pC vl vr hyp | other C≢
    | no ne = ℰ-zero ≻ r w
bangR⇒ {C′ = C′} c ih ≻ (suc m) p r′ r f w h pC vl vr (t , a)
    | other C≢ | no ne =
  ℰ-stepR ≻ m r w
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vr ne)
    (injAfterF ≻ m r′ r w f
      (ih ≻ m p r′ w h pC (preB refl) vl vr
        (t , 𝒱-down ≻ (n≤1+n m) p w (goodS h) a)))

bangR∀ : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} (c : ν′ ⊢ C′ ∼ `∀ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCaseR c
  → ∀ dr n {Φs Φt : Corr Δ Δ′} {A} (p : Φs ⊢ A ⊑ C′)
      (r′ : Φt ⊢ A ⊑ `∀ ★) (r : Φt ⊢ A ⊑ ★)
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 dr k r′ w₁ δ₁ Ql Qr
     → 𝒱 dr k r w₁ δ₁ Ql
         (Qr ⟨ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ₁} ∀★)
                 ⦃ Ans = nonstar-∀ ⦄ ⟩))
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt dr w δ ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcIR h) Vl Vr
  → ℰ dr n r w δ Vl
      (Vr ⟨ subst∼ (sR h)
              (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ⦃ Ans = Cns ⦄) ⟩)
bangR∀ c ih dr n p r′ r f w h pC vl vr hyp with to-ground ∀★ c
bangR∀ .(∀ᶜ (id ★)) ih dr n p r′ r f w h pC vl vr (t , a) | same =
  ℰ-value dr n r w vl (vr 《 inj 》) (f (trRA dr n p r′ w h a))
bangR∀ {C′ = C′} c ih dr n p r′ r f w h pC vl vr hyp | other C≢
    with substᵗ (σR h) C′ ≟Ty `∀ ★
bangR∀ {C′ = C′} c ih dr n p r′ r f w h pC vl vr hyp | other C≢
    | yes eq = ⊥-elim (collapse!∀ (starFreeR h) c C≢ eq)
bangR∀ {C′ = C′} c ih ≺ n p r′ r f w h pC vl vr hyp | other C≢
    | no ne =
  ℰ-stepR ≺ n r w
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vr ne)
    (injAfter∀ ≺ n r′ r w f (ih ≺ n p r′ w h pC (preB refl) vl vr hyp))
bangR∀ {C′ = C′} c ih ≻ zero p r′ r f w h pC vl vr hyp | other C≢
    | no ne = ℰ-zero ≻ r w
bangR∀ {C′ = C′} c ih ≻ (suc m) p r′ r f w h pC vl vr (t , a)
    | other C≢ | no ne =
  ℰ-stepR ≻ m r w
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vr ne)
    (injAfter∀ ≻ m r′ r w f
      (ih ≻ m p r′ w h pC (preB refl) vl vr
        (t , 𝒱-down ≻ (n≤1+n m) p w (goodS h) a)))

------------------------------------------------------------------------
-- A right `!`, by the ground
------------------------------------------------------------------------

injR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ G : Ty Δ′} ⦃ Gᵍ : Ground G ⦄
    ⦃ G∼★ : ν′ ⊢ G ∼★ ⦄ (c : ν′ ⊢ C′ ∼ G) ⦃ Cns : NonStar C′ ⦄
  → CastCaseR c → CastCaseR (c !)
-- a ground variable: the base case
injR ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ _)) ih d n (X⊑Y x) (X⊑★ o)
    w {δ} h pC pA vl vr (t , a) =
  ℰᵍ-≡ refl (ren-refl {μ = νR h} (toW (sR h) X eq to★-dynamic) _)
    (ℰ-resp d n (X⊑★ o) w (↑ᴵ-refl {w = w} δ)
      (VarIR.genToR (varR₀ h) x o eq to★-dynamic n vl vr
        (𝒱-resp d n (X⊑Y x) w (≈ᴵ-sym (↑ᴵ-refl {w = w} (srcIR h))) a)))
injR ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ _)) ih d n (X⊑Y x) (X⊑★ o)
    w {δ} h pC pA vl vr (t , a) =
  ℰᵍ-≡ refl (ren-refl {μ = νR h} (toW (sR h) X eq to★-cross) _)
    (ℰ-resp d n (X⊑★ o) w (↑ᴵ-refl {w = w} δ)
      (VarIR.genToR (varR₀ h) x o eq to★-cross n vl vr
        (𝒱-resp d n (X⊑Y x) w (≈ᴵ-sym (↑ᴵ-refl {w = w} (srcIR h))) a)))
injR ⦃ Gᵍ = ＇ X ⦄ (id (＇ _)) ih d n (∀⊑ a z p₁) r w h pC pA vl vr hyp =
  ⊥-elim (nvVar a p₁)
injR ⦃ Gᵍ = ＇ X ⦄ (？ c) ⦃ Cns = () ⦄ ih
injR ⦃ Gᵍ = ＇ X ⦄ c@((inst c₀) B≢★) ⦃ Cns = Cns ⦄ ih =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-all Cns)
-- a base type: the left type is `ι`
injR ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ⦃ Cns ⦄ ih d n {A = A} p r w h pC pA
    vl vr hyp
    with shape-sb A {ι} (sbOf (shapeG p c (nonStar≢★ Cns) (λ ())))
injR ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ⦃ Cns ⦄ ih d n p ι⊑★ w h pC pA vl vr
    hyp | refl = bangRι c ih d n p w h pC vl vr hyp
-- `★ ⇒ ★`
injR ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ Cns ⦄ ih d n p r w h pC pA =
  bangR⇒ c ih d n p (proj₁ (lift⇒ r eqF)) r
    (λ {k} {w₁} → injTop (proj₂ (lift⇒ r eqF)) d k w₁ inj tt) w h pC
  where
  eqF = sfOf (shapeG p c (nonStar≢★ Cns) (λ ()))
-- `∀★`
injR ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ⦃ Cns ⦄ ih d n p r w h pC pA =
  bangR∀ c ih d n p (proj₁ (lift∀ r eqA)) r
    (λ {k} {w₁} → injTop (proj₂ (lift∀ r eqA)) d k w₁ inj tt) w h pC
  where
  eqA = saOf (shapeG p c (nonStar≢★ Cns) (λ ()))
