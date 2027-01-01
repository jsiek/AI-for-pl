module proof.LR.Case7Gen where

-- File Charter:
--   * Case 7 into `∀⊑∀` (`MainG`): a left `∀ᶜ c` against a right
--     `gen c′` (embedded as `νᶜ`), X left-only in the source (`∀⊑`),
--     paired in the target.  Example: left `∀ᶜ (id X ↦ id X)` from
--     `∀X.X→X`, right `gen (？X ↦ X!)` from `★→★` to `∀X.X→X`.
--   * At a clause of the target's pair clause (a future w′, new names α
--     and β): the left takes `β-∀•`, the right `β-ν•`,
--     `(W ⟨ νᶜ c ⟩) • —→ ⇑ᵗᵐ W ⟨ c ⟩` (`genStep`).  The producer takes
--     the source's left-only clause in the world `midW w′ np` (w′ with
--     β's binding, and the right scope of `pairW`) at the new name α
--     whose entry is the target's behind a right tag at β (`tagE`), and
--     returns its tag (fix A+).  That world, with α, differs from
--     `pairW w′ np t` only in the tags, which agree pointwise
--     (`proof.LR.TagSwap`).
--   * The induction hypothesis is at the source `gonly Φs` (the source
--     derivation renamed by `toGonly`) and the target `pair Φt`.  Its
--     hypotheses (`hypGen`): the old variables as in
--     `proof.LR.Case7Pair`; at X the base cases:
--       - `genFromBase` (`VarI.genFrom`, the `gen` body's `？β`): the
--         right value is tagged at β (`untagE`), and `tag-untag` takes
--         the tag off; the left's `id α` steps by `β-id`;
--       - `genToBase` (`VarI.genTo`, flipped, the body's `β!`): the right
--         value is tagged at β, a value.

open import Data.Fin using (suc; zero)
open import Data.List using (_∷_)
open import Data.Maybe using (just)
open import Data.Nat using (_≤_; suc; zero; ℕ)
open import Data.Nat.Properties using (<⇒≤)
open import Data.Product using (_,_; _×_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; cong₂;
  refl; subst; sym; trans)
open import Data.Vec using (Vec; _∷_; lookup)
open import Types
open import Consistency
open import Coercion using (SealEnv; Sealed; _‼ˢ_; flipˢ; keepˢ; kept; projVar;
  renameᵐ⇝; sealed⁺; sealed⁻; tagVar; ⌈_⌉ˢ)
import Coercion as C
open import CastTerms using ($; Term; Value; _•; _⟨_⟩; _《_》; all; fun; inj;
  renameᵗᵐ; seal; ƛ_; Λ_; νᵥ; ⇑ᵗᵐ)
open import Reduction using (_—→_; applyStore; bind; β-id; β-∀•; β-ν•;
  tag-untag)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import proof.TypeInTermSubst using (StoreRename-wk-bind; renameᵗ-id;
  renameᵗᵐ-preserves-Value; toRename-id-eq)
open import proof.TermRename using (renameᵗᵐ-∘)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import proof.LR.Precision
open import proof.LR.CastLemma using (EnvAt; castˢ; evC; fromW; keepC; ren≡★;
  sealE; sealok-bind; toW; castRel; 𝒱→only; CastCase; CastHyp; CastHyp-↑;
  CastRel; CastRel-map; VarI; _⟪_⟫; eL; eR; es; igR; okR; rvN-pair; sL; sR;
  srcI; starFree; starFreeR; var; varF; σL; σR; ℰ-conv; 𝒱-at; envAt; evE;
  keepE; atE; toW-≅; fromW-≅; ≅ᶜ-⟨⟩ˢ; only≢★)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.StoreSteps using (Step1-grows; coh-step; map-renameTy-id;
  map-renameTy-∘; ∘↪-idʳ; ∘↪-idˡ; stay)
open import proof.LR.InterpProps using (mvXY; mvX★; Typedᴿ-≡; entry-≡;
  leaf-ren≡; ℰᵍ-≡; 𝒱-XY; 𝒱-X★; SealedAt)
open import proof.LR.Expression using (Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-down; ℰ-value)
open import proof.LR.ConvBase using (stay; step; ℰ-steps?)
open import proof.LR.Iff using (from; to)
open import proof.LR.SubstLemma using (RenI; RenI-↑; ren-ty; rleaf; rr≡; 𝒱-ren)
open import proof.LR.PrecisionSubst using (renᵖ; CRen; ρl; ρr; ren↔; renOnly;
  renRv)
open import proof.LR.ConvLemma using (PreB; PreB-↑; pre≡)
open import proof.LR.CastSubst using (Agree; agree-flip; ig-gen; renAfter;
  aself; ato; afrom; acto; acfrom; agree-ren; ren-≅; irr; hrefl; ≅-sym)
open import proof.LR.CastCases2 using (castRen; ℰ-both)
open import proof.LR.Case7Body using (extAgree; extEnvAt; wkAt; Typedᴿ-only)
open import proof.LR.Case7Pair using (PreB-pair; δTP)
open import proof.LR.TagSwap using (swapW; ℰ-swap)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses

untagStep : ∀ {Θ} {μ ν : Env∼ Θ} {Y X} {W : Term Θ} (g : μ ⊢ ＇ Y ∼★)
    (s : ν ⊢★∼ ＇ X) → Y ≡ X → Value W
  → W ⟨ C._! ⦃ ＇ Y ⦄ ⦃ g ⦄ (C.id (＇ Y)) ⦃ nonstar-X ⦄ ⟩
      ⟨ C.？_ ⦃ ＇ X ⦄ ⦃ s ⦄ (C.id (＇ X)) ⦃ nonstar-X ⦄ ⟩ —→ W
untagStep g s refl vW = tag-untag ⦃ ＇ _ ⦄ ⦃ g ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ vW

------------------------------------------------------------------------
-- VarI under the `gen` variable
------------------------------------------------------------------------

-- the casts of the old variables, along an environment that agrees with
-- its extension
module Side {Δ Θ} {μ₁ : Env∼ Δ} {μ₂ : Env∼ (suc Δ)} {ν₁ ν₂ νC : Env∼ Θ}
    {σ₁ : Δ ⇒ˢ Θ} {σ₂ : suc Δ ⇒ˢ Θ} {s₁ : SubstEnv∼ μ₁ ν₁ σ₁}
    {s₂ : SubstEnv∼ μ₂ ν₂ σ₂} (e₁ : SealEnv ν₁ νC) (e₂ : SealEnv ν₂ νC)
    (a : Agree suc s₁ s₂) where

  self≡ : ∀ Z V → castˢ e₁ (SubstEnv∼.self s₁ Z) V
    ≡ castˢ e₂ (SubstEnv∼.self s₂ (suc Z)) V
  self≡ Z V = ≅ᶜ-⟨⟩ˢ V e₁ e₂ refl (≅-sym (aself a Z))

  to≡ : ∀ Z {u} (eq₂ : μ₂ ‼ suc Z ≡ u) (eq₁ : μ₁ ‼ Z ≡ u) t V
    → castˢ e₁ (toW s₁ Z eq₁ t) V ≡ castˢ e₂ (toW s₂ (suc Z) eq₂ t) V
  to≡ Z eq₂ eq₁ t V = ≅ᶜ-⟨⟩ˢ V e₁ e₂ refl (≅-sym (toW-≅ a Z eq₂ eq₁ t))

  from≡ : ∀ Z {u} (eq₂ : μ₂ ‼ suc Z ≡ u) (eq₁ : μ₁ ‼ Z ≡ u) t V
    → castˢ e₁ (fromW s₁ Z eq₁ t) V ≡ castˢ e₂ (fromW s₂ (suc Z) eq₂ t) V
  from≡ Z eq₂ eq₁ t V =
    ≅ᶜ-⟨⟩ˢ V e₁ e₂ refl (≅-sym (fromW-≅ a Z eq₂ eq₁ t))

------------------------------------------------------------------------
-- Environments under `gen`, read in a future
------------------------------------------------------------------------

-- the `gen` extension has the environment's casts, shifted
agree-gen : ∀ {Δ Θ} {μ : Env∼ Δ} {νE : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ νE σ)
  → Agree suc (renAfter {ν′ = genᵐ νE} suc (λ Y → refl) s)
      (gen-SubstEnv∼ s)
aself (agree-gen s) X = hrefl
ato (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.to-★ s X) e e′)
afrom (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.from-★ s X) e e′)
acto (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-to-★ s X) e e′)
acfrom (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-from-★ s X) e e′)

module _ {Θ Θ′} {νE νC : Env∼ Θ} {ρ : suc Θ ↪ᵗ Θ′} (π : Θ ↪ᵗ Θ′)
    (hπ : ∀ X → toRenameᵗ ρ (suc X) ≡ toRenameᵗ π X)
    (k : EnvAt ρ (genᵐ νE) (genᵐ νC)) where

  genEnvAt : EnvAt π νE νC
  genEnvAt = envAt
    (λ X → trans (cong (evE k ‼_) (sym (hπ X))) (keepE k (suc X)))
    (λ X → trans (cong (evC k ‼_) (sym (hπ X))) (keepC k (suc X)))
    (sealE k)

  genAgree : ∀ {Δ} {μ : Env∼ Δ} {σ} (s : SubstEnv∼ μ νE σ)
    → Agree suc (atE genEnvAt s) (atE k (gen-SubstEnv∼ s))
  genAgree s = agree-ren {ν₂ = evE k} {evE k} suc (toRenameᵗ ρ)
    (toRenameᵗ π) (λ Y → refl) (keepE k) (keepE genEnvAt) refl hπ
    (agree-gen s)

private
------------------------------------------------------------------------
-- The right's step, preimages, typing, worlds
------------------------------------------------------------------------

  ⌈left⌉ : ∀ {Θ} {μ ν : Env∼ Θ} {A A′ B} (E : A ≡ A′) (c : μ ⊢ A ∼ B)
      (s : SealEnv μ ν) (Q : Term Θ)
    → Q ⟨ ⌈ subst-left-∼ E c ⌉ˢ s ⟩ ≡ Q ⟨ ⌈ c ⌉ˢ s ⟩
  ⌈left⌉ refl c s Q = refl

  —→-≡ : ∀ {Θ} {M N N′ : Term Θ} → M —→ N → N ≡ N′ → M —→ N′
  —→-≡ st refl = st

-- `β-ν•` at a right `gen` cast at a value
genStep : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} {D : Ty (suc Δ′)}
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★) {Φs : Corr Δ Δ′} {A}
    (Anv : NonVar A) (p₁ : only Φs ⊢ A ⊑ C′) {Θ} {νR νC : Env∼ Θ}
    {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ) (e : SealEnv νR νC)
    {V : Term Θ}
  → Value V
  → castˢ e (subst∼ s ((gen c′) C≢★)) V •
    —→ castˢ (keepˢ e) (subst∼ (gen-SubstEnv∼ s) c′) (⇑ᵗᵐ V)
genStep {C′ = C′} c′ C≢★ Anv p₁ {σ = σ} s e v
    with substᵗ σ C′ ≟Ty ★
genStep {C′ = C′} c′ C≢★ Anv p₁ {σ = σ} s e v | yes eq =
  ⊥-elim (only≢★ σ p₁ Anv C≢★ eq)
genStep {C′ = C′} ⦃ Dnv ⦄ ⦃ zD ⦄ c′ C≢★ Anv p₁ {σ = σ} s e {V} v
    | no ne =
  —→-≡
    (β-ν• ⦃ Bnv = substNonVar (extsᵗ σ) Dnv ⦄
      ⦃ z∈B = subst-∈ᵗ zD var-∈ ⦄ v ne)
    (⌈left⌉ (substᵗ-shift σ C′) (subst∼ (gen-SubstEnv∼ s) c′) (keepˢ e)
      (⇑ᵗᵐ V))

-- the source's left-only variable, read as `gen`'s orphan
toGonly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → CRen (only Φ) (gonly Φ)
ρl toGonly X = X
ρr toGonly Y = suc Y
ren↔ toGonly (↔-only x) = ↔-gonly x
renOnly toGonly only-here = only-gonly-here
renOnly toGonly (only-only o) = only-gonly o
renRv toGonly (rv-only y) = rv-gonly y

------------------------------------------------------------------------
-- Tagged right values
------------------------------------------------------------------------

-- the right's untag, at any variable whose store name reads as β
Untag : (w : World) → TyVar (ΔR w) → Term (storeR w) → Term (storeR w)
  → Set
Untag w β Vr W = ∀ {ν : Env∼ (storeR w)} {X} (s : ν ⊢★∼ ＇ X)
  → toRenameᵗ (ιʷ w) X ≡ β
  → Vr ⟨ C.？_ ⦃ ＇ X ⦄ ⦃ s ⦄ (C.id (＇ X)) ⦃ nonstar-X ⦄ ⟩ —→ W

-- a right value under a tag
untagW : ∀ d n (w : World) {D} {β : TyVar (ΔR w)} {V Vr}
  → Value Vr → 𝒱ᴿ d n w (tagᴿ D β) V Vr
  → Σ[ W ∈ Term (storeR w) ] (Value W × Untag w β Vr W × 𝒱ᴿ d n w D V W)
untagW d n w (ƛ N) ()
untagW d n w (Λ v) ()
untagW d n w ($ κ) ()
untagW d n w (_《_》 {V = W} vW
    (inj ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄)) (eY , r) =
  W , vW ,
  (λ s eX → untagStep g s
    (toRenameᵗ-injective (ιʷ w) (trans eY (sym eX))) vW) ,
  r
untagW d n w (vW 《 inj ⦃ Gᵍ = ‵ ι ⦄ 》) (() , r)
untagW d n w (vW 《 inj ⦃ Gᵍ = ★⇒★ ⦄ 》) (() , r)
untagW d n w (vW 《 inj ⦃ Gᵍ = ∀★ ⦄ 》) (() , r)
untagW d n w (vW 《 fun 》) (() , r)
untagW d n w (vW 《 all 》) (() , r)
untagW d n w (vW 《 νᵥ ne gs 》) (() , r)
untagW d n w (vW 《 seal 》) (() , r)

-- the same under the left's seal
untagE : ∀ d n (w : World) E {β} {Vl : Term (ΔL w)} {Vr}
  → Value Vl → Value Vr → SealedAt d n w (tagE E β) Vl Vr
  → Σ[ W ∈ Term (storeR w) ]
      (Value W × Untag w β Vr W × SealedAt d n w E Vl W)
untagE d n w (sealᴸ α A D) (ƛ N) vr ()
untagE d n w (sealᴸ α A D) (Λ v) vr ()
untagE d n w (sealᴸ α A D) ($ κ) vr ()
untagE d n w (sealᴸ α A D) (v 《 i 》) vr (is , r) =
  let W , vW , u , r′ = untagW d n w vr r in W , vW , u , (is , r′)

-- the tag added
tagV : ∀ d n (w : World) E {β} {μ : Env∼ (storeR w)} {Y}
    (g′ : μ ⊢ ＇ Y ∼★) → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {Vl : Term (ΔL w)} {Vr}
  → Value Vl → SealedAt d n w E Vl Vr
  → SealedAt d n w (tagE E β) Vl
      (Vr ⟨ C._! ⦃ ＇ Y ⦄ ⦃ g′ ⦄ (C.id (＇ Y)) ⦃ nonstar-X ⦄ ⟩)
tagV d n w (sealᴸ α A D) g′ eY (ƛ N) ()
tagV d n w (sealᴸ α A D) g′ eY (Λ v) ()
tagV d n w (sealᴸ α A D) g′ eY ($ κ) ()
tagV d n w (sealᴸ α A D) g′ eY (v 《 i 》) (is , r) = is , (eY , r)

------------------------------------------------------------------------
-- The base cases at the `gen` variable
------------------------------------------------------------------------

-- `？β` against the left's `id α`: the right's `tag-untag`
genFromBase : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} (w : World)
    {δs δt : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ΘL ΘR}
    {σL : ΘL ↪ᵗ ΔL w} {σR : ΘR ↪ᵗ ΔR w} (E : Entry ΘL ΘR) {β : TyVar ΘR}
  → leaf δs zero ≡ renE σL σR (tagE E β)
  → leaf δt zero ≡ renE σL σR E
  → ∀ {μ : Env∼ (ΔL w)} {Y} {νE νC : Env∼ (storeR w)} (s : SealEnv νE νC)
      {X u v} (x : Sealed u v) (eq : u ≡ ★∼X) (νX : νC ‼ X ≡ v)
  → v ≡ ★∼X → toRenameᵗ (ιʷ w) X ≡ toRenameᵗ σR β
  → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
      (X⊑Y (↔-here {Φ = Φt})) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩)
      (λ V → V ⟨ projVar s x eq νX (id (＇ X)) nonstar-X ⟩)
genFromBase d k w {δs} {δt} E@(sealᴸ α A D) ls≡ lt≡ s kept eq νX vX eα =
  castRel λ vl vr a →
    let W , vW , ut , r = untagE d k w (renE _ _ E) vl vr
          (entry-≡ d k w ls≡ (from (𝒱-X★ d k only-gonly-here w {δs}) a))
    in
    ℰ-steps? d k (X⊑Y ↔-here) w {δt} (step (β-id vl))
      (step (ut (★∼Xᵍ (trans νX eq)) eα)) vl vW
      (to (𝒱-XY d k ↔-here w {δt}) (entry-≡ d k w (sym lt≡) r))
genFromBase d k w E ls≡ lt≡ s sealed⁻ eq νX () eα
genFromBase d k w E ls≡ lt≡ s sealed⁺ () νX vX eα

-- `β!` against the left's `id α`: the right is a value tagged at β
genToBase : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} (w : World)
    {δs δt : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ΘL ΘR}
    {σL : ΘL ↪ᵗ ΔL w} {σR : ΘR ↪ᵗ ΔR w} (E : Entry ΘL ΘR) {β : TyVar ΘR}
  → leaf δs zero ≡ renE σL σR E
  → leaf δt zero ≡ renE σL σR (tagE E β)
  → ∀ {μ : Env∼ (ΔL w)} {Y} {νE νC : Env∼ (storeR w)} (s : SealEnv νE νC)
      {X u v} (x : Sealed u v) (eq : u ≡ X∼★) (νX : νC ‼ X ≡ v)
  → v ≡ X∼★ → toRenameᵗ (ιʷ w) X ≡ toRenameᵗ σR β
  → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
      (X⊑★ (only-gonly-here {Φ = Φt})) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩)
      (λ V → V ⟨ tagVar s x eq νX (id (＇ X)) nonstar-X ⟩)
genToBase d k w {δs} {δt} E@(sealᴸ α A D) ls≡ lt≡ s {X = X} kept eq νX vX
    eα = castRel λ vl vr a →
  ℰ-steps? d k (X⊑★ only-gonly-here) w {δt} (step (β-id vl)) stay vl
    (vr 《 inj ⦃ ＇ X ⦄ ⦃ X∼★ᵍ (trans νX eq) ⦄ ⦃ nonstar-X ⦄ 》)
    (to (𝒱-X★ d k only-gonly-here w {δt})
      (entry-≡ d k w (sym lt≡)
        (tagV d k w (renE _ _ E) (X∼★ᵍ (trans νX eq)) eα vl
          (entry-≡ d k w ls≡ (from (𝒱-XY d k ↔-here w {δs}) a)))))
genToBase d k w E ls≡ lt≡ s sealed⁺ eq νX () eα
genToBase d k w E ls≡ lt≡ s sealed⁻ () νX vX eα

-- the old variables' relations, between an interpretation and its
-- extension by one variable on both sides
module Old (d : Dir) (w : World) {Δ Δ′}
    {δ₁ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂ : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)}
    (lv : ∀ Z → leaf δ₁ Z ≡ leaf δ₂ (suc Z)) where

  dnP : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z Y Y₂}
      (x₁ : Ψ₁ ∋ Z ↔ Y) (x₂ : Ψ₂ ∋ suc Z ↔ Y₂) {m} V V′
    → 𝒱 d m (X⊑Y x₂) w δ₂ V V′ → 𝒱 d m (X⊑Y x₁) w δ₁ V V′
  dnP x₁ x₂ {m} V V′ =
    mvXY d m w x₂ x₁ δ₂ δ₁ V V′
      (sym (lv _))

  dnO : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z}
      (o₁ : Ψ₁ ∋ Z only) (o₂ : Ψ₂ ∋ suc Z only) {m} V V′
    → 𝒱 d m (X⊑★ o₂) w δ₂ V V′ → 𝒱 d m (X⊑★ o₁) w δ₁ V V′
  dnO o₁ o₂ {m} V V′ =
    mvX★ d m w o₂ o₁ δ₂ δ₁ V V′
      (sym (lv _))

  upP : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z Y Y₂}
      (x₁ : Ψ₁ ∋ Z ↔ Y) (x₂ : Ψ₂ ∋ suc Z ↔ Y₂) {m} w′ (e : w′ ⊒ w)
      {V V′}
    → 𝒱 d m (X⊑Y x₁) w′ (δ₁ ↑ᴵ e) V V′
    → 𝒱 d m (X⊑Y x₂) w′ (δ₂ ↑ᴵ e) V V′
  upP x₁ x₂ {m} w′ e {V} {V′} =
    mvXY d m w′ x₁ x₂ (δ₁ ↑ᴵ e) (δ₂ ↑ᴵ e) V V′
      (leaf-ren≡ (ρL e) (ρR e) δ₁ δ₂ (lv _))

  upO : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z}
      (o₁ : Ψ₁ ∋ Z only) (o₂ : Ψ₂ ∋ suc Z only) {m} w′ (e : w′ ⊒ w)
      {V V′}
    → 𝒱 d m (X⊑★ o₁) w′ (δ₁ ↑ᴵ e) V V′
    → 𝒱 d m (X⊑★ o₂) w′ (δ₂ ↑ᴵ e) V V′
  upO o₁ o₂ {m} w′ e {V} {V′} =
    mvX★ d m w′ o₁ o₂ (δ₁ ↑ᴵ e) (δ₂ ↑ᴵ e) V V′
      (leaf-ren≡ (ρL e) (ρR e) δ₁ δ₂ (lv _))

-- X left-only in the source (`gonly`), paired in the target; the right
-- binder is `gen`'s (mode `★∼X`)
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂}
    {sR₂ : SubstEnv∼ (genᵐ ν′) νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    module S = Old d w {δ₁ = δ₁s} {δ₂ = δ₂s} lvs
    module T = Old d w {δ₁ = δ₁t} {δ₂ = δ₂t} lvt
    module L = Side eL₁ eL₂ aL
    module R = Side eR₁ eR₂ aR

  VarI-extG : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
         (X⊑Y (↔-here {Φ = Φt})) w δ₂s δ₂t
         (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
         (castˢ eR₂ (fromW sR₂ zero refl from★-dynamic)))
    → VarI (gonly Φs) (pair Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extG v new) (↔-gonly {X = Z} {Y = Y′} x) (↔-pair x′)
      k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upP x′ (↔-pair x′))
      (L.self≡ Z) (R.self≡ Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extG v new) (↔-gonly {X = Z} x) (↔-pair x′) k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upP x′ (↔-pair x′))
      (L.self≡ Z) (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extG v new) (only-gonly {X = Z} o) (only-pair o′) k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (T.upO o′ (only-pair o′))
      (L.self≡ Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extG v new) (↔-gonly {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (λ w′ e a → a)
      (L.to≡ Z eq eq t) (R.to≡ Y′ eq′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extG v new) only-gonly-here refl ()
  VarI.toO (VarI-extG v new) (only-gonly {X = Z} o) eq t k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (λ w′ e a → a)
      (L.to≡ Z eq eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extG v new) ↔-here refl ()
  VarI.fromP (VarI-extG v new) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ V V′ a → a) (T.upP x (↔-pair x))
      (L.from≡ Z eq eq t) (R.from≡ Y′ eq′ eq′ t′)
      (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extG v new) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (λ V V′ a → a) (T.upO o (only-pair o))
      (L.from≡ Z eq eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extG v new) (↔-gonly {X = Z} {Y = Y′} x) (only-pair o)
      eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upO o (only-pair o))
      (L.self≡ Z) (R.to≡ Y′ eq′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extG v new) only-gonly-here ↔-here refl from★-dynamic
      k =
    new k
  VarI.genFrom (VarI-extG v new) (only-gonly {X = Z} o) (↔-pair {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (T.upP x (↔-pair x))
      (L.self≡ Z) (R.from≡ Y′ eq′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

-- the same flipped: X paired in the source, left-only (`gonly`) in the
-- target; the right binder has the flipped mode `X∼★`
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂}
    {sR₂ : SubstEnv∼ (instᵐ ν′) νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    module S = Old d w {δ₁ = δ₁s} {δ₂ = δ₂s} lvs
    module T = Old d w {δ₁ = δ₁t} {δ₂ = δ₂t} lvt
    module L = Side eL₁ eL₂ aL
    module R = Side eR₁ eR₂ aR

  VarI-extGF : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
         (X⊑★ (only-gonly-here {Φ = Φt})) w δ₂s δ₂t
         (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
         (castˢ eR₂ (toW sR₂ zero refl to★-dynamic)))
    → VarI (pair Φs) (gonly Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extGF v new) (↔-pair {X = Z} {Y = Y′} x) (↔-gonly x′)
      k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upP x′ (↔-gonly x′))
      (L.self≡ Z) (R.self≡ Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extGF v new) (↔-pair {X = Z} x) (↔-gonly x′) k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upP x′ (↔-gonly x′))
      (L.self≡ Z) (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extGF v new) (only-pair {X = Z} o) (only-gonly o′) k =
    CastRel-map d k w (S.dnO o (only-pair o)) (T.upO o′ (only-gonly o′))
      (L.self≡ Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extGF v new) ↔-here refl ()
  VarI.toP (VarI-extGF v new) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (λ w′ e a → a)
      (L.to≡ Z eq eq t) (R.to≡ Y′ eq′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extGF v new) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (S.dnO o (only-pair o)) (λ w′ e a → a)
      (L.to≡ Z eq eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extGF v new) (↔-gonly {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (λ V V′ a → a) (T.upP x (↔-gonly x))
      (L.from≡ Z eq eq t) (R.from≡ Y′ eq′ eq′ t′)
      (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extGF v new) only-gonly-here refl ()
  VarI.fromO (VarI-extGF v new) (only-gonly {X = Z} o) eq t k =
    CastRel-map d k w (λ V V′ a → a) (T.upO o (only-gonly o))
      (L.from≡ Z eq eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extGF v new) ↔-here only-gonly-here refl to★-dynamic
      k =
    new k
  VarI.genTo (VarI-extGF v new) (↔-pair {X = Z} {Y = Y′} x) (only-gonly o)
      eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upO o (only-gonly o))
      (L.self≡ Z) (R.to≡ Y′ eq′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extGF v new) (only-pair {X = Z} o)
      (↔-gonly {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (S.dnO o (only-pair o)) (T.upP x (↔-gonly x))
      (L.self≡ Z) (R.from≡ Y′ eq′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

------------------------------------------------------------------------
-- The hypotheses under `gen`
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (np : NewPair w)
    (t : Entry (suc (ΔL w)) (ΔRᴺ np)) where

  private
    W₀ : World
    W₀ = pairW w np t

    eP : W₀ ⊒ w
    eP = pairW⊒ w np t

  -- the source's entries: the new name's is the target's behind a tag
  lsG : Vec (Entry (suc (ΔL w)) (ΔRᴺ np)) (suc Δ)
  lsG = tagE (entryᴺ np) (βᴺ np) ∷ renEs wk↪ᵗ (ρᴺ np) (es h)

  hypGen : CastHyp (gonly Φs) (pair Φt) d W₀ (δTP h np t) (extᵐ ν)
    (genᵐ ν′)
  hypGen = record
    { σL = extsᵗ (σL h)
    ; sL = ext-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = extsᵗ (σR h)
    ; sR = gen-SubstEnv∼ (sR h)
    ; eR = keepˢ (eR h)
    ; es = lsG
    ; starFree = λ
        { zero ne eq → ne refl
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = λ
        { zero ne ()
        ; (suc Y) ne eq → starFreeR h Y ne (ren≡★ suc eq) }
    ; okR = sealok-bind (okR h)
    ; igR = ig-gen (igR h)
    ; rvN = λ { (inj₁ (rv-gonly y)) → rvN-pair h np t ★∼X (inj₁ y)
              ; (inj₂ (rv-pair y)) → rvN-pair h np t ★∼X (inj₂ y) }
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ W₀)
        (kL : EnvAt (ρL e‴) (extᵐ (CastHyp.νL h)) (extᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (genᵐ (CastHyp.νR h)) (genᵐ (CastHyp.νCR h)))
      where

      E : w‴ ⊒ w
      E = ⊒-trans e‴ eP

      kL₁ = extEnvAt (ρL E) (wkAt (ρL e‴)) kL
      kR₁ = genEnvAt (ρS E) (wkAt (ρS e‴)) kR
      aL = extAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)
      aR = genAgree (ρS E) (wkAt (ρS e‴)) kR (sR h)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
        ≡ leaf ((δTP h np t ⟪ lsG ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) (srcI h) Z

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δTP h np t ↑ᴵ e‴) (suc Z)
      lvt Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) δ Z

      -- β's store name, read in w‴
      π0 = toRenameᵗ (ρS e‴) zero

      eα : toRenameᵗ (ιʷ w‴) π0 ≡ toRenameᵗ (ρR e‴) (βᴺ np)
      eα = sym (coh e‴ zero)

      fT : flipᵐ (evC kR) ‼ π0 ≡ X∼★
      fT = trans (flipᵐ-‼ (evC kR) π0) (cong flipVar∼ (keepC kR zero))

      var₂ = VarI-extG d w‴ lvs lvt aL aR (var h E kL₁ kR₁)
        (λ k → genFromBase d k w‴ (entryᴺ np) refl refl (sealE kR)
          (sealE kR ‼ˢ π0) _ refl (keepC kR zero) eα)

      varF₂ = VarI-extGF d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)
        (λ k → genToBase d k w‴ (entryᴺ np) refl refl
          (flipˢ (sealE kR)) (flipˢ (sealE kR) ‼ˢ π0) _ refl fT eα)

-- a preimage under a binder that the type does not use
PreB-∀⇑ : ∀ {Δ′} {w : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ : Δ′ ⇒ˢ storeR w} {C}
  → PreB w Bs σ C → PreB w Bs σ (`∀ (⇑ᵗ C))
pre≡ (PreB-∀⇑ {w = w} {Bs} {σ} {C} pb) =
  cong `∀ (trans (substᵗ-shift (lookup Bs) C)
    (trans (cong ⇑ᵗ (pre≡ pb))
      (trans (sym (renameᵗ-shift (toRenameᵗ (ιʷ w)) (substᵗ σ C)))
        (cong (renameᵗ (extᵗ (toRenameᵗ (ιʷ w))))
          (sym (substᵗ-shift σ C))))))

-- typing does not read the tags
Typedᴿ-swap : ∀ (w : World) {tg T M} → Typedᴿ w T M
  → Typedᴿ (swapW w tg) T M
Typedᴿ-swap w (typedᴿ T₀ eq tM) = typedᴿ T₀ eq tM

-- w with the right name β only: the scopes and stores of `pairW w np`
midW : (w : World) → NewPair w → World
midW w np = mkWorld (ΔL w) (ΔRᴺ np)
  (λ X → renE id↪ᵗ (ρᴺ np) (tag w X)) (suc (storeR w)) (preᴺ np)
  (applyStore (bind (Ar np)) (ΣR w))

midW⊒ : ∀ (w : World) (np : NewPair w) → midW w np ⊒ w
midW⊒ w np =
  ext id↪ᵗ (ρᴺ np) wk↪ᵗ (coh-step (stepᴺ np)) (Step1-grows (stepᴺ np))
    (λ X → cong (λ Y → renE id↪ᵗ (ρᴺ np) (tag w Y))
      (toRename-id-eq X))
    StoreRename-wk-bind

------------------------------------------------------------------------
-- Case 7 into `∀⊑∀`
------------------------------------------------------------------------

module MainG {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} {D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★) (ih : CastCase c c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Anv : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
    (r₁ : pair Φt ⊢ B ⊑ D) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (rights δ) (σR h) C′)
    (preA : PreB w (rights δ) (σR h) (`∀ D))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) ((gen c′) C≢★)) Vr

  -- the source derivation, X left-only and the right's Y an orphan
  pg : gonly Φs ⊢ A ⊑ ⇑ᵗ C′
  pg = subst (λ A₀ → gonly Φs ⊢ A₀ ⊑ ⇑ᵗ C′) (renameᵗ-id A)
    (renᵖ toGonly p₁)

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤ n) (np : NewPair w′)
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr

    -- the hypothesis's clause: in w′ with β, at the new name α whose
    -- entry is the target's behind a tag at β
    w₁ = midW w′ np

    e₁ : w₁ ⊒ w
    e₁ = ⊒-trans (midW⊒ w′ np) e

    noH : NewOnly w₁
    noH = newOnly (Aᴺ np) (tagᴿ (sealᴿ (Dᴺ np) (βᴺ np) _) (βᴺ np))
      (⊢tagᴿ (⊢sealᴿ (Dᴺ-ok np)))

    tr = 𝒱→only d n Anv z p₁ w (proj₂ hyp) e₁ le noH

    t : Entry (suc (ΔL w′)) (ΔRᴺ np)
    t = proj₁ tr

    W₀ = pairW w′ np t
    h₂ = hypGen h′ np t

    δH : Interp (suc Δ) Δ′ (suc (ΔL w′)) (ΔRᴺ np)
    δH = extOnlyI (entryᴼ noH) ((srcI h ↑ᴵ e₁) ↑ᴼ noH)

    -- the two worlds' tags agree
    tagEq : ∀ X → tag (leftW w₁ t) X ≡ newTags w′ (ρᴺ np) t X
    tagEq zero = refl
    tagEq (suc X) =
      trans (renE-∘ wk↪ᵗ id↪ᵗ id↪ᵗ (ρᴺ np) (tag w′ X))
        (cong₂ (λ πL πR → renE πL πR (tag w′ X)) (∘↪-idʳ wk↪ᵗ)
          (∘↪-idˡ (ρᴺ np)))

    -- the hypothesis's interpretation is the source's, along `toGonly`
    RI : RenI (toGonly {Φ = Φs}) δH (srcI h₂)
    rr≡ RI Y = cong (λ Bs → lookup Bs Y) (trans (map-renameTy-id _)
      (sym (map-renameTy-∘ (ρᴺ np) (ρR e) (rights δ))))
    rleaf RI zero = refl
    rleaf RI (suc X) = cong (λ δ′ → leaf δ′ X)
      (trans (renI-∘ wk↪ᵗ (id↪ᵗ ∘↪ ρL e) id↪ᵗ (ρᴺ np ∘↪ ρR e) (srcI h))
        (trans (cong₂ (λ πL πR → renI πL πR (srcI h))
            (cong (wk↪ᵗ ∘↪_) (∘↪-idˡ (ρL e))) (∘↪-idˡ (ρᴺ np ∘↪ ρR e)))
          (sym (renI-∘ wk↪ᵗ (ρL e) (ρᴺ np) (ρR e) (srcI h)))))

    eqL : renameᵗᵐ (ρL e₁) Vl • ≡ Vl′ •
    eqL = cong (λ π → renameᵗᵐ π Vl •) (∘↪-idˡ (ρL e))

    eqR : renameᵗᵐ (ρS e₁) Vr ≡ ⇑ᵗᵐ Vr′
    eqR = sym (renameᵗᵐ-∘ wk↪ᵗ (ρS e) Vr)

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) (⇑ᵗ C′)) (⇑ᵗᵐ Vr′)
    typedH =
      subst (Typedᴿ W₀ (substᵗ (δr (srcI h₂)) (⇑ᵗ C′))) eqR
        (Typedᴿ-swap (leftW w₁ t)
          (Typedᴿ-≡ (sym (ren-ty (toGonly {Φ = Φs}) C′ RI))
            (Typedᴿ-only (CastHyp-↑ h e₁) noH t {B = C′}
              (Typedᴿ-≡ (ren-rights (ρR e₁) (rights δ) C′)
                (Typedᴿ-mono e₁ (proj₁ hyp))))))

    conv : ∀ {m} w″ (e″ : w″ ⊒ W₀) {V V′}
      → 𝒱 d m p₁ w″ (δH ↑ᴵ e″) V V′ → 𝒱 d m pg w″ (srcI h₂ ↑ᴵ e″) V V′
    conv w″ e″ a =
      𝒱-at d _ (renameᵗ-id A) refl (renᵖ toGonly p₁) pg w″
        (to (𝒱-ren d _ toGonly p₁ w″ (RenI-↑ RI e″)) a)

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s pg W₀ (srcI h₂) (Vl′ •) (⇑ᵗᵐ Vr′)
    clauseH {s} s≤ =
      ℰᵍ-≡ eqL eqR
        (ℰ-conv d s p₁ pg W₀ conv
          (ℰ-down d s≤ p₁ W₀
            (ℰ-swap d n′ p₁ (leftW w₁ t) tagEq
              (proj₂ tr))))

    preC₂ : PreB W₀ (rights (δTP h′ np t)) (extsᵗ (σR h′)) (⇑ᵗ C′)
    preC₂ = PreB-pair h′ np t (PreB-∀⇑ (PreB-↑ preC e))

    preA₂ : PreB W₀ (rights (δTP h′ np t)) (extsᵗ (σR h′)) D
    preA₂ = PreB-pair h′ np t (PreB-↑ preA e)

    K : ∀ {s} → s ≤ n′ → ∀ {w″} (e″ : w″ ⊒ W₀) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k pg w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) (⇑ᵗ C′)) Qr
      → ℰ d k r₁ w″ (δTP h′ np t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂)) ⟩)
    K s≤ {w″} e″ {k} k≤ {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
        (sym (castRen (ρS e″) (sR h₂) (eR h₂) c′ Qr))
        (ih d k pg r₁ w″ (CastHyp-↑ h₂ e″) (PreB-↑ preC₂ e″)
          (PreB-↑ preA₂ e″) ql qr (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δTP h′ np t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩)
          ((⇑ᵗᵐ Vr′) ⟨ ⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂) ⟩)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s pg r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δTP h′ np t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂))))
        (just (cast (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂))))
        typedH (clauseH s≤) (λ e″ k≤ → K s≤ e″ k≤)

    body : ℰ d n′ r₁ W₀ (δTP h′ np t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) ((gen c′) C≢★)) Vr′ •)
    body =
      ℰ-both d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (genStep c′ C≢★ Anv p₁ (sR h′) (eR h′) vr′)
        (λ s< → (core (<⇒≤ s<)))

    out : Σ[ t′ ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t′)
        (λ {m} le′ w″ e′ → 𝒱 d m r₁ w″
          (extPairI (entryᴺ np) (＇ βᴺ np) ((δ ↑ᴵ e) ↑ᴾ np)
            ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr •)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′)))
      (sym (cong _• (castRen (ρS e) (sR h) (eR h) ((gen c′) C≢★) Vr′)))
      body

  -- when the right's cast term is a value
  goal : Value Rr → ℰ d n (∀⊑∀ r₁) w δ Ll Rr
  goal vR =
    ℰ-value d n (∀⊑∀ r₁) w (vl 《 all 》) vR
      (from (pair⇔ d n r₁ w) (λ e le np → Clause.out e le np))
