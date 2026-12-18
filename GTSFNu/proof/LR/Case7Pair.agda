module proof.LR.Case7Pair where

-- File Charter:
--   * The hypotheses of the cast lemma under a binder paired on both
--     sides, at `pairW w np t` (notes/step2-design.md, "The relation's
--     `∀` clauses"): the bound variables are the new names α and β,
--     read by `ext-SubstEnv∼` as `id α` and `id β`, one `β-id` step
--     each, related at the same entry (`selfP-id`, `selfPL-id`).  The
--     old variables are the hypotheses' own, moved along `pairW⊒`
--     (`VarI-extP`, the paired twin of `CastLemma.VarI-ext`).
--   * The right body's preimage (`PreB-pair`) and the right side's
--     `V •` typed (`typed•`) at `pairW w np t`.
--   * `MainP`: a left `∀ᶜ` against a right `∀ᶜ`, `∀⊑∀` to `∀⊑∀`.  At a
--     clause of the target's pair clause the producer takes the
--     source's clause at the same new names and returns its tag (fix
--     A+); both sides take `β-∀•`, and the induction hypothesis relates
--     the bodies.  Example: both casts `∀ᶜ (id X ↦ id X)` at
--     `∀X.X→X ⊑ ∀X.X→X`: at new names α, β the bodies are
--     `id α ↦ id α` against `id β ↦ id β`.

open import Data.Fin using (zero; suc)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _≤′_)
open import Data.Nat.Properties using (<⇒≤)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import Types
open import Consistency
open import Coercion using (⌈_⌉ˢ; SealEnv; keepˢ; renameᵐ⇝)
open import CastTerms using (Term; Value; _⟨_⟩; _•; renameᵗᵐ; _《_》; all;
  ⊢•)
open import Reduction using (β-∀•)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-wk-eq; renameᵗ-wk-eq)
open import proof.LR.WorldProps using (⊒-trans; pairW⊒; renameEntry-∘)
open import proof.LR.InterpProps using (ℰᵍ-≡; _≈ᴵ_; δl≡; δr≡; leaf≡;
  ℰ-resp; Typedᴿ-≡; entry-≡)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ; ℰ-down;
  Typedᴿ-mono)
open import proof.LR.IdentityCast using (toℰ; fromℰ; selfP-id;
  selfPL-id)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.ConvLemma using (PreB; preB; pre≡; PreB-↑; ∀-inj;
  pre-typed)
open import proof.LR.CastSubst using (Agree; aself; agree-flip; ≅-sym)
open import proof.LR.CastSubst using (ig-ext)
open import proof.LR.CastLemma using (okR; igR; sealok-bind; rvN-pair)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; σR; eL;
  eR; ls; starFree; starFreeR; var; varF; srcI; castˢ; EnvAt; atE; VarI;
  CastRel; CastRel-map; ★⊑★-at; toW; fromW; toW-≅; fromW-≅; ≅ᶜ-⟨⟩ˢ;
  CastHyp-↑; ren≡★; _⟪_⟫)
open import proof.LR.CastCases2 using (castRen; ℰ-both)
open import proof.LR.Case7Body using (wkAt; extEnvAt; extAgree; 𝒱→pair;
  pair→𝒱)

------------------------------------------------------------------------
-- VarI under one more paired variable on both sides
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂}
    {sR₂ : SubstEnv∼ (extᵐ ν′) νR₂ σR₂}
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

  VarI-extP : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt}))
         w δ₂s δ₂t (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
         (castˢ eR₂ (SubstEnv∼.self sR₂ zero)))
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt}))
         w δ₂s δ₂t (castˢ eL₂ (SubstEnv∼.self sL₂ zero)) (λ V → V))
    → VarI (pair Φs) (pair Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extP v nP nPL) ↔-here ↔-here k = nP k
  VarI.selfP (VarI-extP v nP nPL) (↔-pair {X = Z} {Y = Y′} x) (↔-pair x′)
      k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (selfR Y′)
      (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extP v nP nPL) ↔-here ↔-here k = nPL k
  VarI.selfPL (VarI-extP v nP nPL) (↔-pair {X = Z} x) (↔-pair x′) k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (λ V → refl)
      (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extP v nP nPL) (only-pair {X = Z} o) (only-pair o′) k =
    CastRel-map d k w (vO o) (uO o′) (selfL Z) (λ V → refl)
      (VarI.selfO v o o′ k)
  VarI.toP (VarI-extP v nP nPL) ↔-here refl () eq′ t′ k
  VarI.toP (VarI-extP v nP nPL) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (vP x) (λ w′ e a → ★⊑★-at d _ w′ a)
      (toL Z eq t) (toR Y′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extP v nP nPL) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (vO o) (λ w′ e a → ★⊑★-at d _ w′ a)
      (toL Z eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extP v nP nPL) ↔-here refl () eq′ t′ k
  VarI.fromP (VarI-extP v nP nPL) (↔-pair {X = Z} {Y = Y′} x) eq t eq′
      t′ k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x)
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extP v nP nPL) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o)
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extP v nP nPL) ↔-here () eq′ t′ k
  VarI.genTo (VarI-extP v nP nPL) (↔-pair {X = Z} {Y = Y′} x)
      (only-pair o) eq′ t′ k =
    CastRel-map d k w (vP x) (uO o) (selfL Z) (toR Y′ eq′ t′)
      (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extP v nP nPL) (only-pair {X = Z} o)
      (↔-pair {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO o) (uP x) (selfL Z) (fromR Y′ eq′ t′)
      (VarI.genFrom v o x eq′ t′ k)

------------------------------------------------------------------------
-- The hypotheses under a paired binder
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (np : NewPair w)
    (t : Tag (suc (ΔL w)) (ΔRᴺ np)) where

  private
    W₀ : World
    W₀ = pairW w np t

    eP : W₀ ⊒ w
    eP = pairW⊒ w np t

  -- the target's and the source's interpretations of the bodies
  δTP δSP : Interp (suc Δ) (suc Δ′) (suc (ΔL w)) (ΔRᴺ np)
  δTP = extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) (δ ↑ᴾ np)
  δSP = extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) (srcI h ↑ᴾ np)

  -- the target, its left types as `ext-SubstEnv∼` reads them
  δBP : Interp (suc Δ) (suc Δ′) (suc (ΔL w)) (ΔRᴺ np)
  δBP = interp (extsᵗ (δl δ)) (δr δTP) (leaf δTP)

  private
    wkL : ∀ X → extsᵗ (δl δ) X
      ≡ (＇ zero •ˢ (λ Y → renameᵗ (toRenameᵗ wk↪ᵗ) (δl δ Y))) X
    wkL zero = refl
    wkL (suc X) = sym (renameᵗ-wk-eq (δl δ X))

  δBP≈ : δBP ≈ᴵ δTP
  δl≡ δBP≈ = wkL
  δr≡ δBP≈ Y = refl
  leaf≡ δBP≈ X = refl

  srcPair≈ : δSP ≈ᴵ δBP ⟪ leaf δSP ⟫
  δl≡ srcPair≈ X = sym (wkL X)
  δr≡ srcPair≈ Y = refl
  leaf≡ srcPair≈ X = refl

  hypPair : CastHyp (pair Φs) (pair Φt) d W₀ δBP (extᵐ ν) (extᵐ ν′)
  hypPair = record
    { sL = ext-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = extsᵗ (σR h)
    ; sR = ext-SubstEnv∼ (sR h)
    ; eR = keepˢ (eR h)
    ; ls = leaf δSP
    ; starFree = λ
        { zero ne eq → ne refl
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = λ
        { zero ne eq → ne refl
        ; (suc Y) ne eq → starFreeR h Y ne (ren≡★ suc eq) }
    ; okR = sealok-bind (okR h)
    ; igR = ig-ext (igR h)
    ; rvN = λ { (inj₁ (rv-pair y)) → rvN-pair h np t X∼X (inj₁ y)
              ; (inj₂ (rv-pair y)) → rvN-pair h np t X∼X (inj₂ y) }
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ W₀)
        (kL : EnvAt (ρL e‴) (extᵐ (CastHyp.νL h)) (extᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (extᵐ (CastHyp.νR h)) (extᵐ (CastHyp.νCR h)))
      where

      E : w‴ ⊒ w
      E = ⊒-trans e‴ eP

      kL₁ = extEnvAt (ρL E) (wkAt (ρL e‴)) kL
      kR₁ = extEnvAt (ρS E) (wkAt (ρS e‴)) kR
      aL = extAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)
      aR = extAgree (ρS E) (wkAt (ρS e‴)) kR (sR h)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
        ≡ leaf ((δBP ⟪ leaf δSP ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) (ls h Z))

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δBP ↑ᴵ e‴) (suc Z)
      lvt Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) (leaf δ Z))

      var₂ = VarI-extP d w‴ lvs lvt aL aR (var h E kL₁ kR₁)
        (λ k → selfP-id d k ↔-here ↔-here w‴ refl)
        (λ k → selfPL-id d k ↔-here ↔-here w‴ refl)

      varF₂ = VarI-extP d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)
        (λ k → selfP-id d k ↔-here ↔-here w‴ refl)
        (λ k → selfPL-id d k ↔-here ↔-here w‴ refl)

  -- the preimage of a `∀` body's right type, at the new right name
  PreB-pair : ∀ {B} → PreB w (δr δ) (σR h) (`∀ B)
    → PreB W₀ (δr δBP) (extsᵗ (σR h)) B
  pre≡ (PreB-pair {B} pb) =
    trans (substᵗ-cong B eπ)
      (trans (sym (renameᵗ-subst π (extsᵗ (δr δ)) B))
        (trans (cong (renameᵗ π) (∀-inj (pre≡ pb)))
          (trans (renameᵗ-comp (extᵗ (toRenameᵗ (ιʷ w))) π
                   (substᵗ (extsᵗ (σR h)) B))
            (renameᵗ-cong (substᵗ (extsᵗ (σR h)) B) eι))))
    where
    π : suc (ΔR w) ⇒ʳ ΔRᴺ np
    π zero = βᴺ np
    π (suc Y) = toRenameᵗ (ρᴺ np) Y

    eπ : ∀ Y → δr δBP Y ≡ renameᵗ π (extsᵗ (δr δ) Y)
    eπ zero = refl
    eπ (suc Y) = sym (renameᵗ-comp suc π (δr δ Y))

    eι : ∀ Y → π (extᵗ (toRenameᵗ (ιʷ w)) Y) ≡ toRenameᵗ (ιʷ W₀) Y
    eι zero = refl
    eι (suc Y) = trans (coh eP Y)
      (cong (toRenameᵗ (ιʷ W₀)) (toRename-wk-eq Y))

  -- the right's `V •` is typed at the body's preimage
  typed• : ∀ {B} {V : Term (storeR w)} → PreB w (δr δ) (σR h) (`∀ B)
    → Value V → Typedᴿ w (substᵗ (δr δ) (`∀ B)) V
    → Typedᴿ W₀ (substᵗ (δr δBP) B) (V •)
  typed• {B} pb v tV =
    typedᴿ (substᵗ (extsᵗ (σR h)) B) (pre≡ (PreB-pair pb))
      (⊢• (pre-typed pb tV) v)

------------------------------------------------------------------------
-- A left `∀ᶜ` against a right `∀ᶜ`, both binders paired
------------------------------------------------------------------------

module MainP {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    {A B : Ty (suc Δ)} {C D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    (c′ : extᵐ ν′ ⊢ C ∼ D) (ih : CastCase c c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : pair Φs ⊢ A ⊑ C) (r₁ : pair Φt ⊢ B ⊑ D) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C))
    (preA : PreB w (δr δ) (σR h) (`∀ D))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) (∀ᶜ c′)) Vr

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (np : NewPair w′)
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr

    -- the source's clause at the same new names
    tr = 𝒱→pair d n p₁ w (proj₂ hyp) e le np

    t : Tag (suc (ΔL w′)) (ΔRᴺ np)
    t = proj₁ tr

    W₀ = pairW w′ np t
    h₂ = hypPair h′ np t

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C) (Vr′ •)
    typedH = typed• h′ np t (PreB-↑ preC e) vr′
      (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) (`∀ C))
        (Typedᴿ-mono e (proj₁ hyp)))

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) (Vr′ •)
    clauseH s≤ =
      ℰ-resp d _ p₁ W₀ (srcPair≈ h′ np t)
        (ℰ-down d s≤ p₁ W₀ (toℰ d le p₁ W₀ (proj₂ tr)))

    K : ∀ {s} → s ≤ n′ → ∀ {w″} (e″ : w″ ⊒ W₀) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C) Qr
      → ℰ d k r₁ w″ (δBP h′ np t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂)) ⟩)
    K s≤ {w″} e″ {k} k≤ {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
        (sym (castRen (ρS e″) (sR h₂) (eR h₂) c′ Qr))
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″)
          (PreB-↑ (PreB-pair h′ np t (PreB-↑ preC e)) e″)
          (PreB-↑ (PreB-pair h′ np t (PreB-↑ preA e)) e″) ql qr (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δBP h′ np t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩)
          ((Vr′ •) ⟨ ⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂) ⟩)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δBP h′ np t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂))))
        (just (cast (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂))))
        typedH (clauseH s≤) (λ e″ k≤ → K s≤ e″ k≤)

    body : ℰ d n′ r₁ W₀ (δTP h′ np t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) (∀ᶜ c′)) Vr′ •)
    body =
      ℰ-both d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (β-∀• vr′)
        (λ s< → ℰ-resp d _ r₁ W₀ (δBP≈ h′ np t) (core (<⇒≤ s<)))

    out : Σ[ t′ ∈ Tag (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t′)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
          (extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np)
            ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr •)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′)))
      (sym (cong _• (castRen (ρS e) (sR h) (eR h) (∀ᶜ c′) Vr′)))
      (fromℰ d le r₁ W₀ body)

  goal : ℰ d n (∀⊑∀ r₁) w δ Ll Rr
  goal =
    ℰ-value d n (∀⊑∀ r₁) w (vl 《 all 》) (vr 《 all 》)
      (pair→𝒱 d n r₁ w (λ e le np → Clause.out e le np))
