module proof.LR.Case7Body where

-- File Charter:
--   * The cast lemma's rows with a left `∀ᶜ` whose bound variable is
--     left-only in the source and the target (`∀⊑` to `∀⊑`), against a
--     right cast whose cast term is a value: case 7 into `∀⊑` (`gen`),
--     and `CaseAll`'s rows against `∀ᶜ` and `↦` (notes/overview.md,
--     "Case 7: reading a clause in another world").
--   * `MainO`: at a clause of the target's left-only clause (a future
--     w′, a new left name α), the producer takes the source's clause at
--     the same new name and returns its tag (fix A+,
--     notes/step2-f2-options.md): the two clauses are read in the same
--     world `onlyW w′ no t`.  The left takes `β-∀•`,
--     `(V ⟨ ∀ᶜ c ⟩) • —→ (V •) ⟨ c ⟩`; the right does not move; the
--     source's clause runs both sides to values, and the induction
--     hypothesis relates the left's body cast against the whole right
--     cast.  Example: left `∀ᶜ (id X ↦ id ★)` from `∀X.X→★`, right
--     `id ★ ↦ id ★`, at `∀X.X→★ ⊑ ★→★` on both sides.
--   * `hypOnly`: the hypotheses under the binder, at `onlyW w′ no t`.
--     The bound variable is the new name, read by `ext-SubstEnv∼` as
--     `id α`: one `β-id` step, related at the same entry (`selfO-id`).
--     The old variables are the hypotheses' own, moved along
--     `onlyW⊒` (`VarI-ext`).
--   * The `∀⊑` clause and `𝒱` (`𝒱→only`), and the `∀⊑∀` clause and `𝒱`
--     (`pair→𝒱`, `𝒱→pair`).
--   * A right `gen` cast at a value, valid in the right store, is a
--     value (`genValue`): validity carries `GenSafe` at `ν`.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (⌈_⌉ˢ; SealEnv; keepˢ; renameᵐ⇝; _⊢♯_; ♯-ν)
open import CastTerms using (Term; Value; _⟨_⟩; _•; renameᵗᵐ; _《_》; all;
  νᵥ)
open import Reduction using (β-∀•)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-id-eq; toRename-wk-eq; renameᵗ-wk-eq)
open import proof.TermRename using (toRenameᵗ-∘′)
open import proof.LR.WorldProps using (⊒-trans; onlyW⊒; renameTy-id;
  renameEntry-∘)
open import proof.LR.InterpProps using (ℰᵍ-≡; _≈ᴵ_; δl≡; δr≡; leaf≡;
  ≈ᴵ-sym; ℰ-resp; Typedᴿ-≡)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ; ℰ-down;
  Typedᴿ-mono)
open import proof.LR.IdentityCast using (toℰ; fromℰ; ℰ-stepL≤; selfO-id)
open import proof.LR.ConvLemma using (PreB; preB; pre≡; PreB-↑)
open import proof.LR.CastSubst using (renAfter; Agree; aself; ato; afrom;
  acto; acfrom; agree-ren; agree-flip; ren-≅; irr; hrefl)
open import proof.LR.CastLemma using (okR; igR; rvN-only)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; σR; eL;
  eR; ls; starFree; starFreeR; var; varF; srcI; castˢ; EnvAt; envAt;
  evE; evC; keepE; keepC; sealE; atE; VarI-ext; CastHyp-↑; ren≡★; _⟪_⟫;
  only→𝒱; only≢★; agree-id)
open import proof.LR.CastCases2 using (castRen)

------------------------------------------------------------------------
-- The `∀` clauses and the value relation
------------------------------------------------------------------------

-- the `∀⊑` clause, at a right type that is not `★`
𝒱→only : ∀ d m {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (Anv : NonVar A)
    (z : zero ∈ᵗ A) (q : only Φ ⊢ A ⊑ B) → B ≢ ★ → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d m (∀⊑ Anv z q) w δ V V′ → allOnly d m q w δ V V′
𝒱→only d m {B = ★} Anv z q ne w a = ⊥-elim (ne refl)
𝒱→only ≺ m {B = ＇ Y} Anv z q ne w a = a
𝒱→only ≻ m {B = ＇ Y} Anv z q ne w a = a
𝒱→only ≺ m {B = ‵ ι} Anv z q ne w a = a
𝒱→only ≻ m {B = ‵ ι} Anv z q ne w a = a
𝒱→only ≺ m {B = B₁ ⇒ B₂} Anv z q ne w a = a
𝒱→only ≻ m {B = B₁ ⇒ B₂} Anv z q ne w a = a
𝒱→only ≺ m {B = `∀ B₁} Anv z q ne w a = a
𝒱→only ≻ m {B = `∀ B₁} Anv z q ne w a = a

-- the `∀⊑∀` clause
pair→𝒱 : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → allPair d n p w δ V V′ → 𝒱 d n (∀⊑∀ p) w δ V V′
pair→𝒱 ≺ n p w r = r
pair→𝒱 ≻ n p w r = r

𝒱→pair : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n (∀⊑∀ p) w δ V V′ → allPair d n p w δ V V′
𝒱→pair ≺ n p w r = r
𝒱→pair ≻ n p w r = r

------------------------------------------------------------------------
-- A right `gen` cast at a value
------------------------------------------------------------------------

genValue : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {C′ : Ty Δ′}
    {D : Ty (suc Δ′)} ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★) {Φs : Corr Δ Δ′}
    (Anv : NonVar A) (p₁ : only Φs ⊢ A ⊑ C′) {Θ} {νR νC : Env∼ Θ}
    {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ) (e : SealEnv νR νC) {Σ}
    {V : Term Θ}
  → Σ ⊢♯ ⌈ subst∼ s ((gen c′) C≢★) ⌉ˢ e → Value V
  → Value (castˢ e (subst∼ s ((gen c′) C≢★)) V)
genValue {C′ = C′} c′ C≢★ Anv p₁ {σ = σ} s e ok v
    with substᵗ σ C′ ≟Ty ★
genValue {C′ = C′} c′ C≢★ Anv p₁ {σ = σ} s e ok v | yes eq =
  ⊥-elim (only≢★ σ p₁ Anv C≢★ eq)
genValue {C′ = C′} c′ C≢★ Anv p₁ {σ = σ} s e (♯-ν gs ok) v | no ne =
  v 《 νᵥ ne gs 》

------------------------------------------------------------------------
-- Environments under a binder, read in a future
------------------------------------------------------------------------

-- an environment's extension has the environment's casts, shifted
agree-ext : ∀ {Δ Θ} {μ : Env∼ Δ} {νE : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ νE σ)
  → Agree suc (renAfter {ν′ = extᵐ νE} suc (λ Y → refl) s)
      (ext-SubstEnv∼ s)
aself (agree-ext s) X = hrefl
ato (agree-ext s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.to-★ s X) e e′)
afrom (agree-ext s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.from-★ s X) e e′)
acto (agree-ext s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-to-★ s X) e e′)
acfrom (agree-ext s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-from-★ s X) e e′)

-- an embedding of an extended context, after the weakening
wkAt : ∀ {Θ Θ′} (ρ : suc Θ ↪ᵗ Θ′) X
  → toRenameᵗ ρ (suc X) ≡ toRenameᵗ (ρ ∘↪ wk↪ᵗ) X
wkAt ρ X = trans (cong (toRenameᵗ ρ) (sym (toRename-wk-eq X)))
  (toRenameᵗ-∘′ ρ wk↪ᵗ X)

module _ {Θ Θ′} {νE νC : Env∼ Θ} {ρ : suc Θ ↪ᵗ Θ′} (π : Θ ↪ᵗ Θ′)
    (hπ : ∀ X → toRenameᵗ ρ (suc X) ≡ toRenameᵗ π X)
    (k : EnvAt ρ (extᵐ νE) (extᵐ νC)) where

  -- environments that keep the modes under a binder keep them at the
  -- old variables, along π
  extEnvAt : EnvAt π νE νC
  extEnvAt = envAt
    (λ X → trans (cong (evE k ‼_) (sym (hπ X))) (keepE k (suc X)))
    (λ X → trans (cong (evC k ‼_) (sym (hπ X))) (keepC k (suc X)))
    (sealE k)

  -- there the extension has the casts of the environment
  extAgree : ∀ {Δ} {μ : Env∼ Δ} {σ} (s : SubstEnv∼ μ νE σ)
    → Agree suc (atE extEnvAt s) (atE k (ext-SubstEnv∼ s))
  extAgree s = agree-ren {ν₂ = evE k} {evE k} suc (toRenameᵗ ρ)
    (toRenameᵗ π) (λ Y → refl) (keepE k) (keepE extEnvAt) refl hπ
    (agree-ext s)

------------------------------------------------------------------------
-- The hypotheses under a left-only binder
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (no : NewOnly w)
    (t : Tag (suc (ΔL w)) (ΔR w)) where

  private
    W₀ : World
    W₀ = onlyW w no t

    eO : W₀ ⊒ w
    eO = onlyW⊒ w no t

  -- the target's and the source's interpretations of the body
  δT δS : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δT = extOnlyI (＇ zero) (entryᴼ no) (δ ↑ᴼ no)
  δS = extOnlyI (＇ zero) (entryᴼ no) (srcI h ↑ᴼ no)

  -- the target, its left types as `ext-SubstEnv∼` reads them
  δB : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δB = interp (extsᵗ (δl δ)) (δr δT) (leaf δT)

  private
    wkL : ∀ X → extsᵗ (δl δ) X
      ≡ (＇ zero •ˢ (λ Y → renameᵗ (toRenameᵗ wk↪ᵗ) (δl δ Y))) X
    wkL zero = refl
    wkL (suc X) = sym (renameᵗ-wk-eq (δl δ X))

  δB≈ : δB ≈ᴵ δT
  δl≡ δB≈ = wkL
  δr≡ δB≈ Y = refl
  leaf≡ δB≈ X = refl

  -- the hypotheses under the binder, at `onlyW w no t`
  hypOnly : CastHyp (only Φs) (only Φt) d W₀ δB (extᵐ ν) ν′
  hypOnly = record
    { sL = ext-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; ls = leaf δS
    ; starFree = λ
        { zero ne eq → ne refl
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = starFreeR h
    ; okR = okR h
    ; igR = igR h
    ; rvN = rvN-only h
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ W₀)
        (kL : EnvAt (ρL e‴) (extᵐ (CastHyp.νL h)) (extᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (CastHyp.νR h) (CastHyp.νCR h)) where

      E : w‴ ⊒ w
      E = ⊒-trans e‴ eO

      hR : ∀ Y → toRenameᵗ (ρS e‴) (toRenameᵗ id↪ᵗ Y) ≡ toRenameᵗ (ρS E) Y
      hR = toRenameᵗ-∘′ (ρS e‴) id↪ᵗ

      kL₁ : EnvAt (ρL E) (CastHyp.νL h) (CastHyp.νCL h)
      kL₁ = extEnvAt (ρL E) (wkAt (ρL e‴)) kL

      kR₁ : EnvAt (ρS E) (CastHyp.νR h) (CastHyp.νCR h)
      kR₁ = envAt
        (λ Y → trans (cong (evE kR ‼_)
            (trans (sym (hR Y)) (cong (toRenameᵗ (ρS e‴)) (toRename-id-eq Y))))
          (keepE kR Y))
        (λ Y → trans (cong (evC kR ‼_)
            (trans (sym (hR Y)) (cong (toRenameᵗ (ρS e‴)) (toRename-id-eq Y))))
          (keepC kR Y))
        (sealE kR)

      aL : Agree suc (atE kL₁ (sL h)) (atE kL (ext-SubstEnv∼ (sL h)))
      aL = extAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)

      kid : ∀ Y → CastHyp.νR h ‼ toRenameᵗ id↪ᵗ Y ≡ CastHyp.νR h ‼ Y
      kid Y = cong (CastHyp.νR h ‼_) (toRename-id-eq Y)

      aR : Agree (λ Y → Y) (atE kR₁ (sR h)) (atE kR (sR h))
      aR = agree-ren {ν₂ = evE kR} {evE kR} (toRenameᵗ id↪ᵗ)
        (toRenameᵗ (ρS e‴)) (toRenameᵗ (ρS E)) kid (keepE kR) (keepE kR₁)
        refl hR (agree-id (sR h) kid)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
        ≡ leaf ((δB ⟪ leaf δS ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (ls h Z))

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δB ↑ᴵ e‴) (suc Z)
      lvt Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (leaf δ Z))

      var₂ = VarI-ext d w‴ lvs lvt aL aR (var h E kL₁ kR₁)
        (λ k → selfO-id d k only-here only-here w‴ refl)
        (λ k → λ { refl () }) (λ k → λ { refl () })

      varF₂ = VarI-ext d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)
        (λ k → selfO-id d k only-here only-here w‴ refl)
        (λ k → λ { refl () }) (λ k → λ { refl () })

  -- the source's interpretation of the hypotheses is the source's clause
  srcOnly≈ : δS ≈ᴵ srcI hypOnly
  δl≡ srcOnly≈ X = sym (wkL X)
  δr≡ srcOnly≈ Y = refl
  leaf≡ srcOnly≈ X = refl

  -- a right type's preimage, and a typed right term, at `onlyW w no t`
  PreB-only : ∀ {B} → PreB w (δr δ) (σR h) B → PreB W₀ (δr δB) (σR h) B
  pre≡ (PreB-only {B} pb) =
    trans (sym (renameᵗ-subst (toRenameᵗ id↪ᵗ) (δr δ) B))
      (trans (renameTy-id (substᵗ (δr δ) B)) (pre≡ pb))

  Typedᴿ-only : ∀ {B V} → Typedᴿ w (substᵗ (δr δ) B) V
    → Typedᴿ W₀ (substᵗ (δr δB) B) V
  Typedᴿ-only {B} (typedᴿ T₀ eq tV) =
    typedᴿ T₀
      (trans (sym (renameᵗ-subst (toRenameᵗ id↪ᵗ) (δr δ) B))
        (trans (renameTy-id (substᵗ (δr δ) B)) eq))
      tV

------------------------------------------------------------------------
-- The left `∀ᶜ` alone instantiates
------------------------------------------------------------------------

module MainO {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ T′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ T′)
    (C≢★ : C′ ≢ ★) (T≢★ : T′ ≢ ★)
    (ih : CastCase c c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Anv : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
    (Bnv : NonVar B) (zB : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ T′)
    (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) C′) (preA : PreB w (δr δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) c′) Vr

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (no : NewOnly w′)
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr

    -- the source's clause at the same new name
    tr = 𝒱→only d n Anv z p₁ C≢★ w (proj₂ hyp) e le no

    t : Tag (suc (ΔL w′)) (ΔR w′)
    t = proj₁ tr

    W₀ = onlyW w′ no t
    h₂ = hypOnly h′ no t

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-only h′ no t {B = C′}
      (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′)
        (Typedᴿ-mono e (proj₁ hyp)))

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) Vr′
    clauseH s≤ =
      ℰ-resp d _ p₁ W₀ (srcOnly≈ h′ no t)
        (ℰ-down d s≤ p₁ W₀ (toℰ d le p₁ W₀ (proj₂ tr)))

    K : ∀ {s} → s ≤ n′ → ∀ {w″} (e″ : w″ ⊒ W₀) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δB h′ no t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂)) ⟩)
    K s≤ {w″} e″ {k} k≤ {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
        (sym (castRen (ρS e″) (sR h₂) (eR h₂) c′ Qr))
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″)
          (PreB-↑ (PreB-only h′ no t (PreB-↑ preC e)) e″)
          (PreB-↑ (PreB-only h′ no t (PreB-↑ preA e)) e″) ql qr (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δB h′ no t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩)
          (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δB h′ no t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂))))
        (just (cast (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂))))
        typedH (clauseH s≤) (λ e″ k≤ → K s≤ e″ k≤)

    body : ℰ d n′ r₁ W₀ (δT h′ no t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (λ s≤ → ℰ-resp d _ r₁ W₀ (δB≈ h′ no t) (core s≤))

    out : Σ[ t′ ∈ Tag (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (onlyW w′ no t′)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
          (extOnlyI (＇ zero) (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′)))
      (sym (castRen (ρS e) (sR h) (eR h) c′ Vr′))
      (fromℰ d le r₁ W₀ body)

  -- when the right's cast term is a value
  goal : Value Rr → ℰ d n (∀⊑ Bnv zB r₁) w δ Ll Rr
  goal vR =
    ℰ-value d n (∀⊑ Bnv zB r₁) w (vl 《 all 》) vR
      (only→𝒱 d n Bnv zB r₁ T≢★ w (λ e le no → Clause.out e le no))
