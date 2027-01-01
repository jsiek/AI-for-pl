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
--     world `leftW w′ t`.  The left takes `β-∀•`,
--     `(V ⟨ ∀ᶜ c ⟩) • —→ (V •) ⟨ c ⟩`; the right does not move; the
--     source's clause runs both sides to values, and the induction
--     hypothesis relates the left's body cast against the whole right
--     cast.  Example: left `∀ᶜ (id X ↦ id ★)` from `∀X.X→★`, right
--     `id ★ ↦ id ★`, at `∀X.X→★ ⊑ ★→★` on both sides.
--   * `hypOnly`: the hypotheses under the binder, at `leftW w′ t`.
--     The bound variable is the new name, read by `ext-SubstEnv∼` as
--     `id α`: one `β-id` step, related at the same entry (`selfO-id`).
--     The old variables are the hypotheses' own, moved along
--     `leftW⊒` (`VarI-ext`).
--   * A right `gen` cast at a value, valid in the right store, is a
--     value (`genValue`): validity carries `GenSafe` at `ν`.

open import Data.Fin using (suc; zero)
open import Data.Maybe using (just)
open import Data.Nat using (_≤_; suc; zero; ℕ)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
  sym; trans)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (keepˢ; renameᵐ⇝; ⌈_⌉ˢ; SealEnv; _⊢♯_; ♯-ν)
open import CastTerms using (Term; Value; _•; _⟨_⟩; _《_》; all; renameᵗᵐ; νᵥ)
open import Reduction using (β-∀•)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-id-eq; toRename-wk-eq)
open import proof.TermRename using (toRenameᵗ-∘′)
open import Data.Empty using (⊥-elim)
open import proof.LR.Precision
open import proof.LR.CastLemma using (EnvAt; atE; castˢ; envAt; evC; evE;
  keepC; keepE; ren≡★; sealE; 𝒱→only; CastCase; CastHyp; CastHyp-↑; VarI-ext;
  _⟪_⟫; agree-id; eL; eR; es; igR; okR; only→𝒱; rvN-only; sL; sR; srcI;
  starFree; starFreeR; var; varF; σL; σR; only≢★)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.StoreSteps using (renameTy-id)
open import proof.LR.InterpProps using (Typedᴿ-≡; ℰᵍ-≡)
open import proof.LR.Expression using (Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-down; ℰ-value)
open import proof.LR.IdentityCast using (selfO-id; ℰ-stepL≤)
open import proof.LR.ConvLemma using (PreB; PreB-↑; pre≡)
open import proof.LR.CastSubst using (Agree; agree-flip; agree-ren; renAfter;
  aself; ato; afrom; acto; acfrom; ren-≅; irr; hrefl)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.RuntimeImprecision
open import proof.LR.World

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
    (t : Entry (suc (ΔL w)) (ΔR w)) where

  private
    W₀ : World
    W₀ = leftW w t

    eO : W₀ ⊒ w
    eO = leftW⊒ w t

  -- the target's and the source's interpretations of the body
  δT δS : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δT = extOnlyI (entryᴼ no) (δ ↑ᴼ no)
  δS = extOnlyI (entryᴼ no) (srcI h ↑ᴼ no)

  -- the hypotheses under the binder, at `leftW w t`
  hypOnly : CastHyp (only Φs) (only Φt) d W₀ δT (extᵐ ν) ν′
  hypOnly = record
    { σL = extsᵗ (σL h)
    ; sL = ext-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; es = entries δS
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
        ≡ leaf ((δT ⟪ entries δS ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (srcI h) Z

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δT ↑ᴵ e‴) (suc Z)
      lvt Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ δ Z

      var₂ = VarI-ext d w‴ lvs lvt aL aR (var h E kL₁ kR₁)
        (λ k → selfO-id d k only-here only-here w‴ refl)
        (λ k → λ { refl () }) (λ k → λ { refl () })

      varF₂ = VarI-ext d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)
        (λ k → selfO-id d k only-here only-here w‴ refl)
        (λ k → λ { refl () }) (λ k → λ { refl () })

  -- a right type's preimage, and a typed right term, at `leftW w t`
  PreB-only : ∀ {B} → PreB w (rights δ) (σR h) B → PreB W₀ (rights δT) (σR h) B
  pre≡ (PreB-only {B} pb) =
    trans (sym (ren-rights id↪ᵗ (rights δ) B))
      (trans (renameTy-id (substᵗ (δr δ) B)) (pre≡ pb))

  Typedᴿ-only : ∀ {B V} → Typedᴿ w (substᵗ (δr δ) B) V
    → Typedᴿ W₀ (substᵗ (δr δT) B) V
  Typedᴿ-only {B} (typedᴿ T₀ eq tV) =
    typedᴿ T₀
      (trans (sym (ren-rights id↪ᵗ (rights δ) B))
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
    (preC : PreB w (rights δ) (σR h) C′) (preA : PreB w (rights δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) c′) Vr

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤ n) (no : NewOnly w′)
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr

    -- the source's clause at the same new name
    tr = 𝒱→only d n Anv z p₁ w (proj₂ hyp) e le no

    t : Entry (suc (ΔL w′)) (ΔR w′)
    t = proj₁ tr

    W₀ = leftW w′ t
    h₂ = hypOnly h′ no t

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-only h′ no t {B = C′}
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) C′)
        (Typedᴿ-mono e (proj₁ hyp)))

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) Vr′
    clauseH s≤ =
      (ℰ-down d s≤ p₁ W₀ (proj₂ tr))

    K : ∀ {s} → s ≤ n′ → ∀ {w″} (e″ : w″ ⊒ W₀) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δT h′ no t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂)) ⟩)
    K s≤ {w″} e″ {k} k≤ {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
        (sym (castRen (ρS e″) (sR h₂) (eR h₂) c′ Qr))
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″)
          (PreB-↑ (PreB-only h′ no t (PreB-↑ preC e)) e″)
          (PreB-↑ (PreB-only h′ no t (PreB-↑ preA e)) e″) ql qr (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δT h′ no t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩)
          (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δT h′ no t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂))))
        (just (cast (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂))))
        typedH (clauseH s≤) (λ e″ k≤ → K s≤ e″ k≤)

    body : ℰ d n′ r₁ W₀ (δT h′ no t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (λ s≤ → (core s≤))

    out : Σ[ t′ ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t′)
        (λ {m} le′ w″ e′ → 𝒱 d m r₁ w″
          (extOnlyI (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′)))
      (sym (castRen (ρS e) (sR h) (eR h) c′ Vr′))
      body

  -- when the right's cast term is a value
  goal : Value Rr → ℰ d n (∀⊑ Bnv zB r₁) w δ Ll Rr
  goal vR =
    ℰ-value d n (∀⊑ Bnv zB r₁) w (vl 《 all 》) vR
      (only→𝒱 d n Bnv zB r₁ T≢★ w (λ e le no → Clause.out e le no))
