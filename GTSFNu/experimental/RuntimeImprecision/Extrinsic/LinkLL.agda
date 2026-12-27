module experimental.RuntimeImprecision.Extrinsic.LinkLL where

-- File Charter:
--   * `proof.LR.LinkLL` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Fin using (suc; zero)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; _≤′_; suc; zero; ℕ)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
  sym; trans)
open import Types
open import Consistency
import Coercion as C
open import Coercion using (flipˢ; keepˢ; renameᵐ⇝; ⌈_⌉ˢ)
open import CastTerms using (Term; Value; _•; _⟨_⟩; _《_》; all; renameᵗᵐ)
open import Reduction using (β-∀•)
open import proof.LR.Precision
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-id-eq)
open import proof.TermRename using (toRenameᵗ-∘′)
open import proof.LR.CastLemma using (EnvAt; atE; castˢ; envAt; evC; evE;
  keepC; keepE; ren≡★; sealE)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCase; CastCaseL; CastHyp; CastHyp-↑; CastRel; CastRel-map; RvAt; _⟪_⟫;
  agree-id; eL; eR; es; igR; okR; rvN; rvN-id; sL; sR; srcI; starFree;
  starFreeR; var; varF; σL; σR)
open import proof.LR.Relation using (Dir; ≤′-trans; ≺; ≻)
open import proof.LR.Frame using (cast)
open import proof.LR.WorldProps using (renameTy-id)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  Typedᴿ-≡; ℰᵍ-≡)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-down; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.IdentityCast using (
  fromℰ; selfP-id; selfPL-id; toℰ; ℰ-stepL≤)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  PreB-↑; pre≡)
open import proof.LR.CastSubst using (Agree; agree-flip; agree-ren)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case7Body using (extAgree; extEnvAt; wkAt)
open import experimental.RuntimeImprecision.Extrinsic.VarILink using (
  VarI-extLL)
open import proof.LR.LinkToOnly using (ValueCast)
open import experimental.RuntimeImprecision.Extrinsic.LinkToOnly using (
  link-of)
open import proof.LR.LinkPos using (linkSame; linkSameR)
open import experimental.RuntimeImprecision.Extrinsic.CastInductionL using (
  LinkLL)
open import experimental.RuntimeImprecision.Extrinsic.CastRows using (CaseAt)
open import proof.LR.LinkLL using (selfAt)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

------------------------------------------------------------------------
-- The link clause, and a cast from a variable to itself
------------------------------------------------------------------------

to-link : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B Y} (y : Φ ∋ Y rv)
    (Anv : NonVar A) (z : zero ∈ᵗ A) (p : link Y Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → allLink d n Y p w δ V V′ → 𝒱 d n (∀⊑ᴸ y Anv z p) w δ V V′
to-link ≺ n y Anv z p w a = a
to-link ≻ n y Anv z p w a = a

------------------------------------------------------------------------
-- The hypotheses under a binder linked on both sides
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) {Y} (ys : Φs ∋ Y rv)
    (E : Entry (suc (ΔL w)) (ΔR w)) (t : Entry (suc (ΔL w)) (ΔR w)) where

  private
    W₀ : World
    W₀ = leftW w t

    eO : W₀ ⊒ w
    eO = leftW⊒ w t

    rv = rvN h (inj₁ ys)

    β₀ : TyVar (storeR w)
    β₀ = proj₁ rv

  -- the target's and the source's interpretations of the body
  δTL δSL : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δTL = extOnlyI E (renI wk↪ᵗ id↪ᵗ δ)
  δSL = extOnlyI E (renI wk↪ᵗ id↪ᵗ (srcI h))

  private
    -- the `rvar`s under the binder
    rvL : ∀ {Y′} → link Y Φs ∋ Y′ rv ⊎ link Y Φt ∋ Y′ rv
      → RvAt W₀ (σR h Y′) (δr δTL Y′) (CastHyp.νCR h)
    rvL (inj₁ (rv-link y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₁ y′))
    rvL (inj₂ (rv-link y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₂ y′))

  -- the hypotheses under the binder, at `leftW w t`
  hypLL : CastHyp (link Y Φs) (link Y Φt) d W₀ δTL (extᵐ ν) ν′
  hypLL = record
    { σL = extsᵗ (σL h)
    ; sL = ext-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; es = entries δSL
    ; starFree = λ
        { zero ne eq → ne refl
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = starFreeR h
    ; okR = okR h
    ; igR = igR h
    ; rvN = rvL
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ W₀)
        (kL : EnvAt (ρL e‴) (extᵐ (CastHyp.νL h)) (extᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (CastHyp.νR h) (CastHyp.νCR h)) where

      E′ : w‴ ⊒ w
      E′ = ⊒-trans e‴ eO

      hR : ∀ Y′ → toRenameᵗ (ρS e‴) (toRenameᵗ id↪ᵗ Y′)
        ≡ toRenameᵗ (ρS E′) Y′
      hR = toRenameᵗ-∘′ (ρS e‴) id↪ᵗ

      kL₁ : EnvAt (ρL E′) (CastHyp.νL h) (CastHyp.νCL h)
      kL₁ = extEnvAt (ρL E′) (wkAt (ρL e‴)) kL

      kR₁ : EnvAt (ρS E′) (CastHyp.νR h) (CastHyp.νCR h)
      kR₁ = envAt
        (λ Y′ → trans (cong (evE kR ‼_)
            (trans (sym (hR Y′))
              (cong (toRenameᵗ (ρS e‴)) (toRename-id-eq Y′))))
          (keepE kR Y′))
        (λ Y′ → trans (cong (evC kR ‼_)
            (trans (sym (hR Y′))
              (cong (toRenameᵗ (ρS e‴)) (toRename-id-eq Y′))))
          (keepC kR Y′))
        (sealE kR)

      aL : Agree suc (atE kL₁ (sL h)) (atE kL (ext-SubstEnv∼ (sL h)))
      aL = extAgree (ρL E′) (wkAt (ρL e‴)) kL (sL h)

      kid : ∀ Y′ → CastHyp.νR h ‼ toRenameᵗ id↪ᵗ Y′ ≡ CastHyp.νR h ‼ Y′
      kid Y′ = cong (CastHyp.νR h ‼_) (toRename-id-eq Y′)

      aR : Agree (λ Y′ → Y′) (atE kR₁ (sR h)) (atE kR (sR h))
      aR = agree-ren {ν₂ = evE kR} {evE kR} (toRenameᵗ id↪ᵗ)
        (toRenameᵗ (ρS e‴)) (toRenameᵗ (ρS E′)) kid (keepE kR) (keepE kR₁)
        refl hR (agree-id (sR h) kid)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E′) Z
        ≡ leaf ((δTL ⟪ entries δSL ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (srcI h) Z

      lvt : ∀ Z → leaf (δ ↑ᴵ E′) Z ≡ leaf (δTL ↑ᴵ e‴) (suc Z)
      lvt Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ δ Z

      -- Y reads as the store name β′ on the right
      β′ : TyVar (storeR w‴)
      β′ = toRenameᵗ (ρS e‴) β₀

      Tσ : renameᵗ (toRenameᵗ (ρS e‴)) (σR h Y) ≡ ＇ β′
      Tσ = cong (renameᵗ (toRenameᵗ (ρS e‴))) (proj₁ (proj₂ rv))

      -- the new variable: `id α` against `id β′`, and alone
      nP : ∀ k → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
          (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w‴
          ((δTL ⟪ entries δSL ⟫) ↑ᴵ e‴) (δTL ↑ᴵ e‴)
          (castˢ (sealE kL)
            (SubstEnv∼.self (atE kL (ext-SubstEnv∼ (sL h))) zero))
          (castˢ (sealE kR) (SubstEnv∼.self (atE kR (sR h)) Y))
      nP k =
        CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (selfAt (sealE kR)
            (SubstEnv∼.self (atE kR (sR h)) Y) Tσ V))
          (selfP-id d k ↔-link-here ↔-link-here w‴ refl)

      nPL : ∀ k → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
          (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w‴
          ((δTL ⟪ entries δSL ⟫) ↑ᴵ e‴) (δTL ↑ᴵ e‴)
          (castˢ (sealE kL)
            (SubstEnv∼.self (atE kL (ext-SubstEnv∼ (sL h))) zero))
          (λ V → V)
      nPL k = selfPL-id d k ↔-link-here ↔-link-here w‴ refl

      -- the flips
      nPF : ∀ k → CastRel d k (X⊑Y (↔-link-here {Φ = Φt} {Y = Y}))
          (X⊑Y (↔-link-here {Φ = Φs} {Y = Y})) w‴
          (δTL ↑ᴵ e‴) ((δTL ⟪ entries δSL ⟫) ↑ᴵ e‴)
          (castˢ (flipˢ (sealE kL))
            (SubstEnv∼.self
              (flip-SubstEnv∼ (atE kL (ext-SubstEnv∼ (sL h)))) zero))
          (castˢ (flipˢ (sealE kR))
            (SubstEnv∼.self (flip-SubstEnv∼ (atE kR (sR h))) Y))
      nPF k =
        CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (selfAt (flipˢ (sealE kR))
            (SubstEnv∼.self (flip-SubstEnv∼ (atE kR (sR h))) Y) Tσ V))
          (selfP-id d k ↔-link-here ↔-link-here w‴ refl)

      nPLF : ∀ k → CastRel d k (X⊑Y (↔-link-here {Φ = Φt} {Y = Y}))
          (X⊑Y (↔-link-here {Φ = Φs} {Y = Y})) w‴
          (δTL ↑ᴵ e‴) ((δTL ⟪ entries δSL ⟫) ↑ᴵ e‴)
          (castˢ (flipˢ (sealE kL))
            (SubstEnv∼.self
              (flip-SubstEnv∼ (atE kL (ext-SubstEnv∼ (sL h)))) zero))
          (λ V → V)
      nPLF k = selfPL-id d k ↔-link-here ↔-link-here w‴ refl

      var₂ = VarI-extLL Y d w‴ lvs lvt aL aR (var h E′ kL₁ kR₁) nP nPL

      varF₂ = VarI-extLL Y d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E′ kL₁ kR₁) nPF nPLF

  -- a right type's preimage, and a typed right term, at `leftW w t`
  PreB-L : ∀ {B} → PreB w (rights δ) (σR h) B → PreB W₀ (rights δTL) (σR h) B
  pre≡ (PreB-L {B} pb) =
    trans (sym (ren-rights id↪ᵗ (rights δ) B))
      (trans (renameTy-id (substᵗ (δr δ) B)) (pre≡ pb))

  Typedᴿ-L : ∀ {B V} → Typedᴿ w (substᵗ (δr δ) B) V
    → Typedᴿ W₀ (substᵗ (δr δTL) B) V
  Typedᴿ-L {B} (typedᴿ T₀ eq tV) =
    typedᴿ T₀
      (trans (sym (ren-rights id↪ᵗ (rights δ) B))
        (trans (renameTy-id (substᵗ (δr δ) B)) eq))
      tV

------------------------------------------------------------------------
-- The left `∀ᶜ` alone
------------------------------------------------------------------------

module MainLL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (ih : CastCaseL c) (d : Dir)
    {Φs Φt : Corr Δ Δ′} {Y} (ys : Φs ∋ Y rv)
    (p₁ : link Y Φs ⊢ A ⊑ C′) (r₁ : link Y Φt ⊢ B ⊑ C′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (rights δ) (σR h) C′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (tR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  module Clause {w′} (e : w′ ⊒ w) {n n′} (le : n′ ≤′ n)
      (nl : NewLink w′ (δr (δ ↑ᴵ e) Y))
      (t : Entry (suc (ΔL w′)) (ΔR w′))
      (src : ℰᵍ d n′ (leftW w′ t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p₁ w″
          (extOnlyI (entryᴸ nl)
            (renI wk↪ᵗ id↪ᵗ (srcI h ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr))
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    W₀ = leftW w′ t
    h₂ = hypLL h′ ys (entryᴸ nl) t

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-L h′ ys (entryᴸ nl) t {B = C′}
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) C′)
        (Typedᴿ-mono e tR))

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) Vr′
    clauseH s≤ =
      (ℰ-down d s≤ p₁ W₀ (toℰ d le p₁ W₀ src))

    K : ∀ {w″} (e″ : w″ ⊒ W₀) {k} → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δTL h′ ys (entryᴸ nl) t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩) Qr
    K {w″} e″ {k} {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql)) refl
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″)
          (PreB-↑ (PreB-L h′ ys (entryᴸ nl) t (PreB-↑ preC e)) e″) ql qr
          (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δTL h′ ys (entryᴸ nl) t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩) Vr′
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂}
        {δ₂ = δTL h′ ys (entryᴸ nl) t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)))) nothing
        typedH (clauseH s≤) (λ e″ k≤ → K e″)

    body : ℰ d n′ r₁ W₀ (δTL h′ ys (entryᴸ nl) t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •) Vr′
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (λ s≤ → (core s≤))

    out : ℰᵍ d n′ (leftW w′ t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
          (extOnlyI (entryᴸ nl)
            (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) Vr′
    out = ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′))) refl
      (fromℰ d le r₁ W₀ body)

  -- the clause
  linkCl : ∀ {n} → allLink d n Y p₁ w (srcI h) Vl Vr
    → allLink d n Y r₁ w δ Ll Vr
  linkCl a e le nl =
    proj₁ (a e le nl) ,
    Clause.out e le nl (proj₁ (a e le nl)) (proj₂ (a e le nl))

-- lemma L with both bodies linked
linkLL : LinkLL
linkLL c ih d n ys Anv z p₁ yt Bnv zB r₁ w h pC vl vr (tR , a)
    with linkSame c z p₁ r₁
linkLL c ih d n ys Anv z p₁ yt Bnv zB r₁ w h pC vl vr (tR , a)
    | refl =
  ℰ-value d n (∀⊑ᴸ yt Bnv zB r₁) w (vl 《 all 》) vr
    (to-link d n yt Bnv zB r₁ w
      (MainLL.linkCl c ih d ys p₁ r₁ w h pC vl tR
        (link-of d n ys Anv z p₁ w a)))

------------------------------------------------------------------------
-- Against a right value cast
------------------------------------------------------------------------

module LinkL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ T′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ T′)
    (ih : CastCase c c′) (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′} {Y}
    (ys : Φs ∋ Y rv) (p₁ : link Y Φs ⊢ A ⊑ C′) (r₁ : link Y Φt ⊢ B ⊑ T′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (rights δ) (σR h) C′)
    (preA : PreB w (rights δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (tR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
    (a : allLink d n Y p₁ w (srcI h) Vl Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) c′) Vr

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (nl : NewLink w′ (δr (δ ↑ᴵ e) Y)) where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr

    -- the source's link clause at the target's new link
    tr = a e le nl

    t : Entry (suc (ΔL w′)) (ΔR w′)
    t = proj₁ tr

    W₀ = leftW w′ t
    h₂ = hypLL h′ ys (entryᴸ nl) t

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-L h′ ys (entryᴸ nl) t {B = C′}
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) C′)
        (Typedᴿ-mono e tR))

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) Vr′
    clauseH s≤ =
      (ℰ-down d s≤ p₁ W₀ (toℰ d le p₁ W₀ (proj₂ tr)))

    K : ∀ {w″} (e″ : w″ ⊒ W₀) {k} → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δTL h′ ys (entryᴸ nl) t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂)) ⟩)
    K {w″} e″ {k} {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
        (sym (castRen (ρS e″) (sR h₂) (eR h₂) c′ Qr))
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″)
          (PreB-↑ (PreB-L h′ ys (entryᴸ nl) t (PreB-↑ preC e)) e″)
          (PreB-↑ (PreB-L h′ ys (entryᴸ nl) t (PreB-↑ preA e)) e″) ql qr
          (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δTL h′ ys (entryᴸ nl) t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩)
          (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂}
        {δ₂ = δTL h′ ys (entryᴸ nl) t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂))))
        (just (cast (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂))))
        typedH (clauseH s≤) (λ e″ k≤ → K e″)

    body : ℰ d n′ r₁ W₀ (δTL h′ ys (entryᴸ nl) t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (λ s≤ → (core s≤))

    out : Σ[ t′ ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t′)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
          (extOnlyI (entryᴸ nl)
            (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′)))
      (sym (castRen (ρS e) (sR h) (eR h) c′ Vr′))
      (fromℰ d le r₁ W₀ body)

-- left `∀ᶜ` from `∀⊑ᴸ` to `∀⊑ᴸ`, against a right value cast
linkToLink : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ T′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ T′)
  → T′ ≢ ★ → ValueCast c′ → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} {Y Y′} (y : Φs ∋ Y rv) (Anv : NonVar A)
    (z : zero ∈ᵗ A) (p₁ : link Y Φs ⊢ A ⊑ C′) (yt : Φt ∋ Y′ rv)
    (Bnv : NonVar B) (zB : zero ∈ᵗ B) (r₁ : link Y′ Φt ⊢ B ⊑ T′)
  → CaseAt (∀ᶜ c) c′ (∀⊑ᴸ y Anv z p₁) (∀⊑ᴸ yt Bnv zB r₁)
linkToLink c c′ T≢★ vc ih y Anv z p₁ yt Bnv zB r₁ d n w h preC preA vl vr
    hyp with linkSameR c c′ z p₁ r₁
linkToLink c c′ T≢★ vc ih y Anv z p₁ yt Bnv zB r₁ d n w h preC preA vl vr
    (tR , a) | refl =
  ℰ-value d n (∀⊑ᴸ yt Bnv zB r₁) w (vl 《 all 》) (vc (sR h) (eR h) vr)
    (to-link d n yt Bnv zB r₁ w
      (λ e le nl → LinkL.Clause.out c c′ ih d n y p₁ r₁ w h preC preA vl
        tR (link-of d n y Anv z p₁ w a) e le nl))
