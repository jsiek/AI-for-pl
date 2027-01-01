module proof.LR.LinkRowsOnly where

-- File Charter:
--   * The cast lemma's row `onlyToLink` (option Q,
--     notes/step2-q-check.md): left `∀ᶜ c`, right a cast whose cast term
--     is a value, from a source `∀⊑` (the left's bound variable
--     left-only) to a target `∀⊑ᴸ` (linked to an `rvar` Y), from the
--     induction hypothesis at c against the whole right cast: the mirror
--     of `LinkToOnly.linkToOnly`.  Example: left `∀ᶜ (？X ↦ id ★)`, right
--     `(id Y) ↦ id ★`, from `∀X.★→★ ⊑ ★→★` to `∀X.X→★ ⊑ Y→★`.
--   * At a target link clause (link entry `sealᴸ α A (sealᴿ D β ★)`, β
--     the name Y reads as) the producer reads the source's left-only
--     clause at the entry without β's seal, and returns its tag; both
--     clauses are read at `leftW w′ t`.
--   * `hypOL`: the hypotheses under the binder, the source's new variable
--     left-only, the target's linked to Y (`VarI-extLinkF`, and
--     `VarI-extLink` for the flip).  The new variable's rows are the
--     seal `β ♯ ★` at Y (`genFromLink`) and, flipped, the unseal
--     (`genToLink`).

open import Data.Fin using (suc; zero)
open import Data.Maybe using (just)
open import Data.Nat using (_≤_; suc; zero; ℕ)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
  sym; trans)
open import Types
open import Consistency
open import Coercion using (_‼ˢ_; flipˢ; keepˢ; renameᵐ⇝; ⌈_⌉ˢ)
open import CastTerms using (Term; Value; _•; _⟨_⟩; _《_》; all; renameᵗᵐ)
open import Reduction using (β-∀•)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-id-eq)
open import proof.TermRename using (toRenameᵗ-∘′)
open import proof.LR.Precision
open import proof.LR.CastLemma using (EnvAt; atE; castˢ; envAt; evC; evE;
  fromW; keepC; keepE; ren≡★; sealE; toW; 𝒱→only; CastCase; CastHyp; CastHyp-↑;
  CastRel; CastRel-map; RvAt; _⟪_⟫; agree-id; eL; eR; es; igR; okR; rvN;
  rvN-id; sL; sR; srcI; starFree; starFreeR; var; varF; σL; σR)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.StoreSteps using (renameTy-id)
open import proof.LR.InterpProps using (Typedᴿ-≡; ℰᵍ-≡)
open import proof.LR.Expression using (Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-down; ℰ-value)
open import proof.LR.IdentityCast using (ℰ-stepL≤)
open import proof.LR.ConvLemma using (PreB; PreB-↑; pre≡)
open import proof.LR.CastSubst using (Agree; agree-flip; agree-ren)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case7Body using (extAgree; extEnvAt; wkAt)
open import proof.LR.VarILink using (projAt; tagAt; VarI-extLink;
  VarI-extLinkF)
open import proof.LR.LinkToOnly using (ValueCast; genFromLink; genToLink)
open import proof.LR.CastRows using (CaseAt)
open import proof.LR.Case6Var using (linkE)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Iff using (from)
open import proof.LR.Clauses

------------------------------------------------------------------------
-- The entry without the link's seal
------------------------------------------------------------------------

private
  varInj : ∀ {Θ} {X Y : TyVar Θ} → _≡_ {A = Ty Θ} (＇ X) (＇ Y) → X ≡ Y
  varInj refl = refl

------------------------------------------------------------------------
-- The hypotheses under a binder left-only in the source, linked in the
-- target
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) {Y} (yt : Φt ∋ Y rv)
    {β : TyVar (ΔR w)}
    (βeq : toRenameᵗ (ιʷ w) (proj₁ (rvN h (inj₂ yt))) ≡ β) (no : NewOnly w)
    (t : Entry (suc (ΔL w)) (ΔR w)) where

  private
    W₀ : World
    W₀ = leftW w t

    eO : W₀ ⊒ w
    eO = leftW⊒ w t

    rv = rvN h (inj₂ yt)

    β₀ : TyVar (storeR w)
    β₀ = proj₁ rv

  -- the target's and the source's interpretations of the body
  δTO δSO : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δTO = extOnlyI (linkE β (entryᴼ no)) (renI wk↪ᵗ id↪ᵗ δ)
  δSO = extOnlyI (entryᴼ no) (renI wk↪ᵗ id↪ᵗ (srcI h))

  private
    rvO : ∀ {Y′} → only Φs ∋ Y′ rv ⊎ link Y Φt ∋ Y′ rv
      → RvAt W₀ (σR h Y′) (δr δTO Y′) (CastHyp.νCR h)
    rvO (inj₁ (rv-only y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₁ y′))
    rvO (inj₂ (rv-link y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₂ y′))

  hypOL : CastHyp (only Φs) (link Y Φt) d W₀ δTO (extᵐ ν) ν′
  hypOL = record
    { σL = extsᵗ (σL h)
    ; sL = ext-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; es = entries δSO
    ; starFree = λ
        { zero ne eq → ne refl
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = starFreeR h
    ; okR = okR h
    ; igR = igR h
    ; rvN = rvO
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
        ≡ leaf ((δTO ⟪ entries δSO ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (srcI h) Z

      lvt : ∀ Z → leaf (δ ↑ᴵ E′) Z ≡ leaf (δTO ↑ᴵ e‴) (suc Z)
      lvt Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ δ Z

      β′ : TyVar (storeR w‴)
      β′ = toRenameᵗ (ρS e‴) β₀

      Tσ : renameᵗ (toRenameᵗ (ρS e‴)) (σR h Y) ≡ ＇ β′
      Tσ = cong (renameᵗ (toRenameᵗ (ρS e‴))) (proj₁ (proj₂ rv))

      mX : evC kR ‼ β′ ≡ X♯
      mX = trans (keepC kR β₀) (proj₂ (proj₂ (proj₂ rv)))

      mXF : flipᵐ (evC kR) ‼ β′ ≡ X♯
      mXF = trans (flipᵐ-‼ (evC kR) β′) (cong flipVar∼ mX)

      αeq : toRenameᵗ (ιʷ w‴) β′ ≡ toRenameᵗ (ρR e‴) β
      αeq = trans (sym (coh e‴ β₀)) (cong (toRenameᵗ (ρR e‴)) βeq)

      -- the new variable: `id α` against the seal `β ♯ ★`
      nF : ∀ k {v′} (eq′ : ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
        → CastRel d k (X⊑★ (only-here {Φ = Φs}))
            (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w‴
            ((δTO ⟪ entries δSO ⟫) ↑ᴵ e‴) (δTO ↑ᴵ e‴)
            (castˢ (sealE kL)
              (SubstEnv∼.self (atE kL (ext-SubstEnv∼ (sL h))) zero))
            (castˢ (sealE kR) (fromW (atE kR (sR h)) Y eq′ t′))
      nF k eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ pa) V))
          (genFromLink d k w‴ only-here ↔-link-here (ρL e‴) (ρR e‴) β
            (entryᴼ no)
            refl refl αeq (sealE kR) (sealE kR ‼ˢ β′) (proj₁ pa) refl mX)
        where
        pa = projAt (sealE kR) (fromW (atE kR (sR h)) Y eq′ t′) Tσ mX

      -- its flip: `id α` against the unseal `β ♭ ★`
      nT : ∀ k {v′} (eq′ : flipᵐ ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′)
        → CastRel d k (X⊑Y (↔-link-here {Φ = Φt} {Y = Y}))
            (X⊑★ (only-here {Φ = Φs})) w‴
            (δTO ↑ᴵ e‴) ((δTO ⟪ entries δSO ⟫) ↑ᴵ e‴)
            (castˢ (flipˢ (sealE kL))
              (SubstEnv∼.self
                (flip-SubstEnv∼ (atE kL (ext-SubstEnv∼ (sL h)))) zero))
            (castˢ (flipˢ (sealE kR))
              (toW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′))
      nT k eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ ta) V))
          (genToLink d k w‴ ↔-link-here only-here (ρL e‴) (ρR e‴) β
            (entryᴼ no)
            refl refl αeq (flipˢ (sealE kR)) (flipˢ (sealE kR) ‼ˢ β′)
            (proj₁ ta) refl mXF)
        where
        ta = tagAt (flipˢ (sealE kR))
          (toW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′) Tσ mXF

      var₂ = VarI-extLinkF Y d w‴ lvs lvt aL aR (var h E′ kL₁ kR₁) nF

      varF₂ = VarI-extLink Y d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E′ kL₁ kR₁) nT

  PreB-O : ∀ {B} → PreB w (rights δ) (σR h) B → PreB W₀ (rights δTO) (σR h) B
  pre≡ (PreB-O {B} pb) =
    trans (sym (ren-rights id↪ᵗ (rights δ) B))
      (trans (renameTy-id (substᵗ (δr δ) B)) (pre≡ pb))

  Typedᴿ-O : ∀ {B V} → Typedᴿ w (substᵗ (δr δ) B) V
    → Typedᴿ W₀ (substᵗ (δr δTO) B) V
  Typedᴿ-O {B} (typedᴿ T₀ eq tV) =
    typedᴿ T₀
      (trans (sym (ren-rights id↪ᵗ (rights δ) B))
        (trans (renameTy-id (substᵗ (δr δ) B)) eq))
      tV

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

module OnlyL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ T′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ T′)
    (ih : CastCase c c′) (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′} {Y}
    (yt : Φt ∋ Y rv) (p₁ : only Φs ⊢ A ⊑ C′) (r₁ : link Y Φt ⊢ B ⊑ T′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (rights δ) (σR h) C′)
    (preA : PreB w (rights δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (tR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
    (a : Only d n p₁ w (srcI h) Vl Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) c′) Vr

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤ n) {β}
      (βeq : toRenameᵗ (ιʷ w′) (proj₁ (rvN (CastHyp-↑ h e) (inj₂ yt)))
        ≡ β) (no : NewOnly w′) where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr

    -- the source's left-only clause at the entry without the seal
    tr = a e le no

    t : Entry (suc (ΔL w′)) (ΔR w′)
    t = proj₁ tr

    W₀ = leftW w′ t
    h₂ = hypOL h′ yt βeq no t
    δT₂ = δTO h′ yt βeq no t

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-O h′ yt βeq no t {B = C′}
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) C′)
        (Typedᴿ-mono e tR))

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) Vr′
    clauseH s≤ =
      (ℰ-down d s≤ p₁ W₀ (proj₂ tr))

    K : ∀ {w″} (e″ : w″ ⊒ W₀) {k} → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δT₂ ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂)) ⟩)
    K {w″} e″ {k} {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
        (sym (castRen (ρS e″) (sR h₂) (eR h₂) c′ Qr))
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″)
          (PreB-↑ (PreB-O h′ yt βeq no t (PreB-↑ preC e)) e″)
          (PreB-↑ (PreB-O h′ yt βeq no t (PreB-↑ preA e)) e″) ql qr
          (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ δT₂ ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩)
          (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δT₂}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂))))
        (just (cast (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂))))
        typedH (clauseH s≤) (λ e″ k≤ → K e″)

    body : ℰ d n′ r₁ W₀ (δTO h′ yt βeq no t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (λ s≤ → (core s≤))

    out : Σ[ t′ ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t′)
        (λ {m} le′ w″ e′ → 𝒱 d m r₁ w″
          (extOnlyI (linkE β (entryᴼ no))
            (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′)))
      (sym (castRen (ρS e) (sR h) (eR h) c′ Vr′))
      body

  -- the target's link clause: at its link entry, the source's clause at
  -- the entry without the link's seal
  linkCl : Link d n Y r₁ w δ Ll Rr
  linkCl e le (newLink βL isN no) =
    Clause.out e le
      (varInj (trans (sym (proj₁ (proj₂ (proj₂
        (rvN (CastHyp-↑ h e) (inj₂ yt)))))) isN)) no

-- left `∀ᶜ` from `∀⊑` to `∀⊑ᴸ`, against a right value cast whose
-- source is not `★`
onlyToLink : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ T′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ T′)
  → C′ ≢ ★ → ValueCast c′ → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} {Y′} (Anv : NonVar A) (z : zero ∈ᵗ A)
    (p₁ : only Φs ⊢ A ⊑ C′) (yt : Φt ∋ Y′ rv) (Bnv : NonVar B)
    (zB : zero ∈ᵗ B) (r₁ : link Y′ Φt ⊢ B ⊑ T′)
  → CaseAt (∀ᶜ c) c′ (∀⊑ Anv z p₁) (∀⊑ᴸ yt Bnv zB r₁)
onlyToLink c c′ C≢★ vc ih Anv z p₁ yt Bnv zB r₁ d n w h preC preA vl vr
    (tR , a) =
  ℰ-value d n (∀⊑ᴸ yt Bnv zB r₁) w (vl 《 all 》) (vc (sR h) (eR h) vr)
    (from (link⇔ d n Bnv zB r₁ w)
      (OnlyL.linkCl c c′ ih d n yt p₁ r₁ w h preC preA vl tR
        (𝒱→only d n Anv z p₁ w a)))
