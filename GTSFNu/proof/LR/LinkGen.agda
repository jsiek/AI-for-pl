module proof.LR.LinkGen where

-- File Charter:
--   * The cast lemma's row `genLinkVal` (`LinkRows.GenLinkVal`, option Q
--     of notes/step2-q-check.md): a left `gen c` against a right value
--     cast g, into a target `∀⊑ᴸ` (the left's new variable linked to an
--     `rvar` Y), from the induction hypothesis at c against the whole
--     right cast.  Example: left `gen (X! ↦ ？X)` on `ƛ x`, right
--     `Y! ↦ ？Y` on `ƛ y`, Y read as the sealed name β, from
--     `★→★ ⊑ ★→★` to `∀X.X→X ⊑ Y→Y` (X linked to Y).
--   * Both sides are values; the goal is the target's link clause.  At a
--     clause (a future w′, a new left name α with link entry
--     `sealᴸ α A (sealᴿ D β ★)`) the producer tags α with the entry
--     without β's seal, `sealᴸ α A D`, and reads the
--     source weakened past α (as `CaseGen.MainGV`); the left takes
--     `β-ν•` (`stepG`), the right does not move.
--   * `hypGL`: the hypotheses under the binder, α of mode `★∼X`, kept,
--     left-only in the source (entry `sealᴸ α A D`) and linked to Y
--     in the target.  The new variable's rows: `genFrom` is `id α`
--     against Y's seal `β ♯` (`genFromLink`), `fromP` is `？α` against
--     it (`LinkGenRel.fromKeptLink`); flipped, `genTo` is `id α` against
--     the unseal `β ♭` (`genToLink`), `toP` is `α!` against it
--     (`LinkGenRel.toKeptLink`).  The interpretations under the binder
--     are `LinkRowsOnly`'s (`δTO`, `δSO`).

open import Data.Fin using (suc; zero)
open import Data.Nat using (_≤_; suc; zero; ℕ)
open import Data.Nat.Properties using (≤-trans)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
  subst; sym; trans)
open import Types
open import Consistency
open import Coercion using (_‼ˢ_; flipˢ; keepˢ)
open import CastTerms using (Term; Value; _•; renameᵗᵐ; ⇑ᵗᵐ)
open import proof.TermRename using (renameᵗᵐ-id; toRenameᵗ-∘′)
open import proof.TypeInTermSubst using (renameᵗ-id; renameᵗᵐ-preserves-Value;
  toRename-id-eq)
open import proof.LR.Precision
open import proof.LR.CastLemma using (EnvAt; atE; castˢ; envAt; evC; evE;
  fromW; keepC; keepE; ren≡★; sealE; toW; CastCase; CastHyp; CastHyp-↑;
  CastRel; CastRel-map; RvAt; _⟪_⟫; agree-id; eL; eR; es; igR; okR; rvN;
  rvN-id; sL; sR; srcI; starFree; starFreeR; var; varF; σL; σR)
open import proof.LR.PrecisionSubst using (renᵖ; wk-onlyᴿ; wk-onlyᵖ)
open import proof.LR.Relation
open import proof.LR.InterpProps using (Typedᴿ-≡; ℰᵍ-≡)
open import proof.LR.Monotone using (𝒱-down; 𝒱-mono)
open import proof.LR.Expression using (Typedᴿ-mono; ℰ-value)
open import proof.LR.IdentityCast using (ℰ-stepL≤)
open import proof.LR.Iff using (from; to)
open import proof.LR.SubstLemma using (RenI; rleaf; rr≡; 𝒱-ren; 𝒱-substR)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastSubst using (Agree; agree-flip; agree-ren)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case7Body using (wkAt)
open import proof.LR.CaseLGen using (genAgree; genEnvAt; genValueL; stepG)
open import proof.LR.VarILink using (projAt; tagAt)
open import proof.LR.LinkInstVar using (VarI-extLinkFV; VarI-extLinkV)
open import proof.LR.LinkToOnly using (genFromLink; genToLink)
open import proof.LR.LinkRowsOnly using (PreB-O; Typedᴿ-O; δSO; δTO)
open import proof.LR.LinkGenRel using (fromKeptLink; toKeptLink)
open import proof.LR.LinkRows using (GenLinkVal)
open import proof.LR.Case6Var using (linkE)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses

private
  varInj : ∀ {Θ} {X Y : TyVar Θ} → _≡_ {A = Ty Θ} (＇ X) (＇ Y) → X ≡ Y
  varInj refl = refl

------------------------------------------------------------------------
-- The hypotheses under a `gen` binder linked in the target
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) {Y} (yt : Φt ∋ Y rv)
    {β : TyVar (ΔR w)}
    (βeq : toRenameᵗ (ιʷ w) (proj₁ (rvN h (inj₂ yt))) ≡ β)
    (no : NewOnly w) where

  -- α's tag: the entry without the link's seal
  tGL : Entry (suc (ΔL w)) (ΔR w)
  tGL = entryᴼ no

  private
    W₀ : World
    W₀ = leftW w tGL

    eO : W₀ ⊒ w
    eO = leftW⊒ w tGL

    rv = rvN h (inj₂ yt)

    β₀ : TyVar (storeR w)
    β₀ = proj₁ rv

    δT₀ = δTO h yt βeq no tGL

    rvO : ∀ {Y′} → only Φs ∋ Y′ rv ⊎ link Y Φt ∋ Y′ rv
      → RvAt W₀ (σR h Y′) (δr δT₀ Y′) (CastHyp.νCR h)
    rvO (inj₁ (rv-only y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₁ y′))
    rvO (inj₂ (rv-link y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₂ y′))

  hypGL : CastHyp (only Φs) (link Y Φt) d W₀ δT₀ (genᵐ ν) ν′
  hypGL = record
    { σL = extsᵗ (σL h)
    ; sL = gen-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; es = entries (δSO h yt βeq no tGL)
    ; starFree = λ
        { zero ne ()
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
        (kL : EnvAt (ρL e‴) (genᵐ (CastHyp.νL h)) (genᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (CastHyp.νR h) (CastHyp.νCR h)) where

      δS₀ = δSO h yt βeq no tGL

      E′ : w‴ ⊒ w
      E′ = ⊒-trans e‴ eO

      hR : ∀ Y′ → toRenameᵗ (ρS e‴) (toRenameᵗ id↪ᵗ Y′)
        ≡ toRenameᵗ (ρS E′) Y′
      hR = toRenameᵗ-∘′ (ρS e‴) id↪ᵗ

      kL₁ : EnvAt (ρL E′) (CastHyp.νL h) (CastHyp.νCL h)
      kL₁ = genEnvAt (ρL E′) (wkAt (ρL e‴)) kL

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

      aL : Agree suc (atE kL₁ (sL h)) (atE kL (gen-SubstEnv∼ (sL h)))
      aL = genAgree (ρL E′) (wkAt (ρL e‴)) kL (sL h)

      kid : ∀ Y′ → CastHyp.νR h ‼ toRenameᵗ id↪ᵗ Y′ ≡ CastHyp.νR h ‼ Y′
      kid Y′ = cong (CastHyp.νR h ‼_) (toRename-id-eq Y′)

      aR : Agree (λ Y′ → Y′) (atE kR₁ (sR h)) (atE kR (sR h))
      aR = agree-ren {ν₂ = evE kR} {evE kR} (toRenameᵗ id↪ᵗ)
        (toRenameᵗ (ρS e‴)) (toRenameᵗ (ρS E′)) kid (keepE kR) (keepE kR₁)
        refl hR (agree-id (sR h) kid)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E′) Z
        ≡ leaf ((δT₀ ⟪ entries δS₀ ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (srcI h) Z

      lvt : ∀ Z → leaf (δ ↑ᴵ E′) Z ≡ leaf (δT₀ ↑ᴵ e‴) (suc Z)
      lvt Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ δ Z

      -- the new left name
      α : TyVar (ΔL w‴)
      α = toRenameᵗ (ρL e‴) zero

      vF : flipᵐ (evC kL) ‼ α ≡ X∼★
      vF = trans (flipᵐ-‼ (evC kL) α) (cong flipVar∼ (keepC kL zero))

      -- the linked name in the store of w‴, sealed there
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

      -- `id α` against the seal `β ♯ ★`
      nF : ∀ k {v′} (eq′ : ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
        → CastRel d k (X⊑★ (only-here {Φ = Φs}))
            (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w‴
            ((δT₀ ⟪ entries δS₀ ⟫) ↑ᴵ e‴) (δT₀ ↑ᴵ e‴)
            (castˢ (sealE kL)
              (SubstEnv∼.self (atE kL (gen-SubstEnv∼ (sL h))) zero))
            (castˢ (sealE kR) (fromW (atE kR (sR h)) Y eq′ t′))
      nF k eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ pa) V))
          (genFromLink d k w‴ only-here ↔-link-here (ρL e‴) (ρR e‴) β
            (entryᴼ no)
            refl refl αeq (sealE kR) (sealE kR ‼ˢ β′) (proj₁ pa) refl mX)
        where
        pa = projAt (sealE kR) (fromW (atE kR (sR h)) Y eq′ t′) Tσ mX

      -- `？α` against the seal `β ♯ ★`
      nFP : ∀ k {u} (eq : ★∼X ≡ u) (tu : ★ToVar u) {v′}
          (eq′ : ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
        → CastRel d k (★⊑★ {Φ = only Φs})
            (X⊑Y (↔-link-here {Φ = Φt} {Y = Y})) w‴
            ((δT₀ ⟪ entries δS₀ ⟫) ↑ᴵ e‴) (δT₀ ↑ᴵ e‴)
            (castˢ (sealE kL)
              (fromW (atE kL (gen-SubstEnv∼ (sL h))) zero eq tu))
            (castˢ (sealE kR) (fromW (atE kR (sR h)) Y eq′ t′))
      nFP k refl from★-dynamic eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ pa) V))
          (fromKeptLink d k w‴ {Φs = only Φs}
            {δs = (δT₀ ⟪ entries δS₀ ⟫) ↑ᴵ e‴} ↔-link-here _ (tags≡ e‴ zero)
                refl αeq
            (sealE kL) (sealE kL ‼ˢ α) _ refl (keepC kL zero) (sealE kR)
            (sealE kR ‼ˢ β′) (proj₁ pa) refl mX)
        where
        pa = projAt (sealE kR) (fromW (atE kR (sR h)) Y eq′ t′) Tσ mX

      -- the flips: `id α` against the unseal `β ♭ ★`, and `α!` against it
      nT : ∀ k {v′} (eq′ : flipᵐ ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′)
        → CastRel d k (X⊑Y (↔-link-here {Φ = Φt} {Y = Y}))
            (X⊑★ (only-here {Φ = Φs})) w‴
            (δT₀ ↑ᴵ e‴) ((δT₀ ⟪ entries δS₀ ⟫) ↑ᴵ e‴)
            (castˢ (flipˢ (sealE kL))
              (SubstEnv∼.self
                (flip-SubstEnv∼ (atE kL (gen-SubstEnv∼ (sL h)))) zero))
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

      nTP : ∀ k {u} (eq : X∼★ ≡ u) (tu : VarTo★ u) {v′}
          (eq′ : flipᵐ ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′)
        → CastRel d k (X⊑Y (↔-link-here {Φ = Φt} {Y = Y}))
            (★⊑★ {Φ = only Φs}) w‴
            (δT₀ ↑ᴵ e‴) ((δT₀ ⟪ entries δS₀ ⟫) ↑ᴵ e‴)
            (castˢ (flipˢ (sealE kL))
              (toW (flip-SubstEnv∼ (atE kL (gen-SubstEnv∼ (sL h)))) zero
                eq tu))
            (castˢ (flipˢ (sealE kR))
              (toW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′))
      nTP k refl to★-dynamic eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ ta) V))
          (toKeptLink d k w‴ {Φt = only Φs}
            {δt = (δT₀ ⟪ entries δS₀ ⟫) ↑ᴵ e‴} ↔-link-here _ (tags≡ e‴ zero)
                refl αeq
            (flipˢ (sealE kL)) (flipˢ (sealE kL) ‼ˢ α) _ refl vF
            (flipˢ (sealE kR)) (flipˢ (sealE kR) ‼ˢ β′) (proj₁ ta) refl
            mXF)
        where
        ta = tagAt (flipˢ (sealE kR))
          (toW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′) Tσ mXF

      var₂ = VarI-extLinkFV Y d w‴ lvs lvt aL aR (var h E′ kL₁ kR₁) nF nFP
        (λ k → λ { refl () })

      varF₂ = VarI-extLinkV Y d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E′ kL₁ kR₁) nT nTP (λ k → λ { refl () })

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

module GenL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C′ T′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) (g : ν′ ⊢ C′ ∼ T′)
    (ih : CastCase c g) (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′} {Y}
    (yt : Φt ∋ Y rv) (p : Φs ⊢ A ⊑ C′) (r₁ : link Y Φt ⊢ B ⊑ T′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (rights δ) (σR h) C′)
    (preA : PreB w (rights δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (tR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
    (a : 𝒱 d n p w (srcI h) Vl Vr)
  where

  cG = (gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) cG) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) g) Vr

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤ n) {β}
      (βeq : toRenameᵗ (ιʷ w′) (proj₁ (rvN (CastHyp-↑ h e) (inj₂ yt)))
        ≡ β)
      (no : NewOnly w′) where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    t = tGL h′ yt βeq no
    W₀ = leftW w′ t
    h₂ = hypGL h′ yt βeq no

    RI : RenI (wk-onlyᴿ {Ψ = Φs}) (renI wk↪ᵗ id↪ᵗ (srcI h′))
      (δSO h′ yt βeq no t)
    rr≡ RI Y′ = refl
    rleaf RI X = refl

    -- the source, weakened past the new name
    src : ∀ {s} → s ≤ n′
      → 𝒱 d s (wk-onlyᵖ p) W₀ (srcI h₂) (⇑ᵗᵐ Vl′) Vr′
    src {s} s≤ =
      (to (𝒱-substR d s (renameᵗ-id C′) (renᵖ wk-onlyᴿ p) W₀)
          (to (𝒱-ren d s wk-onlyᴿ p W₀ RI)
            (subst (𝒱 d s p W₀ (renI wk↪ᵗ id↪ᵗ (srcI h′))
                     (⇑ᵗᵐ Vl′))
              (renameᵗᵐ-id Vr′)
              (𝒱-mono d s p (leftW⊒ w′ t)
                (𝒱-mono d s p e
                  (𝒱-down d (≤-trans s≤ le) p w a))))))

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-O h′ yt βeq no t {B = C′}
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) C′)
        (Typedᴿ-mono e tR))

    K : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δTO h′ yt βeq no t)
          (castˢ (eL h₂) (subst∼ (sL h₂) c) (⇑ᵗᵐ Vl′))
          (castˢ (eR h′) (subst∼ (sR h′) g) Vr′)
    K {s} s≤ =
      ih d s (wk-onlyᵖ p) r₁ W₀ h₂
        (PreB-O h′ yt βeq no t (PreB-↑ preC e))
        (PreB-O h′ yt βeq no t (PreB-↑ preA e))
        (renameᵗᵐ-preserves-Value wk↪ᵗ vl′)
        (renameᵗᵐ-preserves-Value (ρS e) vr) (typedH , src s≤)

    body : ℰ d n′ r₁ W₀ (δTO h′ yt βeq no t)
      (castˢ (eL h′) (subst∼ (sL h′) cG) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) g) Vr′)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (stepG c A≢★ (sL h′) (eL h′) vl′)
        (λ s≤ → (K s≤))

    out : Σ[ t′ ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t′)
        (λ {m} le′ w″ e′ → 𝒱 d m r₁ w″
          (extOnlyI (linkE β (entryᴼ no))
            (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) cG Vl′)))
      (sym (castRen (ρS e) (sR h) (eR h) g Vr′))
      body

  -- the target's link clause: α tagged with its link entry without the
  -- link's seal
  linkCl : Link d n Y r₁ w δ Ll Rr
  linkCl e le (newLink βL isN no) =
    Clause.out e le
      (varInj (trans (sym (proj₁ (proj₂ (proj₂
        (rvN (CastHyp-↑ h e) (inj₂ yt)))))) isN)) no

-- a left `gen` into a target `∀⊑ᴸ`, against a right value cast: the
-- hypothesis at the body against the whole right cast
genLinkVal : GenLinkVal
genLinkVal c A≢★ ec ni g T≢★ ih gv p yt b z r₁ d n w h pC pA vl vr
    (tR , a) =
  ℰ-value d n (∀⊑ᴸ yt b z r₁) w (genValueL c A≢★ ec ni (sL h) (eL h) vl)
    (gv (sR h) (eR h) vr)
    (from (link⇔ d n b z r₁ w)
      (GenL.linkCl c A≢★ g ih d n yt p r₁ w h pC pA vl vr tR a))
