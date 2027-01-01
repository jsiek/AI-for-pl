module proof.LR.LinkInst where

-- File Charter:
--   * The cast lemma's row `instLink` (option Q, notes/step2-q-check.md,
--     "The new rows: a source ∀⊑ᴸ"): a left `inst c`
--     from a source `∀⊑ᴸ` (the left's bound variable linked to an
--     `rvar` Y), against any right cast c′, from the induction
--     hypothesis at the body c against the whole right cast.  Example:
--     left `inst (？X ↦ X!) : ∀X.X→X ∼ ★→★` on `Λ ƛ x`, right
--     `？Y ↦ Y! : Y→Y ∼ ★→★` on `ƛ y`, Y read as the store name β,
--     from `∀X.X→X ⊑ Y→Y` (X linked to Y) to `★→★ ⊑ ★→★`.
--   * As `CaseInstInst.caseInstOnly` (case 4): the left runs `β-ν̅` and
--     allocates α := `★` (`CaseLInst.allocInst`), the right does not
--     move.  The source's link clause is read at α with the link entry
--     `sealᴸ α ★ (sealᴿ D β ★)`, D the closure of `★⊑★`, and its tag is
--     α's tag (fix A+).
--   * `hypInstLink`: the hypotheses under the binder; α has mode `X∼★`,
--     sealed (`sealed⁺`), linked to Y in the source and left-only
--     (entry `sealᴸ α ★ D`) in the target.  The new variable's
--     rows (`LinkInstVar.VarI-extLinkV`): `toP` is `α ♭` against Y's
--     cast `β ♭` (`tagAt`), which undo the link entry's two seals
--     (`CaseInstInst.toNewP`); flipped, `fromP` is `α ♯` against `β ♯`
--     (`projAt`, `fromNewP`); `genTo`/`genFrom` are `id α` against `β ♭`
--     / `β ♯` (`LinkToOnly.genToLink`, `genFromLink`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just)
open import Data.Nat using (_≤_; suc)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
  sym; trans)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (⌈_⌉ˢ; sealed⁺; _‼ˢ_; flipˢ; renameᵐ⇝; ν̅ᵐ)
  renaming (_∷_ to _∷ˢ_)
open import CastTerms using (Term; Value; _•; _⟨_⟩)
open import proof.TermRename using (renameᵗᵐ-id; toRenameᵗ-∘′)
open import proof.TypeInTermSubst using (renameᵗ-id; toRename-id-eq)
open import proof.LR.Precision
open import proof.LR.CastLemma using (EnvAt; atE; castˢ; envAt; evC; evE;
  fromW; keepC; keepE; ren≡★; sealE; toW; CastCase; CastHyp; CastHyp-↑;
  CastRel; CastRel-map; RvAt; _⟪_⟫; agree-id; eL; eR; es; igR; okR; rvN;
  rvN-id; sL; sR; srcI; starFree; starFreeR; var; varF; σL; σR; ℰ-conv)
open import proof.LR.Case7Body using (wkAt; PreB-only; Typedᴿ-only; δT)
open import proof.LR.PrecisionSubst using (renᵖ; wk-onlyᴿ; wk-onlyᵖ)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.InterpProps using (ℰ-resp; ℰᵍ-≡)
open import proof.LR.Expression using (ℰ-bind₂ᵀ)
open import proof.LR.Iff using (to; from)
open import proof.LR.SubstLemma using (RenI; RenI-↑; rleaf; rr≡; 𝒱-ren;
  𝒱-substR)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastSubst using (Agree; agree-flip; agree-ren)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.CompatLamOnly using (no₀)
open import proof.LR.CaseLInst using (castSR; instAgree; instB★; instEnvAt;
  allocInst)
open import proof.LR.CaseInstInst using (fromNewP; toNewP)
open import proof.LR.VarILink using (projAt; tagAt)
open import proof.LR.LinkToOnly using (genFromLink; genToLink; linkName)
open import proof.LR.LinkInstVar using (VarI-extLinkFV; VarI-extLinkV)
open import proof.LR.CastRows using (CaseAt)
open import proof.LR.Case6Var using (linkE)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses

------------------------------------------------------------------------
-- The hypotheses under the `inst` binder, linked in the source
------------------------------------------------------------------------

-- β is the name Y reads as (`linkName`), up to the renaming of a world
-- extension (here `⊒-refl`)
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) {Y} (y : Φs ∋ Y rv)
    (β : TyVar (ΔR w)) (βeq : linkName h y ≡ β)
    (t : Entry (suc (ΔL w)) (ΔR w)) where

  private
    nw = no₀ w

    W₀ : World
    W₀ = leftW w t

    eO : W₀ ⊒ w
    eO = leftW⊒ w t

    rv = rvN h (inj₁ y)

    β₀ : TyVar (storeR w)
    β₀ = proj₁ rv

  -- the source's interpretation of the body: the link clause's, at the
  -- link entry of `★⊑★`, sealed at α and β
  δIL : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δIL = extOnlyI (linkE β (entryᴼ nw)) (srcI h ↑ᴼ nw)

  private
    -- the `rvar`s under the binder
    rvL : ∀ {Y′} → link Y Φs ∋ Y′ rv ⊎ only Φt ∋ Y′ rv
      → RvAt W₀ (σR h Y′) (δr (δT h nw t) Y′) (CastHyp.νCR h)
    rvL (inj₁ (rv-link y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₁ y′))
    rvL (inj₂ (rv-only y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₂ y′))

  -- the hypotheses under the binder, at `leftW w t`
  hypInstLink : CastHyp (link Y Φs) (only Φt) d W₀ (δT h nw t) (instᵐ ν)
    ν′
  hypInstLink = record
    { σL = extsᵗ (σL h)
    ; sL = inst-SubstEnv∼ (sL h)
    ; eL = sealed⁺ ∷ˢ eL h
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; es = entries δIL
    ; starFree = λ
        { zero ne ()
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
        (kL : EnvAt (ρL e‴) (instᵐ (CastHyp.νL h)) (ν̅ᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (CastHyp.νR h) (CastHyp.νCR h)) where

      E : w‴ ⊒ w
      E = ⊒-trans e‴ eO

      hR : ∀ Y′ → toRenameᵗ (ρS e‴) (toRenameᵗ id↪ᵗ Y′)
        ≡ toRenameᵗ (ρS E) Y′
      hR = toRenameᵗ-∘′ (ρS e‴) id↪ᵗ

      kL₁ : EnvAt (ρL E) (CastHyp.νL h) (CastHyp.νCL h)
      kL₁ = instEnvAt (ρL E) (wkAt (ρL e‴)) kL

      kR₁ : EnvAt (ρS E) (CastHyp.νR h) (CastHyp.νCR h)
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

      aL : Agree suc (atE kL₁ (sL h)) (atE kL (inst-SubstEnv∼ (sL h)))
      aL = instAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)

      kid : ∀ Y′ → CastHyp.νR h ‼ toRenameᵗ id↪ᵗ Y′ ≡ CastHyp.νR h ‼ Y′
      kid Y′ = cong (CastHyp.νR h ‼_) (toRename-id-eq Y′)

      aR : Agree (λ Y′ → Y′) (atE kR₁ (sR h)) (atE kR (sR h))
      aR = agree-ren {ν₂ = evE kR} {evE kR} (toRenameᵗ id↪ᵗ)
        (toRenameᵗ (ρS e‴)) (toRenameᵗ (ρS E)) kid (keepE kR) (keepE kR₁)
        refl hR (agree-id (sR h) kid)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
        ≡ leaf ((δT h nw t ⟪ entries δIL ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (srcI h) Z

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δT h nw t ↑ᴵ e‴) (suc Z)
      lvt Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ δ Z

      -- the new left name
      α : TyVar (ΔL w‴)
      α = toRenameᵗ (ρL e‴) zero

      vF : flipᵐ (evC kL) ‼ α ≡ X♯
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

      -- `id α` against the unseal `β ♭ ★`
      nT : ∀ k {v′} (eq′ : ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′)
        → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
            (X⊑★ (only-here {Φ = Φt})) w‴
            ((δT h nw t ⟪ entries δIL ⟫) ↑ᴵ e‴) (δT h nw t ↑ᴵ e‴)
            (castˢ (sealE kL)
              (SubstEnv∼.self (atE kL (inst-SubstEnv∼ (sL h))) zero))
            (castˢ (sealE kR) (toW (atE kR (sR h)) Y eq′ t′))
      nT k eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ ta) V))
          (genToLink d k w‴ ↔-link-here only-here (ρL e‴) (ρR e‴) β
            (entryᴼ nw) refl refl αeq (sealE kR) (sealE kR ‼ˢ β′)
            (proj₁ ta) refl mX)
        where
        ta = tagAt (sealE kR) (toW (atE kR (sR h)) Y eq′ t′) Tσ mX

      -- `α ♭` against `β ♭`: both seals of the link entry undone
      nTP : ∀ k {u} (eq : X∼★ ≡ u) (tu : VarTo★ u) {v′}
          (eq′ : ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′)
        → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
            (★⊑★ {Φ = only Φt}) w‴
            ((δT h nw t ⟪ entries δIL ⟫) ↑ᴵ e‴) (δT h nw t ↑ᴵ e‴)
            (castˢ (sealE kL)
              (toW (atE kL (inst-SubstEnv∼ (sL h))) zero eq tu))
            (castˢ (sealE kR) (toW (atE kR (sR h)) Y eq′ t′))
      nTP k refl to★-dynamic eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ ta) V))
          (toNewP d k w‴ {Φt = only Φt} {δt = δT h nw t ↑ᴵ e‴} ↔-link-here refl
            αeq (sealE kL) (sealE kL ‼ˢ α) _ refl (keepC kL zero) (sealE kR)
            (sealE kR ‼ˢ β′) (proj₁ ta) refl mX)
        where
        ta = tagAt (sealE kR) (toW (atE kR (sR h)) Y eq′ t′) Tσ mX

      -- the flips: `id α` against the seal `β ♯ ★`, and `α ♯` against it
      nF : ∀ k {v′} (eq′ : flipᵐ ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
        → CastRel d k (X⊑★ (only-here {Φ = Φt}))
            (X⊑Y (↔-link-here {Φ = Φs} {Y = Y})) w‴
            (δT h nw t ↑ᴵ e‴) ((δT h nw t ⟪ entries δIL ⟫) ↑ᴵ e‴)
            (castˢ (flipˢ (sealE kL))
              (SubstEnv∼.self
                (flip-SubstEnv∼ (atE kL (inst-SubstEnv∼ (sL h)))) zero))
            (castˢ (flipˢ (sealE kR))
              (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′))
      nF k eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ pa) V))
          (genFromLink d k w‴ only-here ↔-link-here (ρL e‴) (ρR e‴) β
            (entryᴼ nw) refl refl αeq (flipˢ (sealE kR))
            (flipˢ (sealE kR) ‼ˢ β′) (proj₁ pa) refl mXF)
        where
        pa = projAt (flipˢ (sealE kR))
          (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′) Tσ mXF

      nFP : ∀ k {u} (eq : ★∼X ≡ u) (tu : ★ToVar u) {v′}
          (eq′ : flipᵐ ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
        → CastRel d k (★⊑★ {Φ = only Φt})
            (X⊑Y (↔-link-here {Φ = Φs} {Y = Y})) w‴
            (δT h nw t ↑ᴵ e‴) ((δT h nw t ⟪ entries δIL ⟫) ↑ᴵ e‴)
            (castˢ (flipˢ (sealE kL))
              (fromW (flip-SubstEnv∼ (atE kL (inst-SubstEnv∼ (sL h))))
                zero eq tu))
            (castˢ (flipˢ (sealE kR))
              (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′))
      nFP k refl from★-dynamic eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ pa) V))
          (fromNewP d k w‴ {Φs = only Φt} {δs = δT h nw t ↑ᴵ e‴} ↔-link-here
            refl αeq (flipˢ (sealE kL)) (flipˢ (sealE kL) ‼ˢ α) _ refl vF
                (flipˢ (sealE kR))
            (flipˢ (sealE kR) ‼ˢ β′) (proj₁ pa) refl mXF)
        where
        pa = projAt (flipˢ (sealE kR))
          (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′) Tσ mXF

      var₂ = VarI-extLinkV Y d w‴ lvs lvt aL aR (var h E kL₁ kR₁) nT nTP
        (λ k → λ { refl () })

      varF₂ = VarI-extLinkFV Y d w‴ lvt lvs (agree-flip aL)
        (agree-flip aR) (varF h E kL₁ kR₁) nF nFP (λ k → λ { refl () })

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

module MainIL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ D′ : Ty Δ′} (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B)
    (c′ : ν′ ⊢ C′ ∼ D′) (ih : CastCase c c′)
    (d : Dir) {Φs Φt : Corr Δ Δ′} {Y} (y : Φs ∋ Y rv)
    (p₁ : link Y Φs ⊢ A ⊑ C′) (r : Φt ⊢ B ⊑ D′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (rights δ) (σR h) C′) (preA : PreB w (rights δ) (σR h) D′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)}
    (tyR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  nw = no₀ w

  cR = ⌈ subst∼ (sR h) c′ ⌉ˢ (eR h)

  -- the name Y reads as, renamed along `⊒-refl w`
  β₁ : TyVar (ΔR w)
  β₁ = toRenameᵗ id↪ᵗ (linkName h y)

  βeq : linkName h y ≡ β₁
  βeq = sym (toRename-id-eq (linkName h y))

  module Body (t : Entry (suc (ΔL w)) (ΔR w)) where

    W₀ = leftW w t
    h₂ = hypInstLink h y β₁ βeq t
    cB = ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)

    RI : RenI (wk-onlyᴿ {Ψ = Φt}) (δ ↑ᴼ nw) (δT h nw t)
    rr≡ RI Y′ = refl
    rleaf RI X = refl

    -- the target `⇑ B` under `only Φt` is B under Φt
    conv : ∀ {w″} (e″ : w″ ⊒ W₀) {m} w′ (e : w′ ⊒ w″) {V V′}
      → 𝒱 d m (wk-onlyᵖ r) w′ ((δT h nw t ↑ᴵ e″) ↑ᴵ e) V V′
      → 𝒱 d m r w′ (((δ ↑ᴼ nw) ↑ᴵ e″) ↑ᴵ e) V V′
    conv e″ {m} w′ e a =
      from (𝒱-ren d m wk-onlyᴿ r w′ (RenI-↑ (RenI-↑ RI e″) e))
        (from (𝒱-substR d m (renameᵗ-id D′) (renᵖ wk-onlyᴿ r) w′)
          a)

    K : ∀ {w″} (e″ : w″ ⊒ W₀) {k} {Ql Qr} → Value Ql → Value Qr
      → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C′) Qr
      → ℰ d k r w″ ((δ ↑ᴼ nw) ↑ᴵ e″) (Ql ⟨ renameᵐ⇝ (ρL e″) cB ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) cR ⟩)
    K {w″} e″ {k} {Ql} {Qr} ql qr q tq =
      ℰ-conv d k (wk-onlyᵖ r) r w″ (conv e″)
        (ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
          (sym (castRen (ρS e″) (sR h) (eR h) c′ Qr))
          (ih d k p₁ (wk-onlyᵖ r) w″ (CastHyp-↑ h₂ e″)
            (PreB-↑ (PreB-only h nw t preC) e″)
            (PreB-↑ (PreB-only h nw t preA) e″) ql qr (tq , q)))

    core : ∀ {s} → ℰ d s p₁ W₀ (srcI h₂) (Vl •) Vr
      → ℰ d s r W₀ (δ ↑ᴼ nw) ((Vl •) ⟨ cB ⟩) (Vr ⟨ cR ⟩)
    core {s} cl =
      ℰ-bind₂ᵀ d s p₁ r W₀ {δ₁ = srcI h₂} {δ₂ = δ ↑ᴼ nw}
        (just (cast cB)) (just (cast cR))
        (Typedᴿ-only h nw t {B = C′} tyR) cl
        (λ e″ k≤ → K e″)

  -- the source's link clause at the new name, its tag, and the body
  body : ∀ {N m} (le : m ≤ N) → Link d N Y p₁ w (srcI h) Vl Vr
    → Σ[ t ∈ Entry (suc (ΔL w)) (ΔR w) ]
        ℰ d m r (leftW w t) (δ ↑ᴼ nw)
          ((Vl •) ⟨ ⌈ subst-right-∼ (substᵗ-shift (σL h) B)
                       (subst∼ (inst-SubstEnv∼ (sL h)) c) ⌉ˢ
                     (sealed⁺ ∷ˢ eL h) ⟩) (Vr ⟨ cR ⟩)
  body {m = m} le f =
    t , ℰᵍ-≡ (sym (castSR (substᵗ-shift (σL h) B)
                 (subst∼ (inst-SubstEnv∼ (sL h)) c) (sealed⁺ ∷ˢ eL h)
                 (Vl •)))
          refl (Body.core t cl)
    where
    nl : NewLink w (δr (srcI h ↑ᴵ ⊒-refl w) Y)
    nl = newLink β₁
      (trans (δr-ren (ρL (⊒-refl w)) (ρR (⊒-refl w)) δ Y)
        (cong (renameᵗ (toRenameᵗ id↪ᵗ))
          (proj₁ (proj₂ (proj₂ (rvN h (inj₁ y))))))) nw
    tr = f (⊒-refl w) le nl
    t = proj₁ tr
    hs : extOnlyI (entryᴸ nl)
           (renI wk↪ᵗ id↪ᵗ (srcI h ↑ᴵ ⊒-refl w))
      ≡ srcI (hypInstLink h y β₁ βeq t)
    hs = (cong (extOnlyI _) (cong (_↑ᴼ nw) (↑ᴵ-refl {w = w} (srcI h))))
    cl = ℰ-resp d m p₁ (leftW w t) hs
      (ℰᵍ-≡ (cong _• (renameᵗᵐ-id Vl)) (renameᵗᵐ-id Vr) (proj₂ tr))

-- a left `inst` from a source `∀⊑ᴸ` (X linked to Y), the hypothesis at
-- its body against the whole right cast
instLink : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ D′)
  → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} {Y} (y : Φs ∋ Y rv) (a : NonVar A)
    (z : zero ∈ᵗ A) (p₁ : link Y Φs ⊢ A ⊑ C′) (r : Φt ⊢ B ⊑ D′)
  → CaseAt ((inst c) B≢★) c′ (∀⊑ᴸ y a z p₁) r
instLink {B = B} c B≢★ c′ ih y a z p₁ r d n w {δ} h pC pD vl vr hyp
    with substᵗ (σL h) B ≟Ty ★
instLink {B = B} c B≢★ c′ ih y a z p₁ r d n w {δ} h pC pD vl vr hyp
    | yes eq = ⊥-elim (instB★ a z c B≢★ (σL h) eq)
instLink {B = B} c B≢★ c′ ih y a z p₁ r d n w {δ} h pC pD vl vr hyp
    | no ne =
  allocInst d n r w ne vl
    (λ le → MainIL.body c c′ ih d y p₁ r w h pC pD (proj₁ hyp) le
      (to (link⇔ d n a z p₁ w) (proj₂ hyp)))
