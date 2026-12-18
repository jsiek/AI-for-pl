module proof.LR.LinkInst where

-- File Charter:
--   * The cast lemma's row `instLink` (option Q, notes/step2-q-check.md,
--     "The new rows: a source ∀⊑ᴸ", `caseInstLink`): a left `inst c`
--     from a source `∀⊑ᴸ` (the left's bound variable linked to an
--     `rvar` Y), against any right cast c′, from the induction
--     hypothesis at the body c against the whole right cast.  Example:
--     left `inst (？X ↦ X!) : ∀X.X→X ∼ ★→★` on `Λ ƛ x`, right
--     `？Y ↦ Y! : Y→Y ∼ ★→★` on `ƛ y`, Y read as the store name β,
--     from `∀X.X→X ⊑ Y→Y` (X linked to Y) to `★→★ ⊑ ★→★`.
--   * As `CaseInstInst.caseInstOnly` (case 4): the left runs `β-ν̅` and
--     allocates α := `★` (`CaseLInst.allocInst`), the right does not
--     move.  The source's link clause is read at α with the link entry
--     `seals α [] [rseal β] (★⊑★)` (`pairEntryOf` of `no₀`'s entry) and
--     its tag is α's tag (fix A+).
--   * `hypInstLink`: the hypotheses under the binder; α has mode `X∼★`,
--     sealed (`sealed⁺`), linked to Y in the source and left-only
--     (entry `seals α [] [] (★⊑★)`) in the target.  The new variable's
--     rows (`LinkInstVar.VarI-extLinkV`): `toP` is `α ♭` against Y's
--     cast `β ♭` (`tagAt`), which undo the link entry's two seals
--     (`CaseInstInst.toNewP`); flipped, `fromP` is `α ♯` against `β ♯`
--     (`projAt`, `fromNewP`); `genTo`/`genFrom` are `id α` against `β ♭`
--     / `β ♯` (`LinkToOnly.genToLink`, `genFromLink`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Maybe using (just)
open import Data.Nat using (suc; _≤′_)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (⌈_⌉ˢ; sealed⁺; _‼ˢ_; flipˢ; renameᵐ⇝; ν̅ᵐ)
  renaming (_∷_ to _∷ˢ_)
open import CastTerms using (Term; Value; _⟨_⟩; _•; renameᵗᵐ)
open import proof.TermRename using (renameᵗᵐ-id; toRenameᵗ-∘′)
open import proof.TypeInTermSubst using (renameᵗ-id; toRename-id-eq)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; wk-onlyᵖ)
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.WorldProps using (⊒-refl; ⊒-trans; onlyW⊒;
  renameEntry-∘)
open import proof.LR.InterpProps using (ℰᵍ-≡; _≈ᴵ_; δl≡; δr≡; leaf≡;
  ≈ᴵ-trans; ℰ-resp; ↑ᴵ-refl; ↑ᴵ-resp; ↑ᴼ-resp; extOnlyI-resp; 𝒱-resp)
open import proof.LR.Expression using (ℰ-bind₂ᵀ)
open import proof.LR.IdentityCast using (toℰ)
open import proof.LR.SubstLemma using (from; 𝒱-ren; 𝒱-substR; RenI; rl≡;
  rr≡; rleaf; RenI-↑)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastSubst using (Agree; agree-ren; agree-flip)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; σR; eL;
  eR; ls; starFree; starFreeR; okR; igR; rvN; var; varF; srcI; castˢ;
  EnvAt; envAt; evE; evC; keepE; keepC; sealE; atE; CastHyp-↑; ren≡★;
  _⟪_⟫; agree-id; CastRel; CastRel-map; toW; fromW; RvAt; rvN-id; ℰ-conv)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case7Body using (δT; δB; δB≈; PreB-only;
  Typedᴿ-only; wkAt)
open import proof.LR.CompatLamOnly using (no₀)
open import proof.LR.CaseLInst using (instB★; castSR; allocInst;
  instEnvAt; instAgree)
open import proof.LR.CaseInstInst using (toNewP; fromNewP)
open import proof.LR.VarILink using (tagAt; projAt)
open import proof.LR.LinkToOnly using (genToLink; genFromLink; link-of;
  linkName)
open import proof.LR.LemmaL using (pairEntryOf; pairEntryOf-ok)
open import proof.LR.LinkInstVar using (VarI-extLinkV; VarI-extLinkFV)
open import proof.LR.CastRows using (CaseAt)

------------------------------------------------------------------------
-- The hypotheses under the `inst` binder, linked in the source
------------------------------------------------------------------------

-- β is the name Y reads as (`linkName`), up to the renaming of a world
-- extension (here `⊒-refl`)
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) {Y} (y : Φs ∋ Y rv)
    (β : TyVar (ΔR w)) (βeq : linkName h y ≡ β)
    (t : Tag (suc (ΔL w)) (ΔR w)) where

  private
    nw = no₀ w

    W₀ : World
    W₀ = onlyW w nw t

    eO : W₀ ⊒ w
    eO = onlyW⊒ w nw t

    rv = rvN h (inj₁ y)

    β₀ : TyVar (storeR w)
    β₀ = proj₁ rv

  -- the source's interpretation of the body: the link clause's, at the
  -- link entry `seals α [] [rseal β] (★⊑★)`
  δIL : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δIL = extOnlyI (＇ zero) (pairEntryOf β (only-ok nw)) (srcI h ↑ᴼ nw)

  private
    -- the `rvar`s under the binder
    rvL : ∀ {Y′} → link Y Φs ∋ Y′ rv ⊎ only Φt ∋ Y′ rv
      → RvAt W₀ (σR h Y′) (δr (δB h nw t) Y′) (CastHyp.νCR h)
    rvL (inj₁ (rv-link y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rvN h (inj₁ y′))
    rvL (inj₂ (rv-only y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rvN h (inj₂ y′))

  -- the hypotheses under the binder, at `onlyW w no₀ t`
  hypInstLink : CastHyp (link Y Φs) (only Φt) d W₀ (δB h nw t) (instᵐ ν)
    ν′
  hypInstLink = record
    { sL = inst-SubstEnv∼ (sL h)
    ; eL = sealed⁺ ∷ˢ eL h
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; ls = leaf δIL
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
        ≡ leaf ((δB h nw t ⟪ leaf δIL ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (ls h Z))

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δB h nw t ↑ᴵ e‴) (suc Z)
      lvt Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (leaf δ Z))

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
            ((δB h nw t ⟪ leaf δIL ⟫) ↑ᴵ e‴) (δB h nw t ↑ᴵ e‴)
            (castˢ (sealE kL)
              (SubstEnv∼.self (atE kL (inst-SubstEnv∼ (sL h))) zero))
            (castˢ (sealE kR) (toW (atE kR (sR h)) Y eq′ t′))
      nT k eq′ t′ =
        CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ ta) V))
          (genToLink d k w‴ ↔-link-here only-here (ρL e‴) (ρR e‴) β
            (only-ok nw) refl refl αeq (sealE kR) (sealE kR ‼ˢ β′)
            (proj₁ ta) refl mX)
        where
        ta = tagAt (sealE kR) (toW (atE kR (sR h)) Y eq′ t′) Tσ mX

      -- `α ♭` against `β ♭`: both seals of the link entry undone
      nTP : ∀ k {u} (eq : X∼★ ≡ u) (tu : VarTo★ u) {v′}
          (eq′ : ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′)
        → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
            (★⊑★ {Φ = only Φt}) w‴
            ((δB h nw t ⟪ leaf δIL ⟫) ↑ᴵ e‴) (δB h nw t ↑ᴵ e‴)
            (castˢ (sealE kL)
              (toW (atE kL (inst-SubstEnv∼ (sL h))) zero eq tu))
            (castˢ (sealE kR) (toW (atE kR (sR h)) Y eq′ t′))
      nTP k refl to★-dynamic eq′ t′ =
        CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ ta) V))
          (toNewP d k w‴ ↔-link-here refl αeq (sealE kL)
            (sealE kL ‼ˢ α) _ refl (keepC kL zero) (sealE kR)
            (sealE kR ‼ˢ β′) (proj₁ ta) refl mX)
        where
        ta = tagAt (sealE kR) (toW (atE kR (sR h)) Y eq′ t′) Tσ mX

      -- the flips: `id α` against the seal `β ♯ ★`, and `α ♯` against it
      nF : ∀ k {v′} (eq′ : flipᵐ ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
        → CastRel d k (X⊑★ (only-here {Φ = Φt}))
            (X⊑Y (↔-link-here {Φ = Φs} {Y = Y})) w‴
            (δB h nw t ↑ᴵ e‴) ((δB h nw t ⟪ leaf δIL ⟫) ↑ᴵ e‴)
            (castˢ (flipˢ (sealE kL))
              (SubstEnv∼.self
                (flip-SubstEnv∼ (atE kL (inst-SubstEnv∼ (sL h)))) zero))
            (castˢ (flipˢ (sealE kR))
              (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′))
      nF k eq′ t′ =
        CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ pa) V))
          (genFromLink d k w‴ only-here ↔-link-here (ρL e‴) (ρR e‴) β
            (only-ok nw) refl refl αeq (flipˢ (sealE kR))
            (flipˢ (sealE kR) ‼ˢ β′) (proj₁ pa) refl mXF)
        where
        pa = projAt (flipˢ (sealE kR))
          (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′) Tσ mXF

      nFP : ∀ k {u} (eq : ★∼X ≡ u) (tu : ★ToVar u) {v′}
          (eq′ : flipᵐ ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
        → CastRel d k (★⊑★ {Φ = only Φt})
            (X⊑Y (↔-link-here {Φ = Φs} {Y = Y})) w‴
            (δB h nw t ↑ᴵ e‴) ((δB h nw t ⟪ leaf δIL ⟫) ↑ᴵ e‴)
            (castˢ (flipˢ (sealE kL))
              (fromW (flip-SubstEnv∼ (atE kL (inst-SubstEnv∼ (sL h))))
                zero eq tu))
            (castˢ (flipˢ (sealE kR))
              (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′))
      nFP k refl from★-dynamic eq′ t′ =
        CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ pa) V))
          (fromNewP d k w‴ ↔-link-here refl αeq (flipˢ (sealE kL))
            (flipˢ (sealE kL) ‼ˢ α) _ refl vF (flipˢ (sealE kR))
            (flipˢ (sealE kR) ‼ˢ β′) (proj₁ pa) refl mXF)
        where
        pa = projAt (flipˢ (sealE kR))
          (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′) Tσ mXF

      var₂ = VarI-extLinkV Y d w‴ lvs lvt aL aR (var h E kL₁ kR₁) nT nTP
        (λ k → λ { refl () })

      varF₂ = VarI-extLinkFV Y d w‴ lvt lvs (agree-flip aL)
        (agree-flip aR) (varF h E kL₁ kR₁) nF nFP (λ k → λ { refl () })

  -- the source's interpretation of the hypotheses is the link clause's
  srcInstLink≈ : δIL ≈ᴵ srcI hypInstLink
  δl≡ srcInstLink≈ X = sym (δl≡ (δB≈ h nw t) X)
  δr≡ srcInstLink≈ Y′ = refl
  leaf≡ srcInstLink≈ X = refl

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

module MainIL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ D′ : Ty Δ′} (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B)
    (c′ : ν′ ⊢ C′ ∼ D′) (ih : CastCase c c′)
    (d : Dir) {Φs Φt : Corr Δ Δ′} {Y} (y : Φs ∋ Y rv)
    (p₁ : link Y Φs ⊢ A ⊑ C′) (r : Φt ⊢ B ⊑ D′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) C′) (preA : PreB w (δr δ) (σR h) D′)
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

  module Body (t : Tag (suc (ΔL w)) (ΔR w)) where

    W₀ = onlyW w nw t
    h₂ = hypInstLink h y β₁ βeq t
    cB = ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)

    RI : RenI (wk-onlyᴿ {Ψ = Φt}) (δ ↑ᴼ nw) (δT h nw t)
    rl≡ RI X = refl
    rr≡ RI Y′ = refl
    rleaf RI X = refl

    -- the target `⇑ B` under `only Φt` is B under Φt
    conv : ∀ {w″} (e″ : w″ ⊒ W₀) {m} w′ (e : w′ ⊒ w″) {V V′}
      → 𝒱 d m (wk-onlyᵖ r) w′ ((δB h nw t ↑ᴵ e″) ↑ᴵ e) V V′
      → 𝒱 d m r w′ (((δ ↑ᴼ nw) ↑ᴵ e″) ↑ᴵ e) V V′
    conv e″ {m} w′ e a =
      from (𝒱-ren d m wk-onlyᴿ r w′ (RenI-↑ (RenI-↑ RI e″) e))
        (from (𝒱-substR d m (renameᵗ-id D′) (renᵖ wk-onlyᴿ r) w′)
          (𝒱-resp d m (wk-onlyᵖ r) w′
            (↑ᴵ-resp (↑ᴵ-resp (δB≈ h nw t) e″) e) a))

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
  body : ∀ {N m} (le : m ≤′ N) → allLink d N Y p₁ w (srcI h) Vl Vr
    → Σ[ t ∈ Tag (suc (ΔL w)) (ΔR w) ]
        ℰ d m r (onlyW w nw t) (δ ↑ᴼ nw)
          ((Vl •) ⟨ ⌈ subst-right-∼ (substᵗ-shift (δl δ) B)
                       (subst∼ (inst-SubstEnv∼ (sL h)) c) ⌉ˢ
                     (sealed⁺ ∷ˢ eL h) ⟩) (Vr ⟨ cR ⟩)
  body {m = m} le f =
    t , ℰᵍ-≡ (sym (castSR (substᵗ-shift (δl δ) B)
                 (subst∼ (inst-SubstEnv∼ (sL h)) c) (sealed⁺ ∷ˢ eL h)
                 (Vl •)))
          refl (Body.core t cl)
    where
    nl : NewLink w (δr (srcI h ↑ᴵ ⊒-refl w) Y)
    nl = newLink β₁
      (cong (renameᵗ (toRenameᵗ id↪ᵗ))
        (proj₁ (proj₂ (proj₂ (rvN h (inj₁ y))))))
      (pairEntryOf β₁ (only-ok nw)) (pairEntryOf-ok β₁ (only-ok nw))
    tr = f (⊒-refl w) le nl
    t = proj₁ tr
    hs : extOnlyI (＇ zero) (entryᴸ nl)
           (transportI wk↪ᵗ id↪ᵗ (srcI h ↑ᴵ ⊒-refl w))
      ≈ᴵ srcI (hypInstLink h y β₁ βeq t)
    hs = ≈ᴵ-trans (extOnlyI-resp (↑ᴼ-resp (↑ᴵ-refl {w = w} (srcI h)) nw))
      (srcInstLink≈ h y β₁ βeq t)
    cl = ℰ-resp d m p₁ (onlyW w nw t) hs
      (toℰ d le p₁ (onlyW w nw t)
        (ℰᵍ-≡ (cong _• (renameᵗᵐ-id Vl)) (renameᵗᵐ-id Vr) (proj₂ tr)))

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
    with substᵗ (δl δ) B ≟Ty ★
instLink {B = B} c B≢★ c′ ih y a z p₁ r d n w {δ} h pC pD vl vr hyp
    | yes eq = ⊥-elim (instB★ a z c B≢★ (δl δ) eq)
instLink {B = B} c B≢★ c′ ih y a z p₁ r d n w {δ} h pC pD vl vr hyp
    | no ne =
  allocInst d n r w ne vl
    (λ le → MainIL.body c c′ ih d y p₁ r w h pC pD (proj₁ hyp) le
      (link-of d n y a z p₁ w (proj₂ hyp)))
