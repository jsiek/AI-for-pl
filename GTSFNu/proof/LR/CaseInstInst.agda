module proof.LR.CaseInstInst where

-- File Charter:
--   * The row `inst` against `inst` of the cast lemma, from a source
--     `∀⊑∀` (`caseInstInst`).  Example: both sides
--     `inst (？X ↦ X!) : ∀X.X→X ∼ ★→★` on `Λ ƛ x`, at
--     `∀X.X→X ⊑ ∀X.X→X` to `★→★ ⊑ ★→★`.
--   * Both sides run `V ⟨ν̅ c⟩ —→ ν:=★. V ⟨c⟩` (`β-ν̅`, pure) and then
--     allocate a pair of names at `★` (`TyAppReveal.νPair`), at the new
--     pair `np₀ w`: the right binds `★`, and α's entry is
--     `seals α [] [rseal β] (★⊑★)` (the paired form of
--     `CompatLamOnly.no₀`).  The tag of α is the source's pair clause's
--     at `np₀ w` (fix A+), which relates `Vl •` to `Vr •`.
--   * The induction hypothesis is at the bodies c against c′ (no opening
--     at `★`), under `hypII`: the bound variables are α and β, of mode
--     `X∼★` on both sides, sealed (`sealed⁺`).  Their tags `α!`, `β!`
--     embed as the unseals `α♭`, `β♭`, and `W ⟨α♯⟩ ⟨α♭⟩ —→ W` on both
--     sides gives back the entry's contents at `★⊑★` (`toNewP`);
--     flipped, the projections embed as the seals `α♯`, `β♯`
--     (`fromNewP`).  The old variables are the hypotheses' own
--     (`CaseGenGen.VarI-extPG`).
--   * The target `⇑ B ⊑ ⇑ B′` under `pair Φt` is `B ⊑ B′` under Φt
--     with the new names dropped (`MainII.Body.conv`, by `𝒱-ren` at
--     `wk-pairᴿ`).
--   * Case 4 against a right cast that moves (`caseInstOnly`): a left
--     `inst` from a source `∀⊑` (X left-only), against any right cast
--     c′.  Example: left `inst (？X ↦ X!) : ∀X.X→X ∼ ★→★` on `Λ ƛ x`,
--     right `id ★ ↦ id ★` on `ƛ y`, from `∀X.X→X ⊑ ★→★` to
--     `★→★ ⊑ ★→★`.  As `proof.LR.CaseLInst`: the left runs `β-ν̅` and
--     allocates the new name (`allocInst`, tagged as the source
--     clause's tag), then the source clause relates `Vl •` to Vr, and
--     the induction hypothesis at the body c (under `hypInst`) against
--     the whole right cast c′ relates the bodies' casts (`MainIO`, the
--     right in the frame `□ ⟨ c′ ⟩`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (zero; suc; _≤′_)
open import Data.Nat.Properties using (≤-pred; n≤1+n; <⇒≤; ≤-trans;
  ≤⇒≤′)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; renameᵐ⇝; SealEnv; Sealed; kept;
  sealed⁺; sealed⁻; _‼ˢ_; flipˢ; tagVar; projVar; ν̅ᶜ_; ν̅ᵐ)
  renaming (_∷_ to _∷ˢ_)
import Coercion as C
open import CastTerms using (Term; Value; _⟨_⟩; _•)
open import Reduction using (_—→_; β-ν̅; bind)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗ-id)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; wk-pairᴿ; renᵖ;
  wk-onlyᵖ)
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.WorldProps using (⊒-refl; ⊒-trans; pairW⊒;
  renameEntry-∘; step1)
open import proof.LR.InterpProps using (ℰᵍ-≡; _≈ᴵ_; ≈ᴵ-trans; ℰ-resp;
  ↑ᴵ-refl; ↑ᴵ-resp; ↑ᴼ-resp; ↑ᴾ-resp; extOnlyI-resp; extPairI-resp;
  𝒱-resp; entry-≡)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ)
open import proof.LR.ConvBase using (ℰ-zero; sealedR; sealedL-inv;
  sealedR-inv)
open import proof.LR.IdentityCast using (toℰ; selfP-id; selfPL-id)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-ren; 𝒱-substR;
  RenI; rl≡; rr≡; rleaf; RenI-↑)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastSubst using (agree-flip)
open import proof.Coercion using (sealok-inst)
open import proof.LR.CastSubst using (ig-inst)
open import proof.LR.CastLemma using (okR; igR; rvN-pair)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; σR; eL;
  eR; starFree; starFreeR; var; varF; srcI; castˢ; EnvAt; evC;
  keepC; sealE; CastRel; ★⊑★-at; CastHyp-↑; ren≡★; ℰ-conv; _⟪_⟫)
open import proof.LR.CastCases2 using (castRen; ℰ-both)
open import proof.LR.Case7Body using (δT; δB; δB≈; srcOnly≈; PreB-only;
  Typedᴿ-only; wkAt; 𝒱→pair)
open import proof.LR.Case7Pair using (δTP; δSP; δBP; δBP≈; srcPair≈;
  PreB-pair; typed•)
open import proof.LR.Case6Var using (PreB-⇑)
open import proof.LR.CaseGenGen using (VarI-extPG)
open import proof.LR.CompatLamOnly using (no₀)
open import proof.LR.TyAppReveal using (νPair; entrySealL; peelSealR)
open import proof.LR.CaseLInst using (instB★; onlyOr0; castSR; hypInst;
  allocInst; core★; inner; unseal-at; seal-value; instEnvAt; instAgree)

------------------------------------------------------------------------
-- The new pair of names at `★`
------------------------------------------------------------------------

-- the right binds `★`; α is sealed by α and β around `★⊑★`
np₀ : (w : World) → NewPair w
np₀ w =
  newPair ★ (proj₁ (proj₂ st)) (proj₁ (proj₂ (proj₂ st)))
    (proj₂ (proj₂ (proj₂ st)))
    (seals zero [] (rseal (toRenameᵗ (ιᴾ (proj₁ (proj₂ st))) zero) ∷ [])
      core★)
    (pair-entry ((λ ()) , (λ ())) refl)
  where
  st = step1 (pre w) (bind ★)

------------------------------------------------------------------------
-- The new names, sealed on both sides
------------------------------------------------------------------------

-- one step on each side to the entry's contents, read at `★⊑★`
stepsStar : ∀ d k w {Δ Δ′} {Φ : Corr Δ Δ′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {β : TyVar (ΔR w)} {Ml W Mr Wr}
  → Ml —→ W → Mr —→ Wr → Value W → Value Wr
  → contents d k w (modeOf d (rseal β ∷ [])) core★ W Wr
  → ℰ d k (★⊑★ {Φ = Φ}) w δ Ml Mr
stepsStar d zero w sl sr vW vWr c₀ = ℰ-zero d ★⊑★ w
stepsStar ≺ (suc j) w {W = W} {Wr = Wr} sl sr vW vWr c₀ =
  ℰ-both ≺ (suc j) ★⊑★ w sl sr (λ {s} s< →
    ℰ-value ≺ s ★⊑★ w vW vWr
      (𝒱-down ≺ (≤-pred s<) (★⊑★ {Φ = []}) w {envI []ᵛ []ᵛ} {W} {Wr}
        c₀))
stepsStar ≻ (suc j) w {Φ = Φ} {δ} {W = W} {Wr = Wr} sl sr vW vWr c₀ =
  ℰ-both ≻ (suc j) ★⊑★ w sl sr (λ {s} s< →
    ℰ-value ≻ s ★⊑★ w vW vWr
      (★⊑★-at ≻ s {Φ₁ = []} {Φ₂ = Φ} w {δ₁ = envI []ᵛ []ᵛ} {δ₂ = δ}
        (𝒱-down ≻ (≤-pred s<) (★⊑★ {Φ = []}) w {envI []ᵛ []ᵛ} {W} {Wr}
          c₀)))

-- related `★` values are the contents of a pair entry around `★⊑★`
toContentsP : ∀ d k w {Δ Δ′} {Φ : Corr Δ Δ′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {β : TyVar (ΔR w)} {V Vr}
  → 𝒱 d k (★⊑★ {Φ = Φ}) w δ V Vr
  → contents d k w (modeOf d (rseal β ∷ [])) core★ V Vr
toContentsP ≺ zero w a = tt
toContentsP ≺ (suc j) w {Φ = Φ} {δ} {V = V} {Vr} a =
  𝒱-down ≺ (n≤1+n j) (★⊑★ {Φ = Φ}) w {δ} {V} {Vr} a
toContentsP ≻ zero w a = tt
toContentsP ≻ (suc j) w {Φ = Φ} {δ} {V = V} {Vr} a =
  ★⊑★-at ≻ j {Φ₁ = Φ} {Φ₂ = []} w {δ₁ = δ} {δ₂ = envI []ᵛ []ᵛ}
    (𝒱-down ≻ (n≤1+n j) (★⊑★ {Φ = Φ}) w {δ} {V} {Vr} a)

-- the tags at the new names, sealed on both sides: unseals, which undo
-- the entry's seals
toNewP : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φs ∋ X₀ ↔ Y₀)
    {α β β′}
  → leaf δs X₀ ≡ seals α [] (rseal β ∷ []) core★
  → toRenameᵗ (ιʷ w) β′ ≡ β
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (xs : Sealed u v)
    (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X♯ → ∀ {Ans}
  → ∀ {μ′ ν′ : Env∼ (storeR w)} (s′ : SealEnv μ′ ν′) {u′ v′}
    (xr : Sealed u′ v′) (eq′ : u′ ≡ X∼★) (νX′ : ν′ ‼ β′ ≡ v′)
  → v′ ≡ X♯ → ∀ {Ans′}
  → CastRel d k (X⊑Y x) (★⊑★ {Φ = Φt}) w δs δt
      (λ V → V ⟨ tagVar {X = α} s xs eq νX (id (＇ α)) Ans ⟩)
      (λ V → V ⟨ tagVar {X = β′} s′ xr eq′ νX′ (id (＇ β′)) Ans′ ⟩)
toNewP d k w x {α} {β} {β′} lq eβ s xs eq νX vX s′ xr eq′ νX′ vX′ vl vr
    a
    with sealedL-inv (entrySealL {α = α} {R = ★}
           {P = sealedR β′ ★
                  (contents d k w (modeOf d (rseal β ∷ [])) core★)}
           (λ q → proj₁ q , peelSealR eβ refl (λ c₀ → c₀) (proj₂ q))
           (entry-≡ d k w lq (from (𝒱-XY d k x w) a)))
toNewP d k w x {α} {β} {β′} lq eβ s xs eq νX vX s′ xr eq′ νX′ vX′ vl vr
    a | W , (μ₀ , m , refl) , q with sealedR-inv q
toNewP d k w x {α} {β} {β′} lq eβ s xs eq νX vX s′ xr eq′ νX′ vX′ vl vr
    a | W , (μ₀ , m , refl) , q | Wr , (μ₁ , m′ , refl) , c₀ =
  stepsStar d k w (unseal-at s xs eq νX vX ⦃ m ⦄ (inner vl))
    (unseal-at s′ xr eq′ νX′ vX′ ⦃ m′ ⦄ (inner vr)) (inner vl) (inner vr)
    c₀

-- the projections at the new names are seals, giving the entry
seal-entryP : ∀ d k (w : World) {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν)
    {X u v} (xs : Sealed u v) (eq : u ≡ ★∼X) (νX : ν ‼ X ≡ v) → v ≡ X♯
  → ∀ {Bns} {μ′ ν′ : Env∼ (storeR w)} (s′ : SealEnv μ′ ν′) {β′ u′ v′}
    (xr : Sealed u′ v′) (eq′ : u′ ≡ ★∼X) (νX′ : ν′ ‼ β′ ≡ v′) → v′ ≡ X♯
  → ∀ {Bns′} {β} → toRenameᵗ (ιʷ w) β′ ≡ β
  → ∀ {V Vr} → contents d k w (modeOf d (rseal β ∷ [])) core★ V Vr
  → entry d k w (seals X [] (rseal β ∷ []) core★)
      (V ⟨ projVar {X = X} s xs eq νX (id (＇ X)) Bns ⟩)
      (Vr ⟨ projVar {X = β′} s′ xr eq′ νX′ (id (＇ β′)) Bns′ ⟩)
seal-entryP d k w s kept refl νX () s′ xr eq′ νX′ vX′ eβ c₀
seal-entryP d k w s sealed⁺ () νX vX s′ xr eq′ νX′ vX′ eβ c₀
seal-entryP d k w s sealed⁻ refl νX refl s′ kept refl νX′ () eβ c₀
seal-entryP d k w s sealed⁻ refl νX refl s′ sealed⁺ () νX′ vX′ eβ c₀
seal-entryP d k w s sealed⁻ refl νX refl s′ sealed⁻ refl νX′ refl eβ c₀ =
  (refl , refl) , (eβ , refl) , c₀

-- the projections at the new names, sealed on both sides
fromNewP : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φt ∋ X₀ ↔ Y₀)
    {α β β′}
  → leaf δt X₀ ≡ seals α [] (rseal β ∷ []) core★
  → toRenameᵗ (ιʷ w) β′ ≡ β
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (xs : Sealed u v)
    (eq : u ≡ ★∼X) (νX : ν ‼ α ≡ v) → v ≡ X♯ → ∀ {Bns}
  → ∀ {μ′ ν′ : Env∼ (storeR w)} (s′ : SealEnv μ′ ν′) {u′ v′}
    (xr : Sealed u′ v′) (eq′ : u′ ≡ ★∼X) (νX′ : ν′ ‼ β′ ≡ v′)
  → v′ ≡ X♯ → ∀ {Bns′}
  → CastRel d k (★⊑★ {Φ = Φs}) (X⊑Y x) w δs δt
      (λ V → V ⟨ projVar {X = α} s xs eq νX (id (＇ α)) Bns ⟩)
      (λ V → V ⟨ projVar {X = β′} s′ xr eq′ νX′ (id (＇ β′)) Bns′ ⟩)
fromNewP d k w {δs = δs} x lq eβ s xs eq νX vX s′ xr eq′ νX′ vX′ vl vr
    a =
  ℰ-value d k (X⊑Y x) w (seal-value s xs eq νX vX vl)
    (seal-value s′ xr eq′ νX′ vX′ vr)
    (to (𝒱-XY d k x w) (entry-≡ d k w (sym lq)
      (seal-entryP d k w s xs eq νX vX s′ xr eq′ νX′ vX′ eβ
        (toContentsP d k w {δ = δs} a))))

------------------------------------------------------------------------
-- The hypotheses under the two `inst` binders
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (t : Tag (suc (ΔL w)) (ΔRᴺ (np₀ w)))
  where

  private
    np = np₀ w

    W₀ : World
    W₀ = pairW w np t

  hypII : CastHyp (pair Φs) (pair Φt) d W₀ (δBP h np t) (instᵐ ν)
    (instᵐ ν′)
  hypII = record
    { sL = inst-SubstEnv∼ (sL h)
    ; eL = sealed⁺ ∷ˢ eL h
    ; σR = extsᵗ (σR h)
    ; sR = inst-SubstEnv∼ (sR h)
    ; eR = sealed⁺ ∷ˢ eR h
    ; ls = leaf (δSP h np t)
    ; starFree = λ
        { zero ne ()
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = λ
        { zero ne ()
        ; (suc Y) ne eq → starFreeR h Y ne (ren≡★ suc eq) }
    ; okR = sealok-inst (okR h)
    ; igR = ig-inst (igR h)
    ; rvN = λ { (inj₁ (rv-pair y)) → rvN-pair h np t X♯ (inj₁ y)
              ; (inj₂ (rv-pair y)) → rvN-pair h np t X♯ (inj₂ y) }
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ W₀)
        (kL : EnvAt (ρL e‴) (instᵐ (CastHyp.νL h)) (ν̅ᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (instᵐ (CastHyp.νR h)) (ν̅ᵐ (CastHyp.νCR h)))
      where

      E : w‴ ⊒ w
      E = ⊒-trans e‴ (pairW⊒ w np t)

      kL₁ = instEnvAt (ρL E) (wkAt (ρL e‴)) kL
      kR₁ = instEnvAt (ρS E) (wkAt (ρS e‴)) kR
      aL = instAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)
      aR = instAgree (ρS E) (wkAt (ρS e‴)) kR (sR h)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
        ≡ leaf ((δBP h np t ⟪ leaf (δSP h np t) ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np)
        (CastHyp.ls h Z))

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δBP h np t ↑ᴵ e‴) (suc Z)
      lvt Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) (leaf δ Z))

      -- the new names in w‴
      α = toRenameᵗ (ρL e‴) zero
      β′ = toRenameᵗ (ρS e‴) zero

      eα : toRenameᵗ (ιʷ w‴) β′ ≡ renameVar (ρR e‴) (βᴺ np)
      eα = sym (coh e‴ zero)

      vF : flipᵐ (evC kL) ‼ α ≡ X♯
      vF = trans (flipᵐ-‼ (evC kL) α) (cong flipVar∼ (keepC kL zero))

      vF′ : flipᵐ (evC kR) ‼ β′ ≡ X♯
      vF′ = trans (flipᵐ-‼ (evC kR) β′) (cong flipVar∼ (keepC kR zero))

      var₂ = VarI-extPG d w‴ lvs lvt aL aR (var h E kL₁ kR₁)
        (λ k → selfP-id d k ↔-here ↔-here w‴ refl)
        (λ k → selfPL-id d k ↔-here ↔-here w‴ refl)
        (λ k → λ { refl to★-dynamic refl to★-dynamic →
          toNewP d k w‴ ↔-here refl eα (sealE kL) (sealE kL ‼ˢ α) _ refl
            (keepC kL zero) (sealE kR) (sealE kR ‼ˢ β′) _ refl
            (keepC kR zero) })
        (λ k → λ { refl () eq′ t′ })

      varF₂ = VarI-extPG d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)
        (λ k → selfP-id d k ↔-here ↔-here w‴ refl)
        (λ k → selfPL-id d k ↔-here ↔-here w‴ refl)
        (λ k → λ { refl () eq′ t′ })
        (λ k → λ { refl from★-dynamic refl from★-dynamic →
          fromNewP d k w‴ ↔-here refl eα (flipˢ (sealE kL))
            (flipˢ (sealE kL) ‼ˢ α) _ refl vF (flipˢ (sealE kR))
            (flipˢ (sealE kR) ‼ˢ β′) _ refl vF′ })

------------------------------------------------------------------------
-- The allocations
------------------------------------------------------------------------

-- `β-ν̅` on both sides, then both allocate the new pair `np₀ w`
allocII : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {C C′} (r : Φ ⊢ C ⊑ C′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {μ : Env∼ (ΔL w)} {Al : Ty (suc (ΔL w))} {Bl : Ty (ΔL w)}
    {c₁ : ν̅ᵐ μ ⊢ Al ⇝ ⇑ᵗ Bl} {Anv : NonVar Al} {zA : zero ∈ᵗ Al}
    (ne : Bl ≢ ★)
    {μ′ : Env∼ (storeR w)} {Ar′ : Ty (suc (storeR w))}
    {Br : Ty (storeR w)} {c₂ : ν̅ᵐ μ′ ⊢ Ar′ ⇝ ⇑ᵗ Br} {Anv′ : NonVar Ar′}
    {zA′ : zero ∈ᵗ Ar′} (ne′ : Br ≢ ★) {Vl Vr}
  → Value Vl → Value Vr
  → (∀ {m} → m ≤′ n → Σ[ t ∈ Tag (suc (ΔL w)) (ΔRᴺ (np₀ w)) ]
       ℰ d m r (pairW w (np₀ w) t) (δ ↑ᴾ np₀ w) ((Vl •) ⟨ c₁ ⟩)
         ((Vr •) ⟨ c₂ ⟩))
  → ℰ d n r w δ (Vl ⟨ (ν̅ᶜ_ ⦃ Anv ⦄ ⦃ zA ⦄ c₁) ne ⟩)
      (Vr ⟨ (ν̅ᶜ_ ⦃ Anv′ ⦄ ⦃ zA′ ⦄ c₂) ne′ ⟩)
allocII d n r w {Anv = Anv} {zA} ne {Anv′ = Anv′} {zA′} ne′ vl vr f =
  ℰ-both d n r w (β-ν̅ ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ vl ne)
    (β-ν̅ ⦃ Anv = Anv′ ⦄ ⦃ z∈A = zA′ ⦄ vr ne′)
    (λ { {zero} s< → ℰ-zero d r w
       ; {suc m} s< →
           νPair d m r w (np₀ w)
             (proj₁ (f (≤⇒≤′ (≤-trans (n≤1+n m) (<⇒≤ s<))))) vl vr
             (proj₂ (f (≤⇒≤′ (≤-trans (n≤1+n m) (<⇒≤ s<))))) })

------------------------------------------------------------------------
-- `inst` against `inst`
------------------------------------------------------------------------

module MainII {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {A′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (c′ : instᵐ ν′ ⊢ A′ ∼ ⇑ᵗ B′)
    (ih : CastCase c c′) (d : Dir) {Φs Φt : Corr Δ Δ′}
    (p₁ : pair Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ A′)) (preA : PreB w (δr δ) (σR h) B′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vr : Value Vr)
    (tyR : Typedᴿ w (substᵗ (δr δ) (`∀ A′)) Vr)
  where

  np = np₀ w

  module Body (t : Tag (suc (ΔL w)) (ΔRᴺ np)) where

    W₀ = pairW w np t
    h₂ = hypII h t
    cB = ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)
    cR = ⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂)

    RI : RenI (wk-pairᴿ {Ψ = Φt}) (δ ↑ᴾ np) (δTP h np t)
    rl≡ RI X = refl
    rr≡ RI Y = refl
    rleaf RI X = refl

    -- the target `⇑ B ⊑ ⇑ B′` under `pair Φt` is `B ⊑ B′` under Φt
    conv : ∀ {w″} (e″ : w″ ⊒ W₀) {m} w′ (e : w′ ⊒ w″) {V V′}
      → 𝒱 d m (renᵖ wk-pairᴿ r) w′ ((δBP h np t ↑ᴵ e″) ↑ᴵ e) V V′
      → 𝒱 d m r w′ (((δ ↑ᴾ np) ↑ᴵ e″) ↑ᴵ e) V V′
    conv e″ {m} w′ e a =
      from (𝒱-ren d m wk-pairᴿ r w′ (RenI-↑ (RenI-↑ RI e″) e))
        (𝒱-resp d m (renᵖ wk-pairᴿ r) w′
          (↑ᴵ-resp (↑ᴵ-resp (δBP≈ h np t) e″) e) a)

    K : ∀ {w″} (e″ : w″ ⊒ W₀) {k} {Ql Qr} → Value Ql → Value Qr
      → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) A′) Qr
      → ℰ d k r w″ ((δ ↑ᴾ np) ↑ᴵ e″) (Ql ⟨ renameᵐ⇝ (ρL e″) cB ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) cR ⟩)
    K {w″} e″ {k} {Ql} {Qr} ql qr q tq =
      ℰ-conv d k (renᵖ wk-pairᴿ r) r w″ (conv e″)
        (ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
          (sym (castRen (ρS e″) (sR h₂) (eR h₂) c′ Qr))
          (ih d k p₁ (renᵖ wk-pairᴿ r) w″ (CastHyp-↑ h₂ e″)
            (PreB-↑ (PreB-pair h np t preC) e″)
            (PreB-↑ (PreB-⇑ np t preA) e″) ql qr (tq , q)))

    core : ∀ {s} → ℰ d s p₁ W₀ (srcI h₂) (Vl •) (Vr •)
      → ℰ d s r W₀ (δ ↑ᴾ np) ((Vl •) ⟨ cB ⟩) ((Vr •) ⟨ cR ⟩)
    core {s} cl =
      ℰ-bind₂ᵀ d s p₁ r W₀ {δ₁ = srcI h₂} {δ₂ = δ ↑ᴾ np}
        (just (cast cB)) (just (cast cR)) (typed• h np t preC vr tyR) cl
        (λ e″ k≤ → K e″)

  -- the source's pair clause at the new names, its tag, and the bodies
  body : ∀ {N m} (le : m ≤′ N) → allPair d N p₁ w (srcI h) Vl Vr
    → Σ[ t ∈ Tag (suc (ΔL w)) (ΔRᴺ np) ]
        ℰ d m r (pairW w np t) (δ ↑ᴾ np)
          ((Vl •) ⟨ ⌈ subst-right-∼ (substᵗ-shift (δl δ) B)
                       (subst∼ (inst-SubstEnv∼ (sL h)) c) ⌉ˢ
                     (sealed⁺ ∷ˢ eL h) ⟩)
          ((Vr •) ⟨ ⌈ subst-right-∼ (substᵗ-shift (σR h) B′)
                       (subst∼ (inst-SubstEnv∼ (sR h)) c′) ⌉ˢ
                     (sealed⁺ ∷ˢ eR h) ⟩)
  body {m = m} le f =
    t , ℰᵍ-≡ (sym (castSR (substᵗ-shift (δl δ) B)
                 (subst∼ (inst-SubstEnv∼ (sL h)) c) (sealed⁺ ∷ˢ eL h)
                 (Vl •)))
          (sym (castSR (substᵗ-shift (σR h) B′)
                 (subst∼ (inst-SubstEnv∼ (sR h)) c′) (sealed⁺ ∷ˢ eR h)
                 (Vr •)))
          (Body.core t cl)
    where
    tr = f (⊒-refl w) le np
    t = proj₁ tr
    hs : extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np)
           ((srcI h ↑ᴵ ⊒-refl w) ↑ᴾ np)
      ≈ᴵ srcI (hypII h t)
    hs = ≈ᴵ-trans (extPairI-resp (↑ᴾ-resp (↑ᴵ-refl {w = w} (srcI h)) np))
      (srcPair≈ h np t)
    cl = ℰ-resp d m p₁ (pairW w np t) hs
      (toℰ d le p₁ (pairW w np t)
        (ℰᵍ-≡ (cong _• (renameᵗᵐ-id Vl)) (cong _• (renameᵗᵐ-id Vr))
          (proj₂ tr)))

-- `inst` against `inst` at a source `∀⊑∀`: the hypothesis at the bodies
caseInstInst : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {A′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    ⦃ Anv′ : NonVar A′ ⦄ ⦃ zA′ : zero ∈ᵗ A′ ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★)
    (c′ : instᵐ ν′ ⊢ A′ ∼ ⇑ᵗ B′) (B′≢★ : B′ ≢ ★)
  → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} (p₁ : pair Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′)
  → ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (`∀ A′) → PreB w (δr δ) (σR h) B′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) ((inst c) B≢★)) Vl)
      (castˢ (eR h) (subst∼ (sR h) ((inst c′) B′≢★)) Vr)
caseInstInst {B = B} {B′ = B′} c B≢★ c′ B′≢★ ih p₁ r d n w {δ} h pC pA vl
    vr hyp
    with substᵗ (δl δ) B ≟Ty ★ | substᵗ (σR h) B′ ≟Ty ★
caseInstInst {B = B} {B′ = B′} ⦃ Anv ⦄ ⦃ zA ⦄ c B≢★ c′ B′≢★ ih p₁ r d n w
    {δ} h pC pA vl vr hyp | yes eq | _ =
  ⊥-elim (instB★ Anv zA c B≢★ (δl δ) eq)
caseInstInst {B = B} {B′ = B′} ⦃ Anv′ = Anv′ ⦄ ⦃ zA′ = zA′ ⦄ c B≢★ c′ B′≢★
    ih p₁ r d n w {δ} h pC pA vl vr hyp | no ne | yes eq′ =
  ⊥-elim (instB★ Anv′ zA′ c′ B′≢★ (σR h) eq′)
caseInstInst {B = B} {B′ = B′} c B≢★ c′ B′≢★ ih p₁ r d n w {δ} h pC pA vl
    vr hyp | no ne | no ne′ =
  allocII d n r w ne ne′ vl vr
    (λ le → MainII.body c c′ ih d p₁ r w h pC pA vr (proj₁ hyp) le
      (𝒱→pair d n p₁ w (proj₂ hyp)))

------------------------------------------------------------------------
-- Case 4 against a right cast
------------------------------------------------------------------------

module MainIO {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ D′ : Ty Δ′} (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B)
    (c′ : ν′ ⊢ C′ ∼ D′) (ih : CastCase c c′)
    (d : Dir) {Φs Φt : Corr Δ Δ′} (p₁ : only Φs ⊢ A ⊑ C′)
    (r : Φt ⊢ B ⊑ D′) (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (δr δ) (σR h) C′)
    (preA : PreB w (δr δ) (σR h) D′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)}
    (tyR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  nw = no₀ w

  cR = ⌈ subst∼ (sR h) c′ ⌉ˢ (eR h)

  module Body (t : Tag (suc (ΔL w)) (ΔR w)) where

    W₀ = onlyW w nw t
    h₂ = hypInst h t
    cB = ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)

    RI : RenI (wk-onlyᴿ {Ψ = Φt}) (δ ↑ᴼ nw) (δT h nw t)
    rl≡ RI X = refl
    rr≡ RI Y = refl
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

  -- the source clause at the new name, its tag, and the body
  body : ∀ {N m} (le : m ≤′ N) → allOnly d N p₁ w (srcI h) Vl Vr
    → Σ[ t ∈ Tag (suc (ΔL w)) (ΔR w) ]
        ℰ d m r (onlyW w nw t) (δ ↑ᴼ nw)
          ((Vl •) ⟨ ⌈ subst-right-∼ (substᵗ-shift (δl δ) B)
                       (subst∼ (inst-SubstEnv∼ (sL h)) c) ⌉ˢ
                     (C.sealed⁺ ∷ˢ eL h) ⟩) (Vr ⟨ cR ⟩)
  body {m = m} le f =
    t , ℰᵍ-≡ (sym (castSR (substᵗ-shift (δl δ) B)
                 (subst∼ (inst-SubstEnv∼ (sL h)) c) (C.sealed⁺ ∷ˢ eL h)
                 (Vl •)))
          refl (Body.core t cl)
    where
    tr = f (⊒-refl w) le nw
    t = proj₁ tr
    hs : extOnlyI (＇ zero) (entryᴼ nw) ((srcI h ↑ᴵ ⊒-refl w) ↑ᴼ nw)
      ≈ᴵ srcI (hypInst h t)
    hs = ≈ᴵ-trans (extOnlyI-resp (↑ᴼ-resp (↑ᴵ-refl {w = w} (srcI h)) nw))
      (srcOnly≈ h nw t)
    cl = ℰ-resp d m p₁ (onlyW w nw t) hs
      (toℰ d le p₁ (onlyW w nw t)
        (ℰᵍ-≡ (cong _• (renameᵗᵐ-id Vl)) (renameᵗᵐ-id Vr) (proj₂ tr)))

-- case 4 against a right cast that moves: a left `inst` from a source
-- `∀⊑` (X left-only), the hypothesis at its body against the whole
-- right cast
caseInstOnly : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ D′)
  → CastCase c c′
  → ∀ d n {Φs Φt : Corr Δ Δ′} (a : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ C′) (r : Φt ⊢ B ⊑ D′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) D′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ a z p₁) w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) ((inst c) B≢★)) Vl)
      (castˢ (eR h) (subst∼ (sR h) c′) Vr)
caseInstOnly {B = B} c B≢★ c′ ih d n a z p₁ r w {δ} h pC pD vl vr hyp
    with substᵗ (δl δ) B ≟Ty ★
caseInstOnly {B = B} c B≢★ c′ ih d n a z p₁ r w {δ} h pC pD vl vr hyp
    | yes eq = ⊥-elim (instB★ a z c B≢★ (δl δ) eq)
caseInstOnly {B = B} c B≢★ c′ ih d n a z p₁ r w {δ} h pC pD vl vr hyp
    | no ne with onlyOr0 d n a z p₁ w (proj₂ hyp)
caseInstOnly {B = B} c B≢★ c′ ih d n a z p₁ r w {δ} h pC pD vl vr hyp
    | no ne | inj₁ f =
  allocInst d n r w ne vl
    (λ le → MainIO.body c c′ ih d p₁ r w h pC pD (proj₁ hyp) le f)
caseInstOnly {B = B} c B≢★ c′ ih d n a z p₁ r w {δ} h pC pD vl vr hyp
    | no ne | inj₂ refl = ℰ-zero d r w
