module proof.LR.CaseInstInst where

-- File Charter:
--   * The new names of a left and a right `inst`, sealed on both sides
--     (`toNewP`, `fromNewP`): their tags `α!`, `β!` embed as the
--     unseals `α♭`, `β♭`, and `W ⟨α♯⟩ ⟨α♭⟩ —→ W` on both sides gives
--     back the entry's contents at `★⊑★`; flipped, the projections embed
--     as the seals `α♯`, `β♯`.  (`inst` against `inst` itself is
--     `RightInst.rightInstRow`.)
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
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; wk-onlyᵖ)
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.WorldProps using (⊒-refl)
open import proof.LR.InterpProps using (ℰᵍ-≡; _≈ᴵ_; ≈ᴵ-trans; ℰ-resp; ↑ᴵ-refl;
  ↑ᴵ-resp; ↑ᴼ-resp; extOnlyI-resp; 𝒱-resp; entry-≡)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ)
open import proof.LR.ConvBase using (ℰ-zero; sealedR; sealedL-inv; sealedR-inv)
open import proof.LR.IdentityCast using (toℰ)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-ren; 𝒱-substR; RenI;
  rl≡; rr≡; rleaf; RenI-↑)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; σR; eL; eR;
  srcI; castˢ; CastRel; ★⊑★-at; CastHyp-↑; ℰ-conv)
open import proof.LR.CastCases2 using (castRen; ℰ-both)
open import proof.LR.Case7Body using (δT; δB; δB≈; srcOnly≈; PreB-only;
  Typedᴿ-only)
open import proof.LR.CompatLamOnly using (no₀)
open import proof.LR.TyAppReveal using (entrySealL; peelSealR)
open import proof.LR.CaseLInst using (instB★; onlyOr0; castSR; hypInst;
  allocInst; core★; inner; unseal-at; seal-value)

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
