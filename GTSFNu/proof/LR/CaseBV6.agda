module proof.LR.CaseBV6 where

-- File Charter:
--   * The value-level case 6 (`proof.LR.CaseBClose`, `V6`;
--     notes/outer-replay.md, Section 2): the right instantiated a value V
--     at α′ := ★ and ran the revealed instantiation to P; a left value
--     related to V at q (right type `∀ C′) is related to P at
--     `closeQ q`.
--   * The pair case (`Pair`): case 6's replay core at each clause of the
--     closed source (the hypothesis's pair clause at the clause's
--     descriptor sealed at α′, the reveal of α′ as `★`, the reading of X
--     paired at `★` as left-only), carried to the clause's world by
--     `ℰ-replay≻ᵛ`, `ℰ-replay≺ᵛ`.  In `≺` the replay is at the clause's
--     stage with the clause's leaf bound; in `≻` at K₀ + n′, bound one
--     above, read back by `lowOnly`.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n; _≤′_;
  ≤′-refl)
open import Data.Nat.Properties using (≤-refl; n≤1+n; ≤⇒≤′; ≤′⇒≤; ≤-trans;
  +-monoʳ-≤)
open import Data.Unit using (tt)
open import Data.Maybe using (just; nothing)
open import Data.Product using (proj₁; proj₂; _,_)
open import Data.List using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; renameᵗᵐ; ⇑ᵗᵐ; _⦂∀_[_])
open import Reduction using (StoreChanges; bind; applyBody)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_; embedᶜˢ)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import Coercion using (〖_,_↑_〗♯)
open import proof.TypeInTermSubst using (toRename-id-eq)
open import proof.LR.WorldProps using (renameTy-id; ⊒-trans; ∘↪-idʳ;
  ⊒-refl; renameDesc-id; map-renameVar-id; map-renameWrap-id;
  ∘↪-idˡ; Grows-id; stepExt)
open import proof.LR.InterpProps using (_≈ˡ_; _≈ᴵ_; δl≡; δr≡; leaf≈;
  ≈ˡ-refl; ≈ˡ-sym; ≈ᴵ-refl; ≈ᴵ-sym; ≈ᴵ-trans; ↑ᴵ-trans; ↑ᴵ-resp;
  extPairI-resp; exts-cong; ℰᵍ-≡; ℰᵍ-map; 𝒱≤-resp; 𝒱-resp; ℰ-resp;
  transportI-id)
open import proof.LR.Expression using (ℰ-bind₂; MFrame; mplug;
  renameMFrame)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extOnlyI;
  GoodI-extPairI; onlyLeafS-good; leafBelowS-good; 𝒱≤-cast)
open import proof.LR.SubstLemma using (SubI; sl≡; sr≡; sonly; spair;
  SubI-↑; 𝒱-subst; 𝒱-XY; 𝒱-X★; to; ℰᵍ-map⁺)
open import proof.LR.PrecisionSubst using (substᵖ)
open import proof.LR.ConvLemma using (PreB; pre≡; PreB-↑; _↑ˢ_; ∀-inj;
  PreB-body; annot; ιT; PreS; PreS-↑; _,ᵖ_; PreB-ext; open0; ⟨rev⟩-ren;
  revM-↑; new-bind; bind-Σ; embed-bind)
open import proof.LR.ConvSyntax using (sealₛ)
open import proof.LR.ConvRight using (FreshR; FreshR-↑; FreshIR; SealR;
  r-pair; RConvI; RConvI-↑; RConvI-newR; revR; rcR-↑; module SealNewR;
  worldR; extR)
import proof.LR.ConvRight as CR
open import proof.LR.ConvClose using (PreB-map; oracle-all; oracleR-all;
  leafFreshR★)
open import proof.LR.ConvMain using (allOnly-from)
open import proof.LR.Replay using (replay-⊒; replayW; replayPre;
  grows-unique; release-coh; ℰ-replay≻ᵛ; ℰ-replay≺ᵛ)
open import proof.LR.CastLemma using (arrW; arrE; pairStarˢ; pairStarᵖ;
  ℰ-down; 𝒱-at; only→𝒱; lowOnly; r≻)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.Case6 using (FreshR-resp; leafRev; leafCon;
  SealR-tgt; upRefl; ≈ˡ-≡; rightStar; allPair-of)
open import proof.LR.CaseBClose using (Ir; closeQ; vst; nonVarL; V6; vstB)
open import proof.LR.CaseBUnwrap using (ℰᵘ; ℰᵘ-anti-≺; ℰᵘ-anti-≻;
  antiR₁⁺ᵘ; ℰᵘ-runR; module ReplayU)
import Data.Empty
open import Data.Sum using (inj₁; inj₂)
open import CastTerms using (Inert; fun; all; _《_》)
open import Coercion using (_⊢_⇝_; _↦_; ∀ᶜ_; ⌈_⌉; ↑⇝_; renameᵐ⇝;
  subst⇝; SubstEnv⇝; subst-right-⇝; close-inst⇝; close-inst-env⇝)
open import proof.Coercion using (⌈⌉-subst-right)
open import Reduction using (β-inst; ↠-refl; _—→[_]_)
open import proof.Reduction.Determinism using (det-value-run;
  det-value-↠; value-run-stops)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗ-id)
open import proof.LR.Expression using (Typedᴿ-mono)
open import proof.LR.FrameProps using (frame-steps)
open import proof.LR.InterpProps using (extOnlyI-resp; Typedᴿ-≡)
open import proof.LR.Monotone using (onlyLeafS-≈; 𝒱-down)
open import proof.LR.ConvMain using (𝒱-∀⊑∀)
open import proof.LR.SubstLemma using (from)
open import proof.LR.ConvRight using (tagsR; okBindR)
open import proof.LR.ConvLemma using (stᴬ)
open import proof.LR.Case6 using (PreB-σ)
open import proof.LR.Steps using (none; more)
open import proof.LR.Positions using (∈→at; at→∈; pair←)
import Reduction as R

bind★ : ∀ {Θ} → StoreChanges Θ (suc Θ)
bind★ = bind ★ R.∷ R.[]

-- an opened body that has its variable and is not a variable is not `★`
open★ : ∀ {Δ} {C : Ty (suc Δ)} → NonVar C → zero ∈ᵗ C → C [ ★ ]ᵗ ≢ ★
open★ {C = ＇ X} () z
open★ {C = ‵ ι} nv ()
open★ {C = ★} nv ()
open★ {C = A ⇒ B} nv z ()
open★ {C = `∀ A} nv z ()

------------------------------------------------------------------------
-- The pair case
------------------------------------------------------------------------

module Pair (d : Dir) {Δ Δ′} {Φ : Corr Δ Δ′} {C₀ : Ty (suc Δ)}
    {C′ : Ty (suc Δ′)} (q′ : pair Φ ⊢ C₀ ⊑ C′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (σ : Δ′ ⇒ˢ storeR w)
    (g : GoodI δ) (fR : ∀ {Z Y} → Φ ∋ Z ↔ Y → FreshR d w (leaf δ Z) (σ Y))
    (preC : PreB w (δr δ) σ (`∀ C′))
    {Q : Term (ΔL w)} {V : Term (storeR w)}
    {K₀ Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {P : Term Θ₂}
    (run : Ir V (substᵗ (extsᵗ σ) C′) —→^ K₀ [ χs₀ ] P) (vP : Value P)
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
    (st : Steps (pre (worldR w ★)) χs₀ p₂ ρ₂)
    {N : ℕ} (hyp : 𝒱 d N (∀⊑∀ q′) w δ Q V)
  where

  A₀ : Ty (suc (storeR w))
  A₀ = substᵗ (extsᵗ σ) C′

  w₁ : World
  w₁ = worldR w ★

  e₁ : w₁ ⊒ w
  e₁ = extR w ★

  a : World
  a = arrW w₁ st

  δa : Interp Δ Δ′ (ΔL a) (ΔR a)
  δa = (δ ↑ᴵ e₁) ↑ᴵ arrE w₁ st

  -- the closed body: X paired at `★` read as left-only
  q₂ : only Φ ⊢ C₀ ⊑ C′ [ ★ ]ᵗ
  q₂ = pairStarᵖ q′

  module AtClause {w′} (e : w′ ⊒ a) {b s} (le₀ : suc b ≤′ N)
      (s≤ : s ≤ suc b) (c : SDesc (ΔL w′) (ΔR w′)) (oc : OnlyS c) where

    X₁ : w′ ⊒ w₁
    X₁ = ⊒-trans e (arrE w₁ st)

    wR : World
    wR = replayW w′ (replayPre X₁) (ΣR w₁)

    T : Ty (ΔL w′)
    T = leftTyS c

    E₀ : wR ⊒ w
    E₀ = ⊒-trans (replay-⊒ X₁) e₁

    δ₀ : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δ₀ = δa ↑ᴵ e

    g₀ : GoodI δ₀
    g₀ = GoodI-↑ {δ = δa}
      (GoodI-↑ {δ = δ ↑ᴵ e₁} (GoodI-↑ {δ = δ} g e₁) (arrE w₁ st)) e

    D₀ : δ₀ ≈ᴵ δ ↑ᴵ E₀
    D₀ = ≈ᴵ-trans (↑ᴵ-trans (δ ↑ᴵ e₁) e (arrE w₁ st))
      (↑ᴵ-trans δ (replay-⊒ X₁) e₁)

    -- the goal's interpretation, its new leaf bounded by suc b
    δ₃ : Interp (suc Δ) Δ′ (ΔL w′) (ΔR w′)
    δ₃ = extOnlyI T (sem (onlyLeafS d (≤′-refl {suc b}) c)) δ₀

    Il : Term (ΔL w′)
    Il = renameᵗᵐ (ρL e) Q ⦂∀ substᵗ (extsᵗ (δl δ₀)) C₀ [ T ]

    -- α′ in the scope
    α″ : TyVar (ΔR wR)
    α″ = toRenameᵗ (ιʷ wR) zero

    cP : SDesc (ΔL wR) (ΔR wR)
    cP = sdesc (SDesc.sealsL c) (rseal α″ ∷ SDesc.sealsR c) (SDesc.core c)

    δP : Interp (suc Δ) (suc Δ′) (ΔL wR) (ΔR wR)
    δP = extPairI T (ιT wR (＇ zero)) (sem (leafBelowS d le₀ cP)) δ₀

    δQ : Interp (suc Δ) (suc Δ′) (ΔL wR) (ΔR wR)
    δQ = extPairI T ★ (sem (onlyLeafS d (≤′-refl {suc b}) c)) δ₀

    Ir₀ : Term (storeR wR)
    Ir₀ = ⇑ᵗᵐ V ⦂∀ (bind ★ ▷ᵇ A₀) [ ＇ zero ]

    revα : MFrame (storeR wR)
    revα = just (cast 〖 zero , ★ ↑ A₀ 〗♯)

    RevealK : Set
    RevealK = ∀ {w₂} (e₂ : w₂ ⊒ wR) {k} → k ≤ suc b → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k q′ w₂ (δP ↑ᴵ e₂) Ql Qr
      → ℰ d k q′ w₂ (δQ ↑ᴵ e₂) Ql (mplug (renameMFrame (ρS e₂) revα) Qr)

    ρE₀ : ρL E₀ ≡ ρL e
    ρE₀ = trans (∘↪-idʳ _) (∘↪-idʳ (ρL e))

    ρSE₀ : ρS E₀ ≡ wk↪ᵗ
    ρSE₀ = trans (∘↪-idˡ _) (embed-bind ★)

    -- the hypothesis's clause at wR, at stage suc b, brought down to s
    clauseP : ℰ d s q′ wR δP Il Ir₀
    clauseP =
      ℰ-down d s≤ q′ wR
        (GoodI-extPairI {T = T} {T′ = ιT wR (＇ zero)} {δ = δ₀}
          (leafBelowS-good d le₀ cP) g₀)
        (ℰᵍ-≡ eqL eqR
          (ℰᵍ-map d (suc b) wR
            (λ le′ w″ e′ V′ V″ x →
              𝒱≤-cast d (≤′-trans le′ le₀) le′ q′ w″
                (𝒱≤-resp d (≤′-trans le′ le₀) q′ w″ (↑ᴵ-resp eqv e′) x))
            (allPair-of d N q′ w hyp E₀ le₀ cP (proj₁ oc) (＇ zero)
              refl B₀ (PreB-body C′ (PreB-↑ preC E₀)))))
      where
      B₀ = substᵗ (extsᵗ (σ ↑ˢ E₀)) C′

      eqv : extPairI T (ιT wR (＇ zero)) (sem (leafBelowS d le₀ cP))
          (δ ↑ᴵ E₀) ≈ᴵ δP
      eqv = extPairI-resp ≈ˡ-refl (≈ᴵ-sym D₀)

      eqL : renameᵗᵐ (ρL E₀) Q ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ E₀))) C₀ [ T ]
        ≡ Il
      eqL = cong₂ (λ M X → M ⦂∀ X [ T ]) (cong (λ r → renameᵗᵐ r Q) ρE₀)
        (substᵗ-cong C₀ (exts-cong (λ X → sym (δl≡ D₀ X))))

      pw : ∀ Y → (σ ↑ˢ E₀) Y
        ≡ renameᵗ (toRenameᵗ (embedᶜˢ bind★)) (σ Y)
      pw Y = renameᵗ-cong (σ Y)
        (λ X → trans (toRenameᵗ-∘ id↪ᵗ (embedᶜˢ bind★) X)
          (toRename-id-eq _))

      eqR : renameᵗᵐ (ρS E₀) V ⦂∀ B₀ [ ＇ zero ] ≡ Ir₀
      eqR = cong₂ (λ M C → M ⦂∀ C [ ＇ zero ])
        (cong (λ r → renameᵗᵐ r V) ρSE₀)
        (trans (substᵗ-cong C′ (exts-cong pw)) (annot ★ σ C′))

    -- X paired at right type `★` read as X left-only, at the same leaf
    subI : SubI (pairStarˢ {Ψ = Φ}) d (suc s) wR δQ δ₃
    sl≡ subI zero = refl
    sl≡ subI (suc X) = refl
    sr≡ subI zero = refl
    sr≡ subI (suc Y) = refl
    sonly subI (only-pair x) e″ {k} pos lt = 𝒱-X★ d k (only-only x) _
    spair subI ↔-here e″ {k} lt = 𝒱-X★ d k only-here _
    spair subI (↔-pair x) e″ {k} lt = 𝒱-XY d k (↔-only x) _

    starOnly : ∀ {w₂} (e₂ : w₂ ⊒ wR) {k} → 0 < k → k ≤ s → ∀ {V′ V″}
      → 𝒱 d k q′ w₂ (δQ ↑ᴵ e₂) V′ V″ → 𝒱 d k q₂ w₂ (δ₃ ↑ᴵ e₂) V′ V″
    starOnly {w₂} e₂ {k} pos le x =
      𝒱-at d k (substᵗ-id C₀) refl (substᵖ pairStarˢ q′) q₂ w₂
        (to (𝒱-subst d k pairStarˢ q′ w₂ (SubI-↑ subI e₂) pos (s≤s le))
          x)

    innerFrom : RevealK → ℰ d s q₂ wR δ₃ Il (Ir V A₀)
    innerFrom revK =
      ℰᵍ-map⁺ d s wR
        (λ le pos w₂ e₂ V′ V″ x →
          𝒱≤-cast d ≤′-refl le q₂ w₂
            (starOnly e₂ pos (≤′⇒≤ le) (𝒱≤-cast d le ≤′-refl q′ w₂ x)))
        (ℰ-bind₂ d s q′ q′ wR {δ₁ = δP} {δ₂ = δQ} nothing revα clauseP
          (λ e₂ k≤ vl vr x → revK e₂ (≤-trans k≤ s≤) vl vr x))

    ------------------------------------------------------------------
    -- The reveal of α′ as `★`, at the extension of wR's scope over
    -- the cast's store (α′ reserved) to wR (α′ allocated)
    ------------------------------------------------------------------

    E″ : w′ ⊒ w
    E″ = ⊒-trans X₁ e₁

    W₀ : World
    W₀ = replayW w′ (replayPre E″) (ΣR w)

    R₀ : W₀ ⊒ w
    R₀ = replay-⊒ E″

    cohE : Coh (replayPre E″) (replayPre X₁) (ρS e₁) id↪ᵗ
    cohE Y =
      trans (grows-unique (replayPre E″) (replayPre E″) Grows-id Y)
        (trans (sym (grows-unique (pre w) (replayPre E″) (grows E″) Y))
          (trans (toRenameᵗ-∘ (ρR X₁) (ρR e₁) _)
            (trans (cong (toRenameᵗ (ρR X₁)) (coh e₁ Y))
              (grows-unique (pre w₁) (replayPre X₁) (grows X₁) _))))

    E₁ : wR ⊒ W₀
    E₁ = ext id↪ᵗ id↪ᵗ (ρS e₁) cohE Grows-id (tags≡ (⊒-refl w′)) (ΣR⊒ e₁)

    σ₀ : Δ′ ⇒ˢ storeR w
    σ₀ = σ ↑ˢ R₀

    fIR : FreshIR Φ d (suc b) W₀ δ₀ σ₀
    fIR = record
      { fgoodR = g₀
      ; fR = λ {Z} z → FreshR-resp (≈ˡ-sym (leaf≈ D₀ Z))
               (FreshR-↑ {d = d} R₀ {L = leaf δ Z} (fR z))
      ; forcR = oracleR-all d (suc b)
      }

    cS : SDesc (ΔL wR) (ΔR wR)
    cS = sdesc (map (renameVar id↪ᵗ) (SDesc.sealsL c))
      (rseal α″ ∷ map (renameWrap id↪ᵗ) (SDesc.sealsR c))
      (renameDesc id↪ᵗ id↪ᵗ (SDesc.core c))

    Ls : Leaf (ΔL wR) (ΔR wR)
    Ls = sem (leafBelowS d le₀ cS)

    Lt : Leaf (ΔL wR) (ΔR wR)
    Lt = sem (onlyLeafS d (≤′-refl {suc b}) c)

    gLt = onlyLeafS-good d (≤′-refl {suc b}) c

    Ls≈ : sem (leafBelowS d le₀ cP) ≈ˡ Ls
    Ls≈ =
      ≈ˡ-≡ (trans
        (cong₂ (λ Xs cd → sem (leafBelowS d le₀
                 (sdesc Xs (rseal α″ ∷ SDesc.sealsR c) cd)))
          (sym (map-renameVar-id (SDesc.sealsL c)))
          (sym (renameDesc-id (SDesc.core c))))
        (cong (λ Ys → sem (leafBelowS d le₀
                (sdesc (map (renameVar id↪ᵗ) (SDesc.sealsL c)) (rseal α″ ∷ Ys)
                  (renameDesc id↪ᵗ id↪ᵗ (SDesc.core c)))))
          (sym (map-renameWrap-id (SDesc.sealsR c)))))

    τLe : ∀ {w₃} → w₃ ⊒ wR → ΔL wR ↪ᵗ ΔL w₃
    τLe e₃ = (id↪ᵗ ∘↪ ρL e₃) ∘↪ id↪ᵗ

    τRe : ∀ {w₃} → w₃ ⊒ wR → ΔR wR ↪ᵗ ΔR w₃
    τRe e₃ = (id↪ᵗ ∘↪ ρR e₃) ∘↪ id↪ᵗ

    sealβ : SealR d (suc b) wR
      (r-pair {Φ = pair Φ} {X = zero} ↔-here zero)
      (extPairI T (ιT wR (＇ zero)) Ls (δ₀ ↑ᴵ E₁))
      (extPairI T ★ Lt δ₀ ↑ᴵ E₁) ((★ •ˢ σ₀) ↑ˢ E₁)
    sealβ =
      SealR-tgt {Φ = pair Φ} {x = ↔-here} {α′ = zero}
        {δs = extPairI T (ιT wR (＇ zero)) Ls (δ₀ ↑ᴵ E₁)}
        {δt = extPairI (repL (SDesc.sealsL c) (SDesc.core c)) ★
                (sem (leafBelowS d (≤′-refl {suc b}) c)) δ₀ ↑ᴵ E₁}
        {δt′ = extPairI T ★ Lt δ₀ ↑ᴵ E₁} {σt = (★ •ˢ σ₀) ↑ˢ E₁}
        (λ e₃ pos le r → leafRev d c oc pos le _ (τLe e₃) (τRe e₃) r)
        (λ e₃ pos le r → leafCon d c oc pos le _ (τLe e₃) (τRe e₃) r)
        (SealNewR.sealNewR d le₀ (≤′-refl {suc b}) ≤-refl E₁
          (SDesc.sealsL c) (SDesc.sealsR c) (SDesc.core c) {Φ = Φ}
          {δt = δ₀} {σt = σ₀} {T = T} zero rs★ (upRefl d (suc b)))
        (SealNewR.conS d le₀ (≤′-refl {suc b}) ≤-refl E₁
          (SDesc.sealsL c) (SDesc.sealsR c) (SDesc.core c) zero rs★
          (upRefl d (suc b)))
      where
      rs★ = rightStar (SDesc.sealsR c) (SDesc.core c) (proj₂ oc)

    hβ : RConvI d (suc b) wR (r-pair {Φ = pair Φ} {X = zero} ↔-here zero)
      (extPairI T (ιT wR (＇ zero)) Ls (δ₀ ↑ᴵ E₁))
      (extPairI T ★ Lt δ₀ ↑ᴵ E₁)
      (＇ zero •ˢ (σ₀ ↑ˢ E₁)) ((★ •ˢ σ₀) ↑ˢ E₁)
    hβ = RConvI-newR E₁ (new-bind ★) {Ls = Ls} {Lt = Lt} {Tr = ★} {Tl = T}
      {T = T} (sym (renameTy-id T)) ≤-refl fIR (leafBelowS-good d le₀ cS)
      gLt (leafFreshR★ gLt) sealβ (bind-Σ (ΣR w) ★)

    psβ : PreS wR (extPairI T (ιT wR (＇ zero)) Ls (δ₀ ↑ᴵ E₁))
      (extPairI T ★ Lt δ₀ ↑ᴵ E₁)
      (＇ zero •ˢ (σ₀ ↑ˢ E₁)) ((★ •ˢ σ₀) ↑ˢ E₁) C′
    psβ = PreB-ext C′ (PreB-↑ pre₀ E₁) (＇ zero) ,ᵖ
      PreB-↑ (PreB-ext C′ pre₀ ★) E₁
      where
      pre₀ : PreB W₀ (δr δ₀) σ₀ (`∀ C′)
      pre₀ = PreB-map (δr≡ D₀) (PreB-↑ preC R₀)

    eqA : substᵗ (＇ zero •ˢ (σ₀ ↑ˢ E₁)) C′ ≡ A₀
    eqA = trans (open0 ★ σ₀ C′)
      (substᵗ-cong C′ (exts-cong (λ Y → renameTy-id (σ Y))))

    revealK : RevealK
    revealK {w₂} e₂ {k} k≤ {Ql} {Qr} ql qr x =
      ℰ-resp d k q′ w₂ (↑ᴵ-resp (transportI-id (extPairI T ★ Lt δ₀)) e₂)
        (ℰᵍ-≡ refl
          (trans (revM-↑ e₂ (rcR-↑ (ρS e₂) mβ σtg) (sealₛ zero) σtβ Qr C′)
            (⟨rev⟩-ren (ρS e₂) refl (sealₛ zero) refl eqA))
          (revR d q′ (RConvI-↑ e₂ hβ) (CR.sR e₂ mβ σtβ σtg (sealₛ zero))
            (PreS-↑ psβ e₂) k≤ ql qr
            (𝒱-resp d k q′ w₂
              (↑ᴵ-resp (extPairI-resp Ls≈ (≈ᴵ-sym (transportI-id δ₀))) e₂)
              x)))
      where
      mβ = r-pair {Φ = pair Φ} {X = zero} ↔-here zero
      σtβ = ＇ zero •ˢ (σ₀ ↑ˢ E₁)
      σtg = (★ •ˢ σ₀) ↑ˢ E₁

    inner : ℰ d s q₂ wR δ₃ Il (Ir V A₀)
    inner = innerFrom revealK

  gδ₃ : ∀ {w′} (e : w′ ⊒ a) (b : ℕ) (c : SDesc (ΔL w′) (ΔR w′))
    → GoodI (extOnlyI (leftTyS c) (sem (onlyLeafS d (≤′-refl {b}) c))
        (δa ↑ᴵ e))
  gδ₃ e b c = GoodI-extOnlyI {T = leftTyS c} {δ = δa ↑ᴵ e}
    (onlyLeafS-good d (≤′-refl {b}) c)
    (GoodI-↑ {δ = δa}
      (GoodI-↑ {δ = δ ↑ᴵ e₁} (GoodI-↑ {δ = δ} g e₁) (arrE w₁ st)) e)

------------------------------------------------------------------------
-- The pair case, in each direction
------------------------------------------------------------------------

-- the clause of the closed source at a future of the arrival
PairClause : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {C₀ : Ty (suc Δ)}
    {C′ : Ty (suc Δ′)} (q′ : pair Φ ⊢ C₀ ⊑ C′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Q : Term (ΔL w)}
    {Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {P : Term Θ₂}
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
    (st : Steps (pre (worldR w ★)) χs₀ p₂ ρ₂) (m : ℕ) → Set
PairClause d {C₀ = C₀} {C′} q′ w {δ} {Q} {P = P} st m =
  ∀ {w′} (e : w′ ⊒ arrW (worldR w ★) st) {n′} → n′ ≤ m
  → (c : SDesc (ΔL w′) (ΔR w′)) → OnlyS c
  → ℰ d n′ (pairStarᵖ q′) w′
      (extOnlyI (leftTyS c) (sem (onlyLeafS d (≤′-refl {n′}) c))
        (((δ ↑ᴵ extR w ★) ↑ᴵ arrE (worldR w ★) st) ↑ᴵ e))
      (renameᵗᵐ (ρL e) Q
        ⦂∀ substᵗ (extsᵗ (δl
             (((δ ↑ᴵ extR w ★) ↑ᴵ arrE (worldR w ★) st) ↑ᴵ e))) C₀
        [ leftTyS c ])
      (renameᵗᵐ (ρS e) P)

pairClause : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {C₀ : Ty (suc Δ)}
    {C′ : Ty (suc Δ′)} (q′ : pair Φ ⊢ C₀ ⊑ C′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (σ : Δ′ ⇒ˢ storeR w)
    (g : GoodI δ) (fR : ∀ {Z Y} → Φ ∋ Z ↔ Y → FreshR d w (leaf δ Z) (σ Y))
    (preC : PreB w (δr δ) σ (`∀ C′))
    {Q : Term (ΔL w)} {V : Term (storeR w)}
    {K₀ Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {P : Term Θ₂}
    (run : Ir V (substᵗ (extsᵗ σ) C′) —→^ K₀ [ χs₀ ] P) (vP : Value P)
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
    (st : Steps (pre (worldR w ★)) χs₀ p₂ ρ₂)
    {m : ℕ} (hyp : 𝒱 d (vst d K₀ m) (∀⊑∀ q′) w δ Q V)
  → PairClause d q′ w {δ} {Q} {P = P} st m
pairClause ≺ q′ w σ g fR preC run vP st hyp e {zero} le c oc =
  ℰ-zero ≺ (pairStarᵖ q′) _
pairClause ≺ q′ w σ g fR preC run vP st hyp {w′} e {suc b} le c oc =
  ℰ-replay≺ᵛ (replayPre (⊒-trans e (arrE (worldR w ★) st))) (replayPre e)
    (ρS e) (pairStarᵖ q′) (release-coh e (replayPre e)) (ΣR⊒ e)
    (P.gδ₃ e (suc b) c) run vP
    (P.AtClause.inner e {b} {suc b} (≤⇒≤′ le) ≤-refl c oc)
  where
  module P = Pair ≺ q′ w σ g fR preC run vP st hyp
pairClause ≻ q′ w σ g fR preC {K₀ = K₀} run vP st {m} hyp {w′} e {n′} le c
    oc =
  ℰᵍ-map⁺ ≻ n′ w′
    (λ le′ pos w″ e″ V′ V″ x →
      𝒱≤-cast ≻ ≤′-refl le′ (pairStarᵖ q′) w″ {δ = δb n′ ↑ᴵ e″}
        (lowOnly ≻ r≻ (pairStarᵖ q′) (leftTyS c) c (P.δa ↑ᴵ e) e″ pos
          (≤′⇒≤ le′) {V′} {V″}
          (𝒱≤-cast ≻ le′ ≤′-refl (pairStarᵖ q′) w″
            {δ = δb (suc (K₀ + n′)) ↑ᴵ e″} x)))
    (ℰ-replay≻ᵛ (replayPre (⊒-trans e (arrE (worldR w ★) st)))
      (replayPre e) (ρS e) (pairStarᵖ q′) (release-coh e (replayPre e))
      (ΣR⊒ e) (P.gδ₃ e (suc (K₀ + n′)) c) run vP
      (P.AtClause.inner e {K₀ + n′} {K₀ + n′}
        (≤⇒≤′ (s≤s (+-monoʳ-≤ K₀ le))) (n≤1+n _) c oc))
  where
  module P = Pair ≻ q′ w σ g fR preC run vP st hyp

  δb : ℕ → Interp _ _ (ΔL w′) (ΔR w′)
  δb b = extOnlyI (leftTyS c) (sem (onlyLeafS ≻ (≤′-refl {b}) c)) (P.δa ↑ᴵ e)

-- the partner of the right's binder occurs in the left body
pairZ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {C₀ : Ty (suc Δ)} {C′ : Ty (suc Δ′)}
  → pair Φ ⊢ C₀ ⊑ C′ → zero ∈ᵗ C′ → zero ∈ᵗ C₀
pairZ q′ z′ with ∈→at z′
pairZ q′ z′ | π , y = at→∈ (pair← q′ ↔-here y)

-- the pair case: the closed source's left-only clause
pairV6 : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {C₀ : Ty (suc Δ)}
    {C′ : Ty (suc Δ′)} (nv : NonVar C′) (z′ : zero ∈ᵗ C′)
    (q′ : pair Φ ⊢ C₀ ⊑ C′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (σ : Δ′ ⇒ˢ storeR w)
    (g : GoodI δ) (fR : ∀ {Z Y} → Φ ∋ Z ↔ Y → FreshR d w (leaf δ Z) (σ Y))
    (preC : PreB w (δr δ) σ (`∀ C′))
    {Q : Term (ΔL w)} {V : Term (storeR w)}
    {K₀ Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {P : Term Θ₂}
    (run : Ir V (substᵗ (extsᵗ σ) C′) —→^ K₀ [ χs₀ ] P) (vP : Value P)
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
    (st : Steps (pre (worldR w ★)) χs₀ p₂ ρ₂)
    {m : ℕ} (hyp : 𝒱 d (vst d K₀ m) (∀⊑∀ q′) w δ Q V)
  → 𝒱 d m (closeQ nv z′ (∀⊑∀ q′)) (arrW (worldR w ★) st)
      ((δ ↑ᴵ extR w ★) ↑ᴵ arrE (worldR w ★) st) Q P
pairV6 d {C₀ = C₀} {C′} nv z′ q′ w σ g fR preC run vP st {m} hyp =
  𝒱-at d m refl refl
    (∀⊑ (nonVarL q′ nv z′) (pairZ q′ z′) (pairStarᵖ q′))
    (closeQ nv z′ (∀⊑∀ q′)) _
    (only→𝒱 d m (nonVarL q′ nv z′) (pairZ q′ z′)
      (pairStarᵖ q′) (open★ nv z′) _
      (allOnly-from d m (pairStarᵖ q′) _
        (pairClause d q′ w σ g fR preC run vP st hyp)))

------------------------------------------------------------------------
-- The left-only case
------------------------------------------------------------------------

-- the statement at a given source derivation
V6q : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {C : Ty Δ} {C′ : Ty (suc Δ′)}
  → NonVar C′ → zero ∈ᵗ C′ → Φ ⊢ C ⊑ `∀ C′ → Set₁
V6q d {Δ} {Δ′} {Φ} {C} {C′} nv z′ q =
  ∀ (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (σ : Δ′ ⇒ˢ storeR w)
  → GoodI δ → (∀ {Z Y} → Φ ∋ Z ↔ Y → FreshR d w (leaf δ Z) (σ Y))
  → PreB w (δr δ) σ (`∀ C′)
  → ∀ {Q V} → Value Q → Value V → Typedᴿ w (substᵗ (δr δ) (`∀ C′)) V
  → ∀ {K₀ Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {P : Term Θ₂}
  → Ir V (substᵗ (extsᵗ σ) C′) —→^ K₀ [ χs₀ ] P → Value P
  → ∀ {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
    (st : Steps (pre (worldR w ★)) χs₀ p₂ ρ₂)
  → ∀ {m} → 𝒱 d (vst d K₀ m) q w δ Q V
  → 𝒱 d m (closeQ nv z′ q) (arrW (worldR w ★) st)
      ((δ ↑ᴵ extR w ★) ↑ᴵ arrE (worldR w ★) st) Q P

------------------------------------------------------------------------
-- Evidence that closes variables at `★`, for the replayed `inst`
------------------------------------------------------------------------

-- τ X is X itself, or `★` where X has mode v
data Cl {Δ} (v : Var∼) (μ : Env∼ Δ) : Ty Δ → TyVar Δ → Set where
  cl-id : ∀ {X} → Cl v μ (＇ X) X
  cl-★ : ∀ {X} → μ ‼ X ≡ v → Cl v μ ★ X

Closes : ∀ {Δ} → Var∼ → Env∼ Δ → Δ ⇒ˢ Δ → Set
Closes v μ τ = ∀ X → Cl v μ (τ X) X

cl-flip : ∀ {Δ} {μ : Env∼ Δ} {v T X} → Cl v μ T X
  → Cl (flipVar∼ v) (flipᵐ μ) T X
cl-flip cl-id = cl-id
cl-flip {μ = μ} {X = X} (cl-★ m) = cl-★ (trans (flipᵐ-‼ μ X) (cong flipVar∼ m))

cl-ext : ∀ {Δ} {μ : Env∼ Δ} {v} {τ : Δ ⇒ˢ Δ}
  → Closes v μ τ → Closes v (extᵐ μ) (extsᵗ τ)
cl-ext c zero = cl-id
cl-ext c (suc X) = shift (c X)
  where
  shift : ∀ {μ : Env∼ _} {v T X} → Cl v μ T X
    → Cl v (extᵐ μ) (⇑ᵗ T) (suc X)
  shift cl-id = cl-id
  shift (cl-★ m) = cl-★ m

mutual
  -- a type against its closure, and back
  closeTo : ∀ {Δ} {μ : Env∼ Δ} {τ : Δ ⇒ˢ Δ}
    → Closes X∼★ μ τ → ∀ A → μ ⊢ A ∼ substᵗ τ A
  closeTo {μ = μ} c (＇ X) = varTo (c X)
    where
    varTo : ∀ {T} → Cl X∼★ μ T X → μ ⊢ ＇ X ∼ T
    varTo cl-id = id (＇ X)
    varTo (cl-★ m) = _! ⦃ G∼★ = X∼★ᵍ m ⦄ (id (＇ X)) ⦃ nonstar-X ⦄
  closeTo c (‵ ι) = id (‵ ι)
  closeTo c ★ = id ★
  closeTo c (A ⇒ B) = closeFrom (λ X → cl-flip (c X)) A ↦ closeTo c B
  closeTo c (`∀ A) = ∀ᶜ closeTo (cl-ext c) A

  closeFrom : ∀ {Δ} {μ : Env∼ Δ} {τ : Δ ⇒ˢ Δ}
    → Closes ★∼X μ τ → ∀ A → μ ⊢ substᵗ τ A ∼ A
  closeFrom {μ = μ} c (＇ X) = varFrom (c X)
    where
    varFrom : ∀ {T} → Cl ★∼X μ T X → μ ⊢ T ∼ ＇ X
    varFrom cl-id = id (＇ X)
    varFrom (cl-★ m) = ？_ ⦃ ★∼G = ★∼Xᵍ m ⦄ (id (＇ X)) ⦃ nonstar-X ⦄
  closeFrom c (‵ ι) = id (‵ ι)
  closeFrom c ★ = id ★
  closeFrom c (A ⇒ B) = closeTo (λ X → cl-flip (c X)) A ↦ closeFrom c B
  closeFrom c (`∀ A) = ∀ᶜ closeFrom (cl-ext c) A

-- the variable 0 closed at `★`
τ★ : ∀ {Θ} → suc Θ ⇒ˢ suc Θ
τ★ X = ⇑ᵗ (singleSubᵗ ★ X)

cl★ : ∀ {Θ} {μ : Env∼ Θ} → Closes X∼★ (instᵐ μ) τ★
cl★ zero = cl-★ refl
cl★ (suc X) = cl-id

-- the evidence of the replayed `inst`
instEv : ∀ {Θ} (A : Ty (suc Θ)) → instᵐ idᶜ ⊢ A ∼ ⇑ᵗ (A [ ★ ]ᵗ)
instEv A = subst-right-∼ (sym (renameᵗ-subst suc (singleSubᵗ ★) A))
  (closeTo cl★ A)

-- coercions with a `↦` or `∀ᶜ` top, through closing and renaming
data FA {Δ} {μ : Env∼ Δ} : ∀ {A B : Ty Δ} → μ ⊢ A ⇝ B → Set where
  fa-fun : ∀ {A A′ B B′} {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
    → FA (c ↦ d)
  fa-all : ∀ {A B} {c : extᵐ μ ⊢ A ⇝ B} → FA (∀ᶜ c)

fa-sr : ∀ {Δ} {μ : Env∼ Δ} {A B B′ : Ty Δ} {c : μ ⊢ A ⇝ B}
  → (eq : B ≡ B′) → FA c → FA (subst-right-⇝ eq c)
fa-sr refl f = f

fa-subst : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′}
    {A B : Ty Δ} {c : μ ⊢ A ⇝ B} (s : SubstEnv⇝ μ ν σ)
  → FA c → FA (subst⇝ s c)
fa-subst s fa-fun = fa-fun
fa-subst s fa-all = fa-all

fa-ren : ∀ {Δ Δ′} {μ : Env∼ Δ} {A B : Ty Δ} {c : μ ⊢ A ⇝ B}
    (ρ : Δ ↪ᵗ Δ′) → FA c → FA (renameᵐ⇝ ρ c)
fa-ren ρ fa-fun = fa-fun
fa-ren ρ fa-all = fa-all

fa-inert : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} {c : μ ⊢ A ⇝ B}
  → FA c → Inert c
fa-inert fa-fun = fun
fa-inert fa-all = all

fa-ev : ∀ {Δ′ Θ} (σ : Δ′ ⇒ˢ Θ) {C′ : Ty (suc Δ′)} → NonVar C′
  → zero ∈ᵗ C′ → FA ⌈ instEv (substᵗ (extsᵗ σ) C′) ⌉
fa-ev σ {C′} nv z =
  subst (λ c → FA c) (sym (⌈⌉-subst-right eq (closeTo cl★ A)))
    (fa-sr eq (top C′ nv z))
  where
  A = substᵗ (extsᵗ σ) C′
  eq = sym (renameᵗ-subst suc (singleSubᵗ ★) A)

  top : ∀ C → NonVar C → zero ∈ᵗ C
    → FA ⌈ closeTo (cl★ {μ = idᶜ}) (substᵗ (extsᵗ σ) C) ⌉
  top (C₁ ⇒ C₂) nv z = fa-fun
  top (`∀ C) nv z = fa-all
  top (＇ X) () z
  top (‵ ι) nv ()
  top ★ nv ()

-- the left runs while the right value waits; then the right's term
-- M₀, from the same store, is read at the arrival
ℰ-thenR : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ A₂ A₂′}
    (p : Φ ⊢ A ⊑ A′) (p₂ : Φ ⊢ A₂ ⊑ A₂′) (w : World)
    {δ₁ δ₂ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml : Term (ΔL w)}
    {V M : Term (storeR w)}
  → Value V → ℰ d n p w δ₁ Ml V
  → (∀ {ΔL′} {χsL : StoreChanges (ΔL w) ΔL′}
       {tags : TyVar ΔL′ → Tag ΔL′ (ΔR w)}
       (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
         ≡ renameTag (embedᶜˢ χsL) id↪ᵗ (tag w X))
       {n₁} → n₁ ≤ n → ∀ {Q′} → Value Q′
     → 𝒱 d n₁ p (mkWorld ΔL′ (ΔR w) tags (storeR w) (pre w) (ΣR w))
         (δ₁ ↑ᴵ stepExt {w = w} χsL R.[] (done refl) tags ok) Q′ V
     → ℰᵘ d n₁ p₂ (mkWorld ΔL′ (ΔR w) tags (storeR w) (pre w) (ΣR w))
         (δ₂ ↑ᴵ stepExt {w = w} χsL R.[] (done refl) tags ok) Q′ M)
  → ℰᵘ d n p₂ w δ₂ Ml M
ℰ-thenR ≺ n p p₂ w vV (inj₁ ru) K = inj₁ ru
ℰ-thenR ≺ n p p₂ w vV (inj₂ (inj₁ b)) K = inj₂ (inj₁ b)
ℰ-thenR ≺ n p p₂ w vV
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , st , tags , ok , x))) K
    with det-value-↠ none vV sr vr
ℰ-thenR ≺ n p p₂ w {δ₂ = δ₂} {Ml} {M = M} vV
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , done refl , tags , ok , x)))
    K | refl =
  subst (λ j → ℰᵘ ≺ j p₂ w δ₂ Ml M) eq
    (ℰᵘ-anti-≺ p₂ sl ↠-refl (done refl) tags ok
      (K {χsL = χsL} {tags = tags} ok (≤′⇒≤ le) vl
        (𝒱≤-cast ≺ le ≤′-refl p _ x)))
ℰ-thenR ≻ zero p p₂ w vV (inj₁ ru) K = inj₁ (_ , R.[] , _ , none)
ℰ-thenR ≻ (suc n) p p₂ w vV (inj₁ (Δ″ , χs , N , ss)) K =
  ⊥-elim (noSteps (value-run-stops none vV ss))
  where
  noSteps : ∀ {k} → suc k ≤ zero → Data.Empty.⊥
  noSteps ()
ℰ-thenR ≻ n p p₂ w vV (inj₂ (inj₁ b)) K = inj₂ (inj₁ b)
ℰ-thenR ≻ n p p₂ w vV
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , st , tags , ok , x))) K
    with det-value-run none vV sr vr
ℰ-thenR ≻ n p p₂ w {δ₂ = δ₂} {Ml} {M = M} vV
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , done refl , tags , ok , x)))
    K | refl , refl =
  subst (λ j → ℰᵘ ≻ j p₂ w δ₂ Ml M) eq
    (ℰᵘ-anti-≻ p₂ sl none (done refl) tags ok
      (K {χsL = χsL} {tags = tags} ok (≤′⇒≤ le) vl
        (𝒱≤-cast ≻ le ≤′-refl p _ x)))

module Only (d : Dir) {Δ Δ′} {Φ : Corr Δ Δ′} {C₀ : Ty (suc Δ)}
    {C′ : Ty (suc Δ′)} (nv : NonVar C′) (z′ : zero ∈ᵗ C′)
    (a₀ : NonVar C₀) (z₀ : zero ∈ᵗ C₀) (q′ : only Φ ⊢ C₀ ⊑ `∀ C′)
    (ih : V6q d nv z′ q′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (σ : Δ′ ⇒ˢ storeR w)
    (g : GoodI δ) (fR : ∀ {Z Y} → Φ ∋ Z ↔ Y → FreshR d w (leaf δ Z) (σ Y))
    (preC : PreB w (δr δ) σ (`∀ C′))
    {Q : Term (ΔL w)} {V : Term (storeR w)} (vQ : Value Q) (vV : Value V)
    (tV : Typedᴿ w (substᵗ (δr δ) (`∀ C′)) V)
    {K₀ Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {P : Term Θ₂}
    (run : Ir V (substᵗ (extsᵗ σ) C′) —→^ K₀ [ χs₀ ] P) (vP : Value P)
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
    (st : Steps (pre (worldR w ★)) χs₀ p₂ ρ₂)
    {m : ℕ} (hyp : 𝒱 d (vst d K₀ m) (∀⊑ a₀ z₀ q′) w δ Q V)
  where

  A₀ : Ty (suc (storeR w))
  A₀ = substᵗ (extsᵗ σ) C′

  nvA : NonVar A₀
  nvA = substNonVar (extsᵗ σ) nv

  zA : zero ∈ᵗ A₀
  zA = subst-∈ᵗ z′ var-∈

  B≢★ : A₀ [ ★ ]ᵗ ≢ ★
  B≢★ = open★ nvA zA

  -- the replayed term: V instantiated at `★`; it allocates α′ := ★ and
  -- continues as the right's instantiation, under one cast d₀
  M₀ : Term (storeR w)
  M₀ = V ⟨ ⌈ (inst_ ⦃ nvA ⦄ ⦃ zA ⦄ (instEv A₀)) B≢★ ⌉ ⟩

  d₀ = ↑⇝ (⌈ instEv A₀ ⌉ [ ★/0 ]⇝)

  stepM : M₀ —→[ bind ★ ] Ir V A₀ ⟨ d₀ ⟩
  stepM = β-inst ⦃ Anv = nvA ⦄ ⦃ z∈A = zA ⦄ vV B≢★ refl

  w₁ : World
  w₁ = worldR w ★

  e₁ : w₁ ⊒ w
  e₁ = extR w ★

  a : World
  a = arrW w₁ st

  δa : Interp Δ Δ′ (ΔL a) (ΔR a)
  δa = (δ ↑ᴵ e₁) ↑ᴵ arrE w₁ st

  q₂ : only Φ ⊢ C₀ ⊑ C′ [ ★ ]ᵗ
  q₂ = closeQ nv z′ q′

  -- the replayed term's run, to the right's P under the cast d₀
  runR : Ir V A₀ ⟨ d₀ ⟩ —→^ K₀ [ χs₀ ] P ⟨ renameᵐ⇝ (embedᶜˢ χs₀) d₀ ⟩
  runR = frame-steps (cast d₀) run

  runM : M₀ —→^ suc K₀ [ bind ★ R.∷ χs₀ ]
    P ⟨ renameᵐ⇝ (embedᶜˢ χs₀) d₀ ⟩
  runM = more stepM runR

  vPc : Value (P ⟨ renameᵐ⇝ (embedᶜˢ χs₀) d₀ ⟩)
  vPc = vP 《 fa-inert (fa-ren (embedᶜˢ χs₀) (fa-ren wk↪ᵗ
    (fa-sr (shift-openᵗ (A₀ [ ★ ]ᵗ) ★)
      (fa-subst close-inst-env⇝ (fa-ev σ nv z′))))) 》

  allH : allOnly d (vst d K₀ m) q′ w δ Q V
  allH = from (𝒱-∀⊑∀ d _ a₀ z₀ q′ w) hyp

  module AtClause {w′} (e : w′ ⊒ a) {s} (le₀ : s ≤′ vst d K₀ m)
      (c : SDesc (ΔL w′) (ΔR w′)) (oc : OnlyS c) where

    E₀ : w′ ⊒ w
    E₀ = ⊒-trans (⊒-trans e (arrE w₁ st)) e₁

    wW : World
    wW = replayW w′ (replayPre E₀) (ΣR w)

    R₀ : wW ⊒ w
    R₀ = replay-⊒ E₀

    T : Ty (ΔL w′)
    T = leftTyS c

    δ₀ : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δ₀ = δa ↑ᴵ e

    g₀ : GoodI δ₀
    g₀ = GoodI-↑ {δ = δa}
      (GoodI-↑ {δ = δ ↑ᴵ e₁} (GoodI-↑ {δ = δ} g e₁) (arrE w₁ st)) e

    D₀ : δ₀ ≈ᴵ δ ↑ᴵ R₀
    D₀ = ≈ᴵ-trans (↑ᴵ-trans (δ ↑ᴵ e₁) e (arrE w₁ st))
      (↑ᴵ-trans δ (⊒-trans e (arrE w₁ st)) e₁)

    δb : Interp (suc Δ) Δ′ (ΔL w′) (ΔR w′)
    δb = extOnlyI T (sem (onlyLeafS d (≤′-refl {s}) c)) δ₀

    gb : GoodI δb
    gb = GoodI-extOnlyI {T = T} {δ = δ₀} (onlyLeafS-good d (≤′-refl {s}) c)
      g₀

    Ml : Term (ΔL w′)
    Ml = renameᵗᵐ (ρL e) Q ⦂∀ substᵗ (extsᵗ (δl δ₀)) C₀ [ T ]

    ρE₀ : ρL E₀ ≡ ρL e
    ρE₀ = trans (∘↪-idʳ _) (∘↪-idʳ (ρL e))

    -- the hypothesis's left-only clause at the replay world
    hypCl : ℰ d s q′ wW δb Ml V
    hypCl =
      ℰᵍ-≡ eqL (renameᵗᵐ-id V)
        (ℰᵍ-map d s wW
          (λ le′ w″ e′ V′ V″ x →
            𝒱≤-cast d (≤′-trans le′ le₀) le′ q′ w″
              (𝒱≤-resp d (≤′-trans le′ le₀) q′ w″ (↑ᴵ-resp eqv e′) x))
          (allH R₀ le₀ c oc))
      where
      eqv : extOnlyI T (sem (onlyLeafS d le₀ c)) (δ ↑ᴵ R₀) ≈ᴵ δb
      eqv = extOnlyI-resp (onlyLeafS-≈ d le₀ ≤′-refl c) (≈ᴵ-sym D₀)

      eqL : renameᵗᵐ (ρL R₀) Q ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ R₀))) C₀ [ T ]
        ≡ Ml
      eqL = cong₂ (λ M X → M ⦂∀ X [ T ]) (cong (λ r → renameᵗᵐ r Q) ρE₀)
        (substᵗ-cong C₀ (exts-cong (λ X → sym (δl≡ D₀ X))))

    -- at the left's arrival, the right takes its allocation and runs
    module Arr {ΔL′} {χsL : StoreChanges (ΔL wW) ΔL′}
        {tags : TyVar ΔL′ → Tag ΔL′ (ΔR wW)}
        (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
          ≡ renameTag (embedᶜˢ χsL) id↪ᵗ (tag wW X)) where

      w₃ : World
      w₃ = mkWorld ΔL′ (ΔR wW) tags (storeR wW) (pre wW) (ΣR wW)

      e₃ : w₃ ⊒ wW
      e₃ = stepExt {w = wW} χsL R.[] (done refl) tags ok

      E₃ : w₃ ⊒ w
      E₃ = ⊒-trans e₃ R₀

      δ₃ : Interp (suc Δ) Δ′ (ΔL w₃) (ΔR w₃)
      δ₃ = δb ↑ᴵ e₃

      g₃ : GoodI δ₃
      g₃ = GoodI-↑ {δ = δb} gb e₃

      D₃ : δ₀ ↑ᴵ e₃ ≈ᴵ δ ↑ᴵ E₃
      D₃ = ≈ᴵ-trans (↑ᴵ-resp D₀ e₃) (↑ᴵ-trans δ e₃ R₀)

      idS : ∀ X → toRenameᵗ (ρS E₃) X ≡ X
      idS X = trans (toRenameᵗ-∘ id↪ᵗ id↪ᵗ X)
        (trans (toRename-id-eq _) (toRename-id-eq X))

      σeq : ∀ Y → (σ ↑ˢ E₃) Y ≡ σ Y
      σeq Y = trans (renameᵗ-cong (σ Y) idS) (renameᵗ-id (σ Y))

      fR₃ : ∀ {Z Y} → only Φ ∋ Z ↔ Y → FreshR d w₃ (leaf δ₃ Z) (σ Y)
      fR₃ (↔-only {X = Z} {Y = Y} x) =
        subst (FreshR d w₃ (leaf δ₃ (suc Z))) (σeq Y)
          (FreshR-resp (≈ˡ-sym (leaf≈ D₃ Z))
            (FreshR-↑ {d = d} E₃ {L = leaf δ Z} (fR x)))

      preC₃ : PreB w₃ (δr δ₃) σ (`∀ C′)
      preC₃ = PreB-σ σeq (PreB-map (δr≡ D₃) (PreB-↑ preC E₃))

      tV₃ : Typedᴿ w₃ (substᵗ (δr δ₃) (`∀ C′)) V
      tV₃ = subst (Typedᴿ w₃ _) eqV
        (Typedᴿ-≡ eqTy (Typedᴿ-mono E₃ tV))
        where
        eqV : renameᵗᵐ (ρS E₃) V ≡ V
        eqV = trans (cong (λ r → renameᵗᵐ r V) (∘↪-idʳ id↪ᵗ))
          (renameᵗᵐ-id V)

        eqTy : renameᵗ (toRenameᵗ (ρR E₃)) (substᵗ (δr δ) (`∀ C′))
          ≡ substᵗ (δr δ₃) (`∀ C′)
        eqTy = trans (renameᵗ-subst _ (δr δ) (`∀ C′))
          (substᵗ-cong (`∀ C′) (λ Y → sym (δr≡ D₃ Y)))

      cont : ∀ {n₁} → n₁ ≤ s → ∀ {Q′} → Value Q′
        → 𝒱 d n₁ q′ w₃ δ₃ Q′ V → ℰᵘ d n₁ q₂ w₃ δ₃ Q′ M₀
      cont {n₁} n₁≤ {Q′} vQ′ x =
        antiR₁⁺ᵘ d q₂ stepM (stᴬ w₃ ★) (tagsR w₃ ★)
          (okBindR w₃ ★)
          (λ s≤ up →
            ℰᵘ-runR d q₂ (worldR w₃ ★) vQ′ runR vPc
              (λ st₄ b →
                ih w₃ σ g₃ fR₃ preC₃ vQ′ vV tV₃ run vP st₄
                  (𝒱-down d (vstB d b s≤ up) q′ w₃ g₃ x)))

    h : ℰᵘ d s q₂ wW δb Ml M₀
    h = ℰ-thenR d s q′ q₂ wW vV hypCl
      (λ {ΔL′} {χsL} {tags} ok n₁≤ vQ′ x →
        Arr.cont {χsL = χsL} {tags = tags} ok n₁≤ vQ′ x)

-- the clause of the closed source, in each direction
onlyClause : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {C₀ : Ty (suc Δ)}
    {C′ : Ty (suc Δ′)} (nv : NonVar C′) (z′ : zero ∈ᵗ C′)
    (a₀ : NonVar C₀) (z₀ : zero ∈ᵗ C₀) (q′ : only Φ ⊢ C₀ ⊑ `∀ C′)
    (ih : V6q d nv z′ q′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (σ : Δ′ ⇒ˢ storeR w)
    (g : GoodI δ) (fR : ∀ {Z Y} → Φ ∋ Z ↔ Y → FreshR d w (leaf δ Z) (σ Y))
    (preC : PreB w (δr δ) σ (`∀ C′))
    {Q : Term (ΔL w)} {V : Term (storeR w)} (vQ : Value Q) (vV : Value V)
    (tV : Typedᴿ w (substᵗ (δr δ) (`∀ C′)) V)
    {K₀ Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {P : Term Θ₂}
    (run : Ir V (substᵗ (extsᵗ σ) C′) —→^ K₀ [ χs₀ ] P) (vP : Value P)
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
    (st : Steps (pre (worldR w ★)) χs₀ p₂ ρ₂)
    {m : ℕ} (hyp : 𝒱 d (vst d K₀ m) (∀⊑ a₀ z₀ q′) w δ Q V)
  → ∀ {w′} (e : w′ ⊒ arrW (worldR w ★) st) {n′} → n′ ≤ m
  → (c : SDesc (ΔL w′) (ΔR w′)) → OnlyS c
  → ℰ d n′ (closeQ nv z′ q′) w′
      (extOnlyI (leftTyS c) (sem (onlyLeafS d (≤′-refl {n′}) c))
        (((δ ↑ᴵ extR w ★) ↑ᴵ arrE (worldR w ★) st) ↑ᴵ e))
      (renameᵗᵐ (ρL e) Q
        ⦂∀ substᵗ (extsᵗ (δl
             (((δ ↑ᴵ extR w ★) ↑ᴵ arrE (worldR w ★) st) ↑ᴵ e))) C₀
        [ leftTyS c ])
      (renameᵗᵐ (ρS e) P)
onlyClause ≺ nv z′ a₀ z₀ q′ ih w σ g fR preC vQ vV tV run vP st hyp
    {w′} e {n′} le c oc =
  ReplayU.replay≺ (replayPre A.E₀) (replayPre e) (ρS e) O.q₂
    (release-coh e (replayPre e)) (ΣR⊒ e) (A.gb) O.runM vP O.vPc A.h
  where
  module O = Only ≺ nv z′ a₀ z₀ q′ ih w σ g fR preC vQ vV tV run vP st hyp
  module A = O.AtClause e {n′} (≤⇒≤′ le) c oc
onlyClause ≻ nv z′ a₀ z₀ q′ ih w σ g fR preC vQ vV tV {K₀ = K₀} run vP st
    {m} hyp {w′} e {n′} le c oc =
  ℰᵍ-map⁺ ≻ n′ w′
    (λ le′ pos w″ e″ V′ V″ x →
      𝒱≤-cast ≻ ≤′-refl le′ O.q₂ w″ {δ = δb n′ ↑ᴵ e″}
        (lowOnly ≻ r≻ O.q₂ (leftTyS c) c (O.δa ↑ᴵ e) e″ pos
          (≤′⇒≤ le′) {V′} {V″}
          (𝒱≤-cast ≻ le′ ≤′-refl O.q₂ w″
            {δ = δb (suc (K₀ + n′)) ↑ᴵ e″} x)))
    (ReplayU.replay≻ (replayPre A.E₀) (replayPre e) (ρS e) O.q₂
      (release-coh e (replayPre e)) (ΣR⊒ e) A.gb O.runM vP O.vPc A.h)
  where
  module O = Only ≻ nv z′ a₀ z₀ q′ ih w σ g fR preC vQ vV tV run vP st hyp
  module A = O.AtClause e {suc K₀ + n′}
    (≤⇒≤′ (s≤s (+-monoʳ-≤ K₀ le))) c oc

  δb : ℕ → Interp _ _ (ΔL w′) (ΔR w′)
  δb b = extOnlyI (leftTyS c) (sem (onlyLeafS ≻ (≤′-refl {b}) c)) (O.δa ↑ᴵ e)

------------------------------------------------------------------------
-- The value-level case 6
------------------------------------------------------------------------

v6q : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {C : Ty Δ} {C′ : Ty (suc Δ′)}
    (nv : NonVar C′) (z′ : zero ∈ᵗ C′) (q : Φ ⊢ C ⊑ `∀ C′)
  → V6q d nv z′ q
v6q d nv z′ (∀⊑∀ q′) w σ g fR preC vQ vV tV run vP st hyp =
  pairV6 d nv z′ q′ w σ g fR preC run vP st hyp
v6q d nv z′ (∀⊑ a₀ z₀ q′) w σ g fR preC vQ vV tV run vP st {m} hyp =
  only→𝒱 d m a₀ z₀ (closeQ nv z′ q′) (open★ nv z′) _
    (allOnly-from d m (closeQ nv z′ q′) _
      (onlyClause d nv z′ a₀ z₀ q′ (v6q d nv z′ q′) w σ g fR preC vQ vV tV
        run vP st hyp))
v6q d nv () bot-elim w σ g fR preC vQ vV tV run vP st hyp

v6 : ∀ d → V6 d
v6 d nv z′ q w σ g fR preC vQ vV tV run vP st hyp =
  v6q d nv z′ q w σ g fR preC vQ vV tV run vP st hyp
