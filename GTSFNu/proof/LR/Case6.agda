module proof.LR.Case6 where

-- File Charter:
--   * Case 6 of the cast lemma under fix A+ (notes/step2-design.md,
--     F2; notes/step2-f2-options.md): left `∀ᶜ c₁`, right `inst c₁′`
--     (embedded as `ν̅`), from `∀⊑∀ p₁` to `∀⊑ … r₁`.
--   * The skeleton (`Skeleton`, `case6`): the right takes `β-ν̅`, then
--     allocates α″ := ★ (`ν-step`, `antiR₁⁺`), then runs `(Vr •) ⟨ cR ⟩`
--     to a value U (`ℰ-runR`).  At a clause of the target's left-only
--     clause (new left name α, entry E) the left takes `β-∀•`, and the
--     rest is read at the replay world over the store after the
--     allocation (`ℰ-stepReplay`), by the core (`Core`), which chooses
--     the clause's tag.
--   * The core's world change (`ℰ-world`): two worlds that differ only
--     in pointwise equal tags and in their (unique) prefixes relate the
--     same terms.  The replay world of the goal is the hypothesis's
--     `pairW` world in this sense, when the goal's tag is the
--     hypothesis's (`takeAny`: the hypothesis's new right name is the
--     reserved α″).
--   * The core (`Assemble`, `coreFrom`): the hypothesis's pair clause
--     at the replay world before α (new names α and α″, the pair entry
--     E sealed by α″ on the right, `pairEntryOf`) gives the tag t; the
--     goal's tag is t, and the bodies' casts are bound around the
--     clause (`ℰ-bind₂ᵀ`), with the induction hypothesis at `c₁`
--     against `c₁′` from `pair Φs` to `gonly Φt` (`r₂`), read back at
--     `only Φt` (`toGonly`, `𝒱-ren`).  What the bodies' hypotheses
--     need is the record `Ob`; `case6R′` is case 6 from `Ob` at every
--     clause.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _≤′_; ≤′-refl;
  s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤′⇒≤; ≤⇒≤′;
  n≤1+n; m≤n+m; +-monoʳ-≤; <⇒≤; 1+n≰n)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)

import Data.List as L
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import TyStore using (TyStore)
open import Consistency
import Coercion as C
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; rename⇝; SealEnv; sealed⁺;
  keepˢ; ν̅ᵐ; ν̅ᶜ_; _⊢♯_; renameᵐ⇝) renaming (_∷_ to _∷ˢ_)
open import CastTerms using (Term; Value; _⟨_⟩; _•; ν:=_∙_⟨_⟩; _《_》;
  all; renameᵗᵐ)
open import Reduction using (StoreChanges; StoreChange; bind; keep; []; _∷_;
  applyStores; _—→_; _—→[_]_; β-ν̅; β-∀•; ν-step; pure-step)
open import proof.Reduction.Determinism using (det)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  renameᵗ-id)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_; none; more)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.WorldProps using (⊒-trans; onlyW⊒; steps; ∘↪-idˡ;
  ∘↪-idʳ)
open import proof.LR.InterpProps using (ℰᵍ-map; ℰᵍ-≡; _≈ᴵ_; ↑ᴵ-resp;
  𝒱-resp; Typedᴿ-resp)
open import proof.LR.Monotone using (𝒱≤-cast)
open import proof.LR.Expression using (ℰ-stepR; ℰ-bind₂ᵀ)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (PreB; pre-typed; PreB-↑)
open import proof.LR.Replay using (replayW; replayPre; replay-⊒;
  Prefix-≤; Prefix-unique)
open import proof.LR.PrecisionSubst using (CRen; ρl; ρr; ren↔; renOnly;
  renᵖ)
open import proof.LR.SubstLemma using (from; 𝒱-ren; RenI; RenI-↑)
open import proof.LR.CastLemma using (CastCase; CastHyp; CastHyp-↑; sL;
  eL; sR; eR; σR; νCL; νR; νCR; castˢ; srcI; only≢★; only→𝒱; ℰ-runR;
  RunB; RStage; r≺; r≻; arrW; arrE; arrTags; arrOk; antiR₁⁺; AllocB;
  ℰ-stepReplay; ℰ-conv; 𝒱-at)
open import proof.TypeSafety.InstValue using (inst-cast-value)

------------------------------------------------------------------------
-- Worlds that differ in equal tags and in their prefixes
------------------------------------------------------------------------

private
  -- a world rebuilt with other tags and another prefix
  reW : (w : World) → (TyVar (ΔL w) → Tag (ΔL w) (ΔR w))
    → Prefix (storeR w) (ΔR w) → World
  reW w t p = mkWorld (ΔL w) (ΔR w) t (storeR w) p (ΣR w)

-- the relation does not see how equal tags are computed, nor which
-- prefix (prefixes are unique)
ℰ-world : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    {ΘL ΘR Θ} {t₁ t₂ : TyVar ΘL → Tag ΘL ΘR} {p₁ p₂ : Prefix Θ ΘR}
    {Σ : TyStore Θ}
  → (∀ X → t₁ X ≡ t₂ X)
  → ∀ {δ : Interp Δ Δ′ ΘL ΘR} {Ml Mr}
  → ℰ d n q (mkWorld ΘL ΘR t₁ Θ p₁ Σ) δ Ml Mr
  → ℰ d n q (mkWorld ΘL ΘR t₂ Θ p₂ Σ) δ Ml Mr
ℰ-world d n q {p₁ = p₁} {p₂} tt r with Prefix-unique p₁ p₂
ℰ-world ≺ n q {p₁ = p₁} {.p₁} tt (inj₁ x) | refl = inj₁ x
ℰ-world ≺ n q {p₁ = p₁} {.p₁} tt (inj₂ (inj₁ x)) | refl = inj₂ (inj₁ x)
ℰ-world ≺ n q {p₁ = p₁} {.p₁} tt
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags , ok , a)))
    | refl =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags ,
    (λ X → trans (ok X) (cong (renameTag _ ρ) (tt X))) , a))
ℰ-world ≻ n q {p₁ = p₁} {.p₁} tt (inj₁ x) | refl = inj₁ x
ℰ-world ≻ n q {p₁ = p₁} {.p₁} tt (inj₂ (inj₁ x)) | refl = inj₂ (inj₁ x)
ℰ-world ≻ n q {p₁ = p₁} {.p₁} tt
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags , ok , a)))
    | refl =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags ,
    (λ X → trans (ok X) (cong (renameTag _ ρ) (tt X))) , a))

-- an allocation at a store with room: it takes the reserved variable
takeAny : ∀ {Θ Δ} {A : Ty Θ} (p : Prefix Θ Δ) (q : Prefix (suc Θ) Δ)
  → Step1 p (bind A) q id↪ᵗ
takeAny pid q = ⊥-elim (1+n≰n (Prefix-≤ q))
takeAny (pres p) q with Prefix-unique (consumeᴾ p) q
takeAny (pres p) .(consumeᴾ p) | refl = take

------------------------------------------------------------------------
-- The right's two steps at the cast, and the replay at a clause
------------------------------------------------------------------------

-- a pure step, then an allocation, on the right (`β-ν̅`, `ν-step`)
alloc2 : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml : Term (ΔL w)}
    {Mr Mr₀ : Term (storeR w)} {T : Ty (storeR w)}
    {Mr′ : Term (suc (storeR w))} {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁}
    {ρ : ΔR w ↪ᵗ Δ₁}
  → Mr —→ Mr₀ → Mr₀ —→[ bind T ] Mr′
  → (st : Steps (pre w) (bind T ∷ []) p₁ ρ)
  → (∀ {s} → s ≤ n → ℰ d s q (arrW w st) (δ ↑ᴵ arrE w st) Ml Mr′)
  → ℰ d n q w δ Ml Mr
alloc2 ≺ n q w s₁ s₂ st k =
  ℰ-stepR ≺ n q w s₁
    (antiR₁⁺ ≺ q s₂ st (arrTags w _) (arrOk w _) (λ le _ → k le))
alloc2 ≻ zero q w s₁ s₂ st k = ℰ-zero ≻ q w
alloc2 ≻ (suc n) q w s₁ s₂ st k =
  ℰ-stepR ≻ n q w s₁
    (antiR₁⁺ ≻ q s₂ st (arrTags w _) (arrOk w _)
      (λ le _ → k (≤-trans le (n≤1+n n))))

-- the replay's stage is below the cast's
rstage≤ : ∀ d {k₀ n′ s m s₀ n} → RStage d k₀ n′ s → n′ ≤ m
  → RunB d k₀ m s₀ → s₀ ≤ n → s ≤ n
rstage≤ ≺ r≺ le b s₀≤n = <⇒≤ (≤-trans le (≤-trans b s₀≤n))
rstage≤ ≻ {k₀} r≻ le b s₀≤n = ≤-trans (+-monoʳ-≤ k₀ le) (≤-trans b s₀≤n)

-- the right term renamed along an embedding after the identity
ren-idˡ : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′) {w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Θ} (π : Θ ↪ᵗ storeR w) {Ml W}
  → ℰ d n q w δ Ml (renameᵗᵐ (id↪ᵗ ∘↪ π) W) → ℰ d n q w δ Ml (renameᵗᵐ π W)
ren-idˡ d n q {w} {δ} π {Ml} {W} r =
  subst (λ M → ℰ d n q w δ Ml M) (cong (λ ρ → renameᵗᵐ ρ W) (∘↪-idˡ π)) r

-- A clause of a left-only clause, after the left's step: the right's
-- run from Mr₁ is replayed at the replay world over w₁'s store.  The
-- core gives the tag; it does not depend on the replay's stage, which
-- the clause's stage fixes.
clauseFrom : ∀ d {n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    {w₁ w₂ w′₀ : World} (e₂ : w₂ ⊒ w₁) (e₀ : w′₀ ⊒ w₂) (nw : NewOnly w′₀)
    (δg : Interp Δ Δ′ (suc (ΔL w′₀)) (ΔR w′₀))
    {Ml Ml₁ : Term (suc (ΔL w′₀))} {Mr₁ : Term (storeR w₁)} {k₀}
    {χs₀ : StoreChanges (storeR w₁) (storeR w₂)} {W : Term (storeR w₂)}
  → Ml —→ Ml₁ → Mr₁ —→^ k₀ [ χs₀ ] W → Value W
  → StoreRen (ρS e₀) (applyStores χs₀ (ΣR w₁)) (ΣR w′₀)
  → (∀ {s} → RStage d k₀ n′ s → Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
       ℰ d s q (replayW (onlyW w′₀ nw t) (replayPre (⊒-trans e₀ e₂))
         (ΣR w₁)) δg Ml₁ Mr₁)
  → Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
      ℰ d n′ q (onlyW w′₀ nw t) δg Ml (renameᵗᵐ (ρS e₀) W)
clauseFrom ≺ {zero} q e₂ e₀ nw δg sl r v hR k =
  (nothing , entryᴼ nw) , ℰ-zero ≺ q _
clauseFrom ≺ {suc s} q {w′₀ = w′₀} e₂ e₀ nw δg sl r v hR k
    with k r≺
clauseFrom ≺ {suc s} q {w′₀ = w′₀} e₂ e₀ nw δg sl r v hR k
    | t , rel =
  t , ren-idˡ ≺ (suc s) q (ρS e₀)
    (ℰ-stepReplay ≺ q e₂ (⊒-trans (onlyW⊒ w′₀ nw t) e₀) δg sl r v
      (subst (λ π → StoreRen π _ _) (sym (∘↪-idˡ (ρS e₀))) hR)
      (λ { r≺ → ℰ-world ≺ s q (λ X → refl) rel }))
clauseFrom ≻ {n′} q {w′₀ = w′₀} e₂ e₀ nw δg {k₀ = k₀} sl r v hR k
    with k r≻
clauseFrom ≻ {n′} q {w′₀ = w′₀} e₂ e₀ nw δg {k₀ = k₀} sl r v hR k
    | t , rel =
  t , ren-idˡ ≻ n′ q (ρS e₀)
    (ℰ-stepReplay ≻ q e₂ (⊒-trans (onlyW⊒ w′₀ nw t) e₀) δg sl r v
      (subst (λ π → StoreRen π _ _) (sym (∘↪-idˡ (ρS e₀))) hR)
      (λ { r≻ → ℰ-world ≻ (k₀ + n′) q (λ X → refl) rel }))

------------------------------------------------------------------------
-- The skeleton
------------------------------------------------------------------------

module Skeleton {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    (c₁ : extᵐ ν ⊢ C₁ ∼ A₁)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Anv : NonVar A₁) (z : zero ∈ᵗ A₁)
    (r₁ : only Φt ⊢ A₁ ⊑ B′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr)
  where

  -- the left's body cast, and renamed into a future's scope
  cl : extᵐ (νCL h) ⊢ substᵗ (extsᵗ (δl δ)) C₁ ⇝ substᵗ (extsᵗ (δl δ)) A₁
  cl = ⌈ subst∼ (ext-SubstEnv∼ (sL h)) c₁ ⌉ˢ (keepˢ (eL h))

  clρ : ∀ {Θ} (ρ : ΔL w ↪ᵗ Θ)
    → extᵐ (renameEnv∼ ρ (νCL h))
      ⊢ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) C₁)
      ⇝ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A₁)
  clρ ρ = rename⇝ (extᵗ (toRenameᵗ ρ))
    (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νCL h))) cl

  -- the left after its step `β-∀•`, in a future
  Ml₁ : ∀ {Θ} (ρ : ΔL w ↪ᵗ Θ) → Term (suc Θ)
  Ml₁ ρ = (renameᵗᵐ ρ Vl •) ⟨ clρ ρ ⟩

  module AtNo (ne : substᵗ (σR h) B′ ≢ ★) where

    -- the right's source body in the store, and its body cast
    A₀ : Ty (suc (storeR w))
    A₀ = substᵗ (extsᵗ (σR h)) C₁′

    nvA : NonVar A₀
    nvA = substNonVar (extsᵗ (σR h)) Anv′

    zA : zero ∈ᵗ A₀
    zA = subst-∈ᵗ z′ var-∈

    cI : instᵐ (νR h) ⊢ A₀ ∼ ⇑ᵗ (substᵗ (σR h) B′)
    cI = subst-right-∼ (substᵗ-shift (σR h) B′)
      (subst∼ (inst-SubstEnv∼ (sR h)) c₁′)

    cR : ν̅ᵐ (νCR h) ⊢ A₀ ⇝ ⇑ᵗ (substᵗ (σR h) B′)
    cR = ⌈ cI ⌉ˢ (sealed⁺ ∷ˢ eR h)

    -- the right at the cast, and after its allocation
    MR : Term (storeR w)
    MR = Vr ⟨ (ν̅ᶜ_ ⦃ nvA ⦄ ⦃ zA ⦄ cR) ne ⟩

    Mr₁ : Term (suc (storeR w))
    Mr₁ = (Vr •) ⟨ cR ⟩

    stepν̅ : MR —→ (ν:= ★ ∙ Vr ⟨ cR ⟩)
    stepν̅ = β-ν̅ ⦃ Anv = nvA ⦄ ⦃ z∈A = zA ⦄ vr ne

    stepν : (ν:= ★ ∙ Vr ⟨ cR ⟩) —→[ bind ★ ] Mr₁
    stepν = ν-step vr

    -- after the allocation, at the world w₁ it arrives at
    module Alloc {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁ : ΔR w ↪ᵗ Δ₁}
        (st : Steps (pre w) (bind ★ ∷ []) p₁ ρ₁) where

      w₁ : World
      w₁ = arrW w st

      e₁ : w₁ ⊒ w
      e₁ = arrE w st

      -- the interpretation of a clause of the right's arrival
      δg : ∀ {Θ₂ Δ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂}
          {p₂ : Prefix Θ₂ Δ₂} {ρ₂} (st₂ : Steps (pre w₁) χs₀ p₂ ρ₂)
          {w′₀} (e₀ : w′₀ ⊒ arrW w₁ st₂) (nw : NewOnly w′₀)
        → Interp (suc Δ) Δ′ (suc (ΔL w′₀)) (ΔR w′₀)
      δg st₂ e₀ nw = extOnlyI (＇ zero) (entryᴼ nw)
        ((((δ ↑ᴵ e₁) ↑ᴵ arrE w₁ st₂) ↑ᴵ e₀) ↑ᴼ nw)

      -- The core, at the replay world over w₁'s store: it chooses the
      -- clause's tag, at each stage up to the cast's.
      Core : Set
      Core =
        ∀ {Θ₂ k₀} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {U : Term Θ₂}
        → Mr₁ —→^ k₀ [ χs₀ ] U → Value U
        → ∀ {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂} (st₂ : Steps (pre w₁) χs₀ p₂ ρ₂)
        → ∀ {w′₀} (e₀ : w′₀ ⊒ arrW w₁ st₂) (nw : NewOnly w′₀) {s}
        → s ≤ n
        → Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
            ℰ d s r₁ (replayW (onlyW w′₀ nw t)
                       (replayPre (⊒-trans e₀ (arrE w₁ st₂))) (ΣR w₁))
              (δg st₂ e₀ nw) (Ml₁ (ρL e₀)) Mr₁

      afterAlloc : Core
        → ∀ {Θ₂ k₀} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {U : Term Θ₂}
        → Mr₁ —→^ k₀ [ χs₀ ] U → Value U → ∀ {s₀} → s₀ ≤ n
        → ℰ d s₀ (∀⊑ Anv z r₁) w₁ (δ ↑ᴵ e₁) (Vl ⟨ C.∀ᶜ cl ⟩) Mr₁
      afterAlloc core {U = U} rest vU {s₀} s₀≤n =
        ℰ-runR d (∀⊑ Anv z r₁) w₁ (vl 《 all 》) rest vU
          (λ st₂ {m} b → only→𝒱 d m Anv z r₁ B≢★ (arrW w₁ st₂)
            (λ {w′₀} e₀ {n′} le nw →
              clause st₂ b e₀ le nw
                (clauseFrom d r₁ (arrE w₁ st₂) e₀ nw (δg st₂ e₀ nw)
                  (β-∀• (renameᵗᵐ-preserves-Value (ρL e₀) vl)) rest vU
                  (ΣR⊒ e₀)
                  (λ rs → core rest vU st₂ e₀ nw
                    (rstage≤ d rs (≤′⇒≤ le) b s₀≤n)))))
        where
        clause : ∀ {Δ₂} {p₂ : Prefix _ Δ₂} {ρ₂}
            (st₂ : Steps (pre w₁) _ p₂ ρ₂) {m} → RunB d _ m s₀
          → ∀ {w′₀} (e₀ : w′₀ ⊒ arrW w₁ st₂) {n′} (le : n′ ≤′ m)
            (nw : NewOnly w′₀)
          → Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
              ℰ d n′ r₁ (onlyW w′₀ nw t) (δg st₂ e₀ nw)
                (renameᵗᵐ (ρL e₀) (Vl ⟨ C.∀ᶜ cl ⟩) •) (renameᵗᵐ (ρS e₀) U)
          → Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
              ℰᵍ d n′ (onlyW w′₀ nw t)
                (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
                  (δg st₂ e₀ nw ↑ᴵ e′))
                (renameᵗᵐ (ρL e₀) (Vl ⟨ C.∀ᶜ cl ⟩) •) (renameᵗᵐ (ρS e₀) U)
        clause st₂ b e₀ le nw (t , r) =
          t , ℰᵍ-map d _ _
                (λ le′ w″ e′ V V′ a →
                  𝒱≤-cast d le′ (≤′-trans le′ le) r₁ w″ a) r

    -- the right's run, split into its two first steps and the rest
    fromRun : (∀ {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁}
                (st : Steps (pre w) (bind ★ ∷ []) p₁ ρ₁) → Alloc.Core st)
      → ∀ {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
      → MR —→^ K [ χs ] U → Value U
      → ℰ d n (∀⊑ Anv z r₁) w δ (Vl ⟨ C.∀ᶜ cl ⟩) MR
    fromRun core none (v 《 () 》)
    fromRun core (more s₁ rest) vU with det s₁ (pure-step stepν̅)
    fromRun core (more s₁ rest) vU | refl = fromRun₂ rest vU
      where
      fromRun₂ : ∀ {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
        → (ν:= ★ ∙ Vr ⟨ cR ⟩) —→^ K [ χs ] U → Value U
        → ℰ d n (∀⊑ Anv z r₁) w δ (Vl ⟨ C.∀ᶜ cl ⟩) MR
      fromRun₂ none ()
      fromRun₂ (more s₂ rest₂) vU₂ with det s₂ stepν
      fromRun₂ (more s₂ rest₂) vU₂ | refl
          with steps (pre w) (bind ★ ∷ [])
      fromRun₂ (more s₂ rest₂) vU₂ | refl | Δ₁ , p₁ , ρ₁ , st =
        alloc2 d n (∀⊑ Anv z r₁) w stepν̅ stepν st
          (Alloc.afterAlloc st (core st) rest₂ vU₂)

  -- the cores, at every right instance and allocation
  Cores : Set
  Cores = ∀ (ne : substᵗ (σR h) B′ ≢ ★) {Δ₁}
    {p₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁}
    (st : Steps (pre w) (bind ★ ∷ []) p₁ ρ₁) → AtNo.Alloc.Core ne st

  -- case 6 from its cores: the right's instance is not `★` (`only≢★`),
  -- and its cast reaches a value (`inst-cast-value`)
  case6 : Cores → PreB w (δr δ) (σR h) (`∀ C₁′)
    → ΣR w ⊢♯ ⌈ subst∼ (sR h) ((inst c₁′) B≢★) ⌉ˢ (eR h)
    → Typedᴿ w (substᵗ (δr δ) (`∀ C₁′)) Vr
    → ℰ d n (∀⊑ Anv z r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c₁)) Vl)
        (castˢ (eR h) (subst∼ (sR h) ((inst c₁′) B≢★)) Vr)
  case6 core preC val typed with substᵗ (σR h) B′ ≟Ty ★
  case6 core preC val typed | yes eq =
    ⊥-elim (only≢★ (σR h) r₁ Anv B≢★ eq)
  case6 core preC val typed | no ne
      with inst-cast-value ⦃ AtNo.nvA ne ⦄ ⦃ AtNo.zA ne ⦄ vr
             (pre-typed preC typed) val
  case6 core preC val typed | no ne | K , Θ′ , χs , U , run , vU =
    AtNo.fromRun ne (core ne) run vU

------------------------------------------------------------------------
-- The hypothesis's new names
------------------------------------------------------------------------

-- the pair clause of `∀⊑∀`
allPair-of : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → 𝒱 d n (∀⊑∀ p) w δ Vl Vr → allPair d n p w δ Vl Vr
allPair-of ≺ n p w a = a
allPair-of ≻ n p w a = a

-- the right values of a left-only entry have type `★`
rightStar : ∀ {ΘL ΘR} (Ys : L.List (Wrap ΘR)) (c : Desc ΘL ΘR)
  → RightStar Ys c → repR Ys c ≡ ★
rightStar L.[] (desc p env envR) refl = refl
rightStar (rseal Y L.∷ Ys) c ()
rightStar (rtag Y L.∷ Ys) c r = refl

-- a left-only entry, sealed by β on the right: the entry of the new
-- pair (α, β), β bound to `★`
pairEntryOf : ∀ {ΘL ΘR} (β : TyVar ΘR) {E : Entry (suc ΘL) ΘR}
  → OnlyEntry E → Entry (suc ΘL) ΘR
pairEntryOf β (only-entry {Xs = Xs} {Ys} {c} wf rs) =
  seals zero Xs (rseal β L.∷ Ys) c

pairEntryOf-ok : ∀ {ΘL ΘR} (β : TyVar ΘR) {E : Entry (suc ΘL) ΘR}
  (o : OnlyEntry E) → PairEntry β ★ (pairEntryOf β o)
pairEntryOf-ok β (only-entry {Ys = Ys} {c} wf rs) =
  pair-entry wf (rightStar Ys c rs)

------------------------------------------------------------------------
-- The core, from the hypothesis's pair clause and the induction
-- hypothesis at the bodies
------------------------------------------------------------------------

module Assemble {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    (c₁ : extᵐ ν ⊢ C₁ ∼ A₁)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : pair Φs ⊢ C₁ ⊑ C₁′) (Anv : NonVar A₁) (z : zero ∈ᵗ A₁)
    (r₁ : only Φt ⊢ A₁ ⊑ B′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr)
    (hyp : 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr)
  where

  open Skeleton c₁ c₁′ B≢★ d n Anv z r₁ w h vl vr

  -- the target at the bodies: X left-only against the orphan Y, the
  -- variable of the right's `inst`
  toGonly : CRen (only Φt) (gonly Φt)
  ρl toGonly X = X
  ρr toGonly Y = suc Y
  ren↔ toGonly (↔-only x) = ↔-gonly x
  renOnly toGonly only-here = only-gonly-here
  renOnly toGonly (only-only o) = only-gonly o

  r₂ : gonly Φt ⊢ A₁ ⊑ ⇑ᵗ B′
  r₂ = subst (λ A → gonly Φt ⊢ A ⊑ ⇑ᵗ B′) (renameᵗ-id A₁)
    (renᵖ toGonly r₁)

  -- a clause of the right's arrival, after the allocation st
  module AtClause (ne : substᵗ (σR h) B′ ≢ ★)
      {Δ₁} {pr₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁ : ΔR w ↪ᵗ Δ₁}
      (st : Steps (pre w) (bind ★ ∷ []) pr₁ ρ₁)
      {Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂}
      {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
      (st₂ : Steps (pre (arrW w st)) χs₀ p₂ ρ₂)
      {w′₀} (e₀ : w′₀ ⊒ arrW (arrW w st) st₂) (nw : NewOnly w′₀)
      {s} (s≤n : s ≤ n)
    where

    open AtNo ne
    open Alloc st

    ρ : ΔL w ↪ᵗ ΔL w′₀
    ρ = ρL e₀

    -- the clause's world over the cast's store, a future of w
    E : w′₀ ⊒ w
    E = ⊒-trans e₀ (⊒-trans (arrE w₁ st₂) e₁)

    R₀ : World
    R₀ = replayW w′₀ (replayPre E) (ΣR w)

    E₀ : R₀ ⊒ w
    E₀ = replay-⊒ E

    -- the store after the allocation, in the clause's scope, and the
    -- allocated name
    P₁ : Prefix (suc (storeR w)) (ΔR w′₀)
    P₁ = replayPre (⊒-trans e₀ (arrE w₁ st₂))

    α″ : TyVar (ΔR w′₀)
    α″ = toRenameᵗ (ιᴾ P₁) zero

    -- the hypothesis's new names: α, and α″ bound to `★`
    np : NewPair R₀
    np = newPair ★ P₁ id↪ᵗ (takeAny (replayPre E) P₁)
      (pairEntryOf α″ (only-ok nw)) (pairEntryOf-ok α″ (only-ok nw))

    δS : Interp (suc Δ) (suc Δ′) (suc (ΔL w′₀)) (ΔR w′₀)
    δS = extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) ((srcI h ↑ᴵ E₀) ↑ᴾ np)

    -- the hypothesis's clause, and its tag
    hypC : Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
      ℰᵍ d s (pairW R₀ np t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ (≤⇒≤′ s≤n)) p₁ w″ (δS ↑ᴵ e′))
        (renameᵗᵐ (ρL E₀) Vl •) (renameᵗᵐ (ρS E₀) Vr •)
    hypC = allPair-of d n p₁ w (proj₂ hyp) E₀ (≤⇒≤′ s≤n) np

    t : Tag (suc (ΔL w′₀)) (ΔR w′₀)
    t = proj₁ hypC

    W₂ : World
    W₂ = pairW R₀ np t

    ρE : ρL E₀ ≡ ρ
    ρE = trans (cong (ρ ∘↪_) (∘↪-idʳ id↪ᵗ)) (∘↪-idʳ ρ)

    inner : ℰ d s p₁ W₂ δS (renameᵗᵐ ρ Vl •) (Vr •)
    inner =
      ℰᵍ-map d s W₂
        (λ le′ w″ e′ V V′ a →
          𝒱≤-cast d (≤′-trans le′ (≤⇒≤′ s≤n)) le′ p₁ w″ a)
        (ℰᵍ-≡ {d = d} {n = s} {w = W₂}
          (cong (λ π → renameᵗᵐ π Vl •) ρE) (cong _• (renameᵗᵐ-id Vr))
          (proj₂ hypC))

    -- what the core needs besides: the casts at the bodies read at W₂
    -- through the extended interpretations
    record Ob : Set₁ where
      field
        δT : Interp (suc Δ) (suc Δ′) (suc (ΔL w′₀)) (ΔR w′₀)
        tgt : RenI toGonly (δg st₂ e₀ nw) δT
        h₂ : CastHyp (pair Φs) (gonly Φt) d W₂ δT (extᵐ ν) (instᵐ ν′)
        srcEq : δS ≈ᴵ srcI h₂
        preC₂ : PreB W₂ (δr δT) (σR h₂) C₁′
        preA₂ : PreB W₂ (δr δT) (σR h₂) (⇑ᵗ B′)
        typed : Typedᴿ W₂ (substᵗ (δr δS) C₁′) (Vr •)
        castL : ∀ {w″} (e″ : w″ ⊒ W₂) (Q : Term (ΔL w″))
          → Q ⟨ renameᵐ⇝ (ρL e″) (clρ ρ) ⟩
            ≡ castˢ (eL (CastHyp-↑ h₂ e″)) (subst∼ (sL (CastHyp-↑ h₂ e″)) c₁)
                Q
        castR : ∀ {w″} (e″ : w″ ⊒ W₂) (Q : Term (storeR w″))
          → Q ⟨ renameᵐ⇝ (ρS e″) cR ⟩
            ≡ castˢ (eR (CastHyp-↑ h₂ e″))
                (subst∼ (sR (CastHyp-↑ h₂ e″)) c₁′) Q

    -- the core from its obligations and the induction hypothesis
    coreFrom : Ob → CastCase c₁ c₁′
      → ℰ d s r₁ (replayW (onlyW w′₀ nw t) P₁ (ΣR w₁)) (δg st₂ e₀ nw)
          (Ml₁ ρ) Mr₁
    coreFrom ob ih =
      ℰ-world d s r₁ tagsEq
        (ℰ-bind₂ᵀ d s p₁ r₁ W₂ {δ₁ = δS} {δ₂ = δg st₂ e₀ nw}
          (just (cast (clρ ρ))) (just (cast cR)) typed inner
          (λ {w″} e″ {n″} n″≤s {Ql} {Qr} ql qr q tv →
            ℰ-conv d n″ r₂ r₁ w″
              (λ w‴ e‴ a → back e″ e‴ a)
              (subst₂ (ℰ d n″ r₂ w″ (δT ↑ᴵ e″)) (sym (castL e″ Ql))
                (sym (castR e″ Qr))
                (ih d n″ p₁ r₂ w″ (CastHyp-↑ h₂ e″) (PreB-↑ preC₂ e″)
                  (PreB-↑ preA₂ e″) ql qr
                  (Typedᴿ-resp C₁′ (↑ᴵ-resp srcEq e″) tv ,
                   𝒱-resp d n″ p₁ w″ (↑ᴵ-resp srcEq e″) q)))))
      where
      open Ob ob

      tagsEq : ∀ X → newTags R₀ id↪ᵗ t X ≡ newTags w′₀ id↪ᵗ t X
      tagsEq zero = refl
      tagsEq (suc X) = refl

      back : ∀ {w″} (e″ : w″ ⊒ W₂) {m w‴} (e‴ : w‴ ⊒ w″) {V V′}
        → 𝒱 d m r₂ w‴ ((δT ↑ᴵ e″) ↑ᴵ e‴) V V′
        → 𝒱 d m r₁ w‴ ((δg st₂ e₀ nw ↑ᴵ e″) ↑ᴵ e‴) V V′
      back e″ {m} {w‴} e‴ a =
        from (𝒱-ren d m toGonly r₁ w‴ (RenI-↑ (RenI-↑ tgt e″) e‴))
          (𝒱-at d m (sym (renameᵗ-id A₁)) refl r₂ (renᵖ toGonly r₁) w‴ a)

  -- the obligations, at every clause
  Obs : Set₁
  Obs = ∀ (ne : substᵗ (σR h) B′ ≢ ★) {Δ₁}
    {pr₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁}
    (st : Steps (pre w) (bind ★ ∷ []) pr₁ ρ₁)
    {Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {Δ₂}
    {p₂ : Prefix Θ₂ Δ₂} {ρ₂} (st₂ : Steps (pre (arrW w st)) χs₀ p₂ ρ₂)
    {w′₀} (e₀ : w′₀ ⊒ arrW (arrW w st) st₂) (nw : NewOnly w′₀)
    {s} (s≤n : s ≤ n)
    → AtClause.Ob ne st st₂ e₀ nw s≤n

  -- case 6 from its obligations and the induction hypothesis at the
  -- bodies
  case6R′ : Obs → CastCase c₁ c₁′ → PreB w (δr δ) (σR h) (`∀ C₁′)
    → ΣR w ⊢♯ ⌈ subst∼ (sR h) ((inst c₁′) B≢★) ⌉ˢ (eR h)
    → ℰ d n (∀⊑ Anv z r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c₁)) Vl)
        (castˢ (eR h) (subst∼ (sR h) ((inst c₁′) B≢★)) Vr)
  case6R′ obs ih preC val =
    case6
      (λ ne st rest vU st₂ e₀ nw s≤n →
        AtClause.t ne st st₂ e₀ nw s≤n ,
        AtClause.coreFrom ne st st₂ e₀ nw s≤n (obs ne st st₂ e₀ nw s≤n) ih)
      preC val (proj₁ hyp)
