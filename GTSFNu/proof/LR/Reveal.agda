module proof.LR.Reveal where

-- File Charter:
--   * The generated reveal and conceal, applied to related values, reach
--     related values in at most one step on each side, at the same stage
--     (`Lands`).  Example: `3 ⟨ α ♯ ℕ ⟩` and `3 ⟨ β ♯ ℕ ⟩`, related at a
--     paired variable, become `3` and `3` after `♭`, one step each.
--   * `Goes` states this of one conversion between two derivations, in
--     every future, and `Both` of a reveal and its conceal.
--   * How `Goes` passes through functions (`funG`) and the `∀` clauses
--     (`pairG`, `onlyG`, `deadG`).  The induction on the derivation is
--     `proof.LR.RevealSubst`.

open import Data.Fin using (zero; suc)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; zero)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong;
  cong₂)
open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; _∘↪_; renameEnv∼-preserves;
  Env∼; id↪ᵗ; wk↪ᵗ) renaming (keep to keepᵗ)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TypeSafety.Preservation using (preservation)
open import proof.TermRename using (_≈ᶜ_)
open import Coercion
open import CastTerms using (Term; Value; _·_; _•; _⟨_⟩; renameᵗᵐ; `_)
import CastTerms as CT
open import Reduction using (_—→_; _—→[_]_; keep; pure-step; ξ-·₂; β-id; β-⇒;
  β-∀•)
import Data.Vec as Vec
open import proof.LR.Precision
open import proof.LR.Relation
open import proof.LR.StoreSteps using (renameVar-∘; renameTy-∘; stay)
open import proof.LR.Expression using (MFrame; mplug; renameMFrame; ℰ-bind₂;
  ℰ-down; ℰ-keepL; ℰ-keepR; ℰ-value)
open import proof.LR.ConvSyntax using (Spot; spotᵐ; spot‼; ⟨⟩-pk; con; renₛ;
  makeConceal-rename; rev; 〖〗-rename)
open import proof.LR.ConvBase using (RConv; RSpot; renRConv; renRS; flipRS;
  revFrame; conFrame; _—→?_; stay; step)
open import proof.LR.ConvLemma using (RId; rstep; cstep; sucRC; sucRS)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Iff using (from; to)
open import proof.LR.Clauses
open import proof.LR.InterpProps using (ℰᵍ-≡)
open import proof.LR.Steps using (none)

private
  variable
    Δ Δ′ Θ Θ′ : TyCtx

------------------------------------------------------------------------
-- Generated reveals under renamings
------------------------------------------------------------------------

ren-rev : ∀ (ρ : Θ ↪ᵗ Θ′) {α : TyVar Θ} (s : Spot α) R B
  → renameᵐ⇝ ρ (rev s R B)
    ≈ᶜ rev (renₛ ρ s) (renameᵗ (toRenameᵗ ρ) R) (renameᵗ (toRenameᵗ ρ) B)
ren-rev ρ {α} s R B =
  〖〗-rename (toRenameᵗ ρ) (toRenameᵗ-injective ρ)
    (renameEnv∼-preserves ρ (spotᵐ s)) α R B (spot‼ s)

------------------------------------------------------------------------
-- The conversions
------------------------------------------------------------------------

-- a reveal or a conceal
data Pol : Set where
  rv cv : Pol

flip : Pol → Pol
flip rv = cv
flip cv = rv

-- one side's conversion at the type T, if that side converts
cvF : Pol → (rc : RConv Θ) → RSpot rc → Ty Θ → MFrame Θ
cvF rv = revFrame
cvF cv = conFrame

cvM : Pol → (rc : RConv Θ) → RSpot rc → Ty Θ → Term Θ → Term Θ
cvM b rc s T = mplug (cvF b rc s T)

ren-con : ∀ (ρ : Θ ↪ᵗ Θ′) {α : TyVar Θ} (s : Spot α) R B
  → renameᵐ⇝ ρ (con s R B)
    ≈ᶜ con (renₛ ρ s) (renameᵗ (toRenameᵗ ρ) R) (renameᵗ (toRenameᵗ ρ) B)
ren-con ρ {α} s R B =
  makeConceal-rename (toRenameᵗ ρ) (toRenameᵗ-injective ρ)
    (renameEnv∼-preserves ρ (spotᵐ s)) α R B (spot‼ s)

cvF-ren : ∀ b (ρ : Θ ↪ᵗ Θ′) rc s T {Q}
  → mplug (renameMFrame ρ (cvF b rc s T)) Q
    ≡ cvM b (renRConv ρ rc) (renRS ρ rc s) (renameᵗ (toRenameᵗ ρ) T) Q
cvF-ren rv ρ nothing s T = refl
cvF-ren rv ρ (just (α , R)) s T = ⟨⟩-pk (ren-rev ρ s R T)
cvF-ren cv ρ nothing s T = refl
cvF-ren cv ρ (just (α , R)) s T = ⟨⟩-pk (ren-con ρ s R T)

cvM-ren : ∀ b (ρ : Θ ↪ᵗ Θ′) rc s T {V}
  → renameᵗᵐ ρ (cvM b rc s T V)
    ≡ cvM b (renRConv ρ rc) (renRS ρ rc s) (renameᵗ (toRenameᵗ ρ) T)
        (renameᵗᵐ ρ V)
cvM-ren rv ρ nothing s T = refl
cvM-ren rv ρ (just c) s T = cvF-ren rv ρ (just c) s T
cvM-ren cv ρ nothing s T = refl
cvM-ren cv ρ (just c) s T = cvF-ren cv ρ (just c) s T

renRConv-∘ : ∀ {Θ₁ Θ₂ Θ₃} (π : Θ₂ ↪ᵗ Θ₃) (η : Θ₁ ↪ᵗ Θ₂) rc
  → renRConv (π ∘↪ η) rc ≡ renRConv π (renRConv η rc)
renRConv-∘ π η nothing = refl
renRConv-∘ π η (just (α , R)) =
  cong just (cong₂ _,_ (sym (renameVar-∘ π η α)) (sym (renameTy-∘ π η R)))

-- a converted function or `∀` is a value
cvVal⇒ : ∀ b (rc : RConv Θ) s {A B V} → Value V
  → Value (cvM b rc s (A ⇒ B) V)
cvVal⇒ rv nothing s v = v
cvVal⇒ rv (just c) s v = v CT.《 CT.fun 》
cvVal⇒ cv nothing s v = v
cvVal⇒ cv (just c) s v = v CT.《 CT.fun 》

cvVal∀ : ∀ b (rc : RConv Θ) s {A V} → Value V → Value (cvM b rc s (`∀ A) V)
cvVal∀ rv nothing s v = v
cvVal∀ rv (just c) s v = v CT.《 CT.all 》
cvVal∀ cv nothing s v = v
cvVal∀ cv (just c) s v = v CT.《 CT.all 》

------------------------------------------------------------------------
-- At most one step
------------------------------------------------------------------------

infix 2 _⤳_

-- at most one step, which keeps the store
data _⤳_ {Θ} : Term Θ → Term Θ → Set where
  none : ∀ {M} → M ⤳ M
  one : ∀ {M N} → M —→[ keep ] N → M ⤳ N

pure : ∀ {M N : Term Θ} → M —→ N → M ⤳ N
pure s = one (pure-step s)

pure? : ∀ {M N : Term Θ} → M —→? N → M ⤳ N
pure? stay = none
pure? (step s) = pure s

arg⤳ : ∀ {V M N : Term Θ} → Value V → M ⤳ N → V · M ⤳ V · N
arg⤳ v none = none
arg⤳ v (one s) = one (ξ-·₂ v s refl)

-- a type the conversion leaves alone, and a base type
cvId : ∀ b (rc : RConv Θ) s {T V} → RId rc T → Value V → cvM b rc s T V ⤳ V
cvId rv rc s i v = pure? (rstep rc s i v)
cvId cv rc s i v = pure? (cstep rc s i v)

cvι : ∀ b (rc : RConv Θ) s {ι V} → Value V → cvM b rc s (‵ ι) V ⤳ V
cvι rv nothing s v = none
cvι rv (just c) s v = pure (β-id v)
cvι cv nothing s v = none
cvι cv (just c) s v = pure (β-id v)

cv★ : ∀ b (rc : RConv Θ) s {V} → Value V → cvM b rc s ★ V ⤳ V
cv★ rv nothing s v = none
cv★ rv (just c) s v = pure (β-id v)
cv★ cv nothing s v = none
cv★ cv (just c) s v = pure (β-id v)

-- a converted function applied
cvApp : ∀ b (rc : RConv Θ) s {A B V U} → Value V → Value U
  → cvM b rc s (A ⇒ B) V · U
    ⤳ cvM b rc s B (V · cvM (flip b) rc (flipRS rc s) A U)
cvApp rv nothing s v u = none
cvApp rv (just c) s v u = pure (β-⇒ v u)
cvApp cv nothing s v u = none
cvApp cv (just c) s v u = pure (β-⇒ v u)

-- a converted `∀` instantiated
cvAll : ∀ b (rc : RConv Θ) s {A V} → Value V
  → cvM b rc s (`∀ A) V • ⤳ cvM b (sucRC rc) (sucRS rc s) A (V •)
cvAll rv nothing s v = none
cvAll rv (just c) s v = pure (β-∀• v)
cvAll cv nothing s v = none
cvAll cv (just c) s v = pure (β-∀• v)

typed⤳ : ∀ {w : World} {T M N} → Typedᴿ w T M → M ⤳ N → Typedᴿ w T N
typed⤳ t none = t
typed⤳ (typedᴿ T₀ eq t) (one s) = typedᴿ T₀ eq (preservation t s)

-- the expression relation, before the steps
ℰ-⤳ : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Nl Mr Nr}
  → Ml ⤳ Nl → Mr ⤳ Nr → ℰ d n p w δ Nl Nr → ℰ d n p w δ Ml Mr
ℰ-⤳ d n p w sl sr r = left d sl (right d sr r)
  where
  right : ∀ d {Ml Mr Nr} → Mr ⤳ Nr → ℰ d n p w _ Ml Nr → ℰ d n p w _ Ml Mr
  right d none r = r
  right ≺ (one s) r = ℰ-keepR ≺ n p w s r
  right ≻ (one s) r = ℰ-down ≻ (n≤1+n n) p w (ℰ-keepR ≻ n p w s r)
  left : ∀ d {Ml Nl Mr} → Ml ⤳ Nl → ℰ d n p w _ Nl Mr → ℰ d n p w _ Ml Mr
  left d none r = r
  left ≺ (one s) r = ℰ-down ≺ (n≤1+n n) p w (ℰ-keepL ≺ n p w s r)
  left ≻ (one s) r = ℰ-keepL ≻ n p w s r

------------------------------------------------------------------------
-- A conversion between two derivations
------------------------------------------------------------------------

-- both terms reach related values in at most one step
record Lands (d : Dir) (k : ℕ) {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    (w : World) (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (Ml : Term (ΔL w))
    (Mr : Term (storeR w)) : Set₁ where
  constructor lands
  field
    {Vl} : Term (ΔL w)
    {Vr} : Term (storeR w)
    toL : Ml ⤳ Vl
    toR : Mr ⤳ Vr
    valL : Value Vl
    valR : Value Vr
    rel : 𝒱 d k p w δ Vl Vr

Lands→ℰ : ∀ d k {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → Lands d k p w δ Ml Mr → ℰ d k p w δ Ml Mr
Lands→ℰ d k p w (lands sl sr vl vr r) =
  ℰ-⤳ d k p w sl sr (ℰ-value d k p w vl vr r)

-- the conversion b, at T on the left and at T′ on the right, takes values
-- related at p₁ to values related at p₂
Goes : Pol → Dir → (w : World) → RConv (ΔL w) → RConv (storeR w)
  → Ty (ΔL w) → Ty (storeR w)
  → ∀ {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} {A₁ B₁ A₂ B₂}
  → Φ₁ ⊢ A₁ ⊑ B₁ → Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)
  → Φ₂ ⊢ A₂ ⊑ B₂ → Interp Δ₂ Δ₂′ (ΔL w) (ΔR w) → Set₁
Goes b d w lc rc T T′ p₁ δ₁ p₂ δ₂ =
  ∀ k sl sr {Vl Vr} → Value Vl → Value Vr → 𝒱 d k p₁ w δ₁ Vl Vr
  → Lands d k p₂ w δ₂ (cvM b lc sl T Vl) (cvM b rc sr T′ Vr)

-- in every future
record Goesᴷ (b : Pol) (d : Dir) (w : World) (lc : RConv (ΔL w))
    (rc : RConv (storeR w)) (T : Ty (ΔL w)) (T′ : Ty (storeR w))
    {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} {A₁ B₁ A₂ B₂}
    (p₁ : Φ₁ ⊢ A₁ ⊑ B₁) (δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w))
    (p₂ : Φ₂ ⊢ A₂ ⊑ B₂) (δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)) : Set₁ where
  constructor goes
  field
    go : ∀ {w′} (e : w′ ⊒ w)
      → Goes b d w′ (renRConv (ρL e) lc) (renRConv (ρS e) rc)
          (renameᵗ (toRenameᵗ (ρL e)) T) (renameᵗ (toRenameᵗ (ρS e)) T′)
          p₁ (δ₁ ↑ᴵ e) p₂ (δ₂ ↑ᴵ e)

open Goesᴷ public

-- the reveal, from p under δs to r under δt, and the conceal back
record Both (d : Dir) (w : World) (lc : RConv (ΔL w)) (rc : RConv (storeR w))
    (T : Ty (ΔL w)) (T′ : Ty (storeR w))
    {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} {A₁ B₁ A₂ B₂}
    (p : Φ₁ ⊢ A₁ ⊑ B₁) (δs : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w))
    (r : Φ₂ ⊢ A₂ ⊑ B₂) (δt : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)) : Set₁ where
  constructor both
  field
    reveal : Goesᴷ rv d w lc rc T T′ p δs r δt
    conceal : Goesᴷ cv d w lc rc T T′ r δt p δs

open Both public

module _ {d : Dir} {w : World} {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
    {Φ₂ : Corr Δ₂ Δ₂′} {A₁ B₁ A₂ B₂} {p : Φ₁ ⊢ A₁ ⊑ B₁}
    {r : Φ₂ ⊢ A₂ ⊑ B₂} where

  Goes-≡ : ∀ {b} {lc lc′ rc rc′ T U T′ U′}
      {δ₁ γ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ γ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → lc ≡ lc′ → rc ≡ rc′ → T ≡ U → T′ ≡ U′ → δ₁ ≡ γ₁ → δ₂ ≡ γ₂
    → Goes b d w lc rc T T′ p δ₁ r δ₂ → Goes b d w lc′ rc′ U U′ p γ₁ r γ₂
  Goes-≡ refl refl refl refl refl refl g = g

  Both-≡ : ∀ {lc lc′ rc rc′ T U T′ U′}
      {δ₁ γ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ γ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → lc ≡ lc′ → rc ≡ rc′ → T ≡ U → T′ ≡ U′ → δ₁ ≡ γ₁ → δ₂ ≡ γ₂
    → Both d w lc rc T T′ p δ₁ r δ₂ → Both d w lc′ rc′ U U′ p γ₁ r γ₂
  Both-≡ refl refl refl refl refl refl g = g

module _ {d : Dir} {w w′ : World} (e : w′ ⊒ w) {lc rc T T′} where

  Goesᴷ-↑ : ∀ {b} {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′}
      {A₁ B₁ A₂ B₂}
      {p : Φ₁ ⊢ A₁ ⊑ B₁} {r : Φ₂ ⊢ A₂ ⊑ B₂} {δ₁ δ₂}
    → Goesᴷ b d w lc rc T T′ p δ₁ r δ₂
    → Goesᴷ b d w′ (renRConv (ρL e) lc) (renRConv (ρS e) rc)
        (renameᵗ (toRenameᵗ (ρL e)) T) (renameᵗ (toRenameᵗ (ρS e)) T′)
        p (δ₁ ↑ᴵ e) r (δ₂ ↑ᴵ e)
  Goesᴷ-↑ {b} {p = p} {r} {δ₁} {δ₂} g = goes λ e′ →
    Goes-≡ {p = p} {r} {b} (renRConv-∘ (ρL e′) (ρL e) lc)
        (renRConv-∘ (ρS e′) (ρS e) rc)
      (sym (renameTy-∘ (ρL e′) (ρL e) T)) (sym (renameTy-∘ (ρS e′) (ρS e) T′))
      (sym (↑ᴵ-trans δ₁ e′ e)) (sym (↑ᴵ-trans δ₂ e′ e))
      (go g (⊒-trans e′ e))

  Both-↑ : ∀ {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′}
      {A₁ B₁ A₂ B₂} {p : Φ₁ ⊢ A₁ ⊑ B₁} {r : Φ₂ ⊢ A₂ ⊑ B₂} {δ₁ δ₂}
    → Both d w lc rc T T′ p δ₁ r δ₂
    → Both d w′ (renRConv (ρL e) lc) (renRConv (ρS e) rc)
        (renameᵗ (toRenameᵗ (ρL e)) T) (renameᵗ (toRenameᵗ (ρS e)) T′)
        p (δ₁ ↑ᴵ e) r (δ₂ ↑ᴵ e)
  Both-↑ (both g h) = both (Goesᴷ-↑ g) (Goesᴷ-↑ h)

------------------------------------------------------------------------
-- Through the clauses
------------------------------------------------------------------------

module _ (b : Pol) {d : Dir} {w : World} {lc : RConv (ΔL w)}
    {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′}
    {rc : RConv (storeR w)} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} where

  -- the converted terms related in w, converted after a run
  ℰ-conv : ∀ n {A₁ B₁ A₂ B₂} (p₁ : Φ₁ ⊢ A₁ ⊑ B₁) (p₂ : Φ₂ ⊢ A₂ ⊑ B₂)
      {T T′} sl sr {Ml Mr}
    → Goesᴷ b d w lc rc T T′ p₁ δ₁ p₂ δ₂
    → ℰ d n p₁ w δ₁ Ml Mr
    → ℰ d n p₂ w δ₂ (cvM b lc sl T Ml) (cvM b rc sr T′ Mr)
  ℰ-conv n p₁ p₂ {T} {T′} sl sr g r =
    ℰ-bind₂ d n p₁ p₂ w {δ₁ = δ₁} {δ₂} (cvF b lc sl T) (cvF b rc sr T′) r
      (λ e {k} le ql qr q →
        ℰᵍ-≡ (sym (cvF-ren b (ρL e) lc sl T))
          (sym (cvF-ren b (ρS e) rc sr T′))
          (Lands→ℰ d k p₂ _ (go g e k _ _ ql qr q)))

funG : ∀ b {d w lc rc T T′ U U′}
    {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′}
    {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂}
    (p₁ : Φ₁ ⊢ A₁ ⊑ B₁) (q₁ : Φ₁ ⊢ C₁ ⊑ D₁) (p₂ : Φ₂ ⊢ A₂ ⊑ B₂)
    (q₂ : Φ₂ ⊢ C₂ ⊑ D₂) {δ₁ δ₂}
  → Goesᴷ (flip b) d w lc rc T T′ p₂ δ₂ p₁ δ₁
  → (∀ {w′} (e : w′ ⊒ w) s {V} → Typedᴿ w′ (substᵗ (δr (δ₂ ↑ᴵ e)) B₂) V
       → Typedᴿ w′ (substᵗ (δr (δ₁ ↑ᴵ e)) B₁)
           (cvM (flip b) (renRConv (ρS e) rc) s
             (renameᵗ (toRenameᵗ (ρS e)) T′) V))
  → Goesᴷ b d w lc rc U U′ q₁ δ₁ q₂ δ₂
  → ∀ k sl sr {Vl Vr} → Value Vl → Value Vr → funRel d k p₁ q₁ w δ₁ Vl Vr
  → funRel d k p₂ q₂ w δ₂ (cvM b lc sl (T ⇒ U) Vl) (cvM b rc sr (T′ ⇒ U′) Vr)
funG b {d} {w} {lc} {rc} {T} {T′} {U} {U′} p₁ q₁ p₂ q₂ {δ₁} {δ₂} arg argT res k
    sl sr {Vl} {Vr} vl vr f =
  from (fun⇔ d k p₂ q₂ w) clause
  where
  clause : Fun d k p₂ q₂ w δ₂ (cvM b lc sl (T ⇒ U) Vl)
    (cvM b rc sr (T′ ⇒ U′) Vr)
  clause {w′} e {j} lt Wl Wr wl wr a tW
      with go arg e j (flipRS _ (renRS (ρL e) lc sl))
             (flipRS _ (renRS (ρS e) rc sr)) wl wr a
  clause {w′} e {j} lt Wl Wr wl wr a tW | lands toL toR ul ur a′ =
    ℰᵍ-≡ (sym (cong (_· Wl) (cvM-ren b (ρL e) lc sl (T ⇒ U))))
      (sym (cong (_· Wr) (cvM-ren b (ρS e) rc sr (T′ ⇒ U′))))
      (ℰ-⤳ d (suc j) q₂ w′ (cvApp b _ _ vl′ wl) (cvApp b _ _ vr′ wr)
        (ℰ-conv b (suc j) q₁ q₂ _ _ (Goesᴷ-↑ e res)
          (ℰ-⤳ d (suc j) q₁ w′ (arg⤳ vl′ toL) (arg⤳ vr′ toR)
            (to (fun⇔ d k p₁ q₁ w) f e lt _ _ ul ur a′
              (typed⤳ (argT e _ tW) toR)))))
    where
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr

-- the body of a `∀`: its bound variable is a new left name, and in the
-- pair clauses a new right one
module _ (b : Pol) {d : Dir} {w : World} {lc : RConv (ΔL w)}
    {rc : RConv (storeR w)} {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
    {Φ₂ : Corr Δ₂ Δ₂′} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} where

  pairG : ∀ {T T′ A₁ B₁ A₂ B₂} (p₁ : pair Φ₁ ⊢ A₁ ⊑ B₁)
      (p₂ : pair Φ₂ ⊢ A₂ ⊑ B₂)
    → (∀ {w′} (e : w′ ⊒ w) np t → Goesᴷ b d (pairW w′ np t)
         (sucRC (renRConv (ρL e) lc)) (sucRC (renRConv (ρS e) rc))
         (renameᵗ (extᵗ (toRenameᵗ (ρL e))) T)
         (renameᵗ (extᵗ (toRenameᵗ (ρS e))) T′)
         p₁ (extPairI (entryᴺ np) (＇ βᴺ np) ((δ₁ ↑ᴵ e) ↑ᴾ np))
         p₂ (extPairI (entryᴺ np) (＇ βᴺ np) ((δ₂ ↑ᴵ e) ↑ᴾ np)))
    → ∀ k sl sr {Vl Vr} → Value Vl → Value Vr → allPair d k p₁ w δ₁ Vl Vr
    → allPair d k p₂ w δ₂ (cvM b lc sl (`∀ T) Vl) (cvM b rc sr (`∀ T′) Vr)
  pairG {T} {T′} p₁ p₂ body k sl sr {Vl} {Vr} vl vr f =
    from (pair⇔ d k p₂ w) clause
    where
    clause : Pair d k p₂ w δ₂ (cvM b lc sl (`∀ T) Vl)
      (cvM b rc sr (`∀ T′) Vr)
    clause e {n′} le np with to (pair⇔ d k p₁ w) f e le np
    clause e {n′} le np | t , r = t ,
      ℰᵍ-≡ (sym (cong _• (cvM-ren b (ρL e) lc sl (`∀ T))))
        (sym (cong _• (cvM-ren b (ρS e) rc sr (`∀ T′))))
        (ℰ-⤳ d n′ p₂ _
          (cvAll b _ _ (renameᵗᵐ-preserves-Value (ρL e) vl))
          (cvAll b _ _ (renameᵗᵐ-preserves-Value (ρS e) vr))
          (ℰ-conv b n′ p₁ p₂ _ _ (body e np t) r))

  deadG : ∀ {T A₁ A₂} (p₁ : dead Φ₁ ⊢ A₁ ⊑ ★) (p₂ : dead Φ₂ ⊢ A₂ ⊑ ★)
    → (∀ {w′} (e : w′ ⊒ w) np t → Goesᴷ b d (pairW w′ np t)
         (sucRC (renRConv (ρL e) lc)) nothing
         (renameᵗ (extᵗ (toRenameᵗ (ρL e))) T) ★
         p₁ (extOnlyI (entryᴺ np) ((δ₁ ↑ᴵ e) ↑ᴾ np))
         p₂ (extOnlyI (entryᴺ np) ((δ₂ ↑ᴵ e) ↑ᴾ np)))
    → ∀ k sl {Vl Vr} → Value Vl → allDead d k p₁ w δ₁ Vl Vr
    → allDead d k p₂ w δ₂ (cvM b lc sl (`∀ T) Vl) Vr
  deadG {T} p₁ p₂ body k sl {Vl} {Vr} vl f =
    from (dead⇔ d k p₂ w) clause
    where
    clause : Dead d k p₂ w δ₂ (cvM b lc sl (`∀ T) Vl) Vr
    clause e {n′} le np with to (dead⇔ d k p₁ w) f e le np
    clause e {n′} le np | t , r = t ,
      ℰᵍ-≡ (sym (cong _• (cvM-ren b (ρL e) lc sl (`∀ T)))) (off b)
        (ℰ-⤳ d n′ p₂ _ (cvAll b _ _ (renameᵗᵐ-preserves-Value (ρL e) vl))
          none (ℰ-conv b n′ p₁ p₂ _ tt (body e np t) r))
      where
      -- the right does not convert
      off : ∀ b {M : Term Θ} → cvM b nothing tt ★ M ≡ M
      off rv = refl
      off cv = refl

  onlyG : ∀ {T T′ A₁ B₁ A₂ B₂} → NonVar A₁ → zero ∈ᵗ A₁ → NonVar A₂
    → zero ∈ᵗ A₂ → (p₁ : only Φ₁ ⊢ A₁ ⊑ B₁) (p₂ : only Φ₂ ⊢ A₂ ⊑ B₂)
    → (∀ {w′} (e : w′ ⊒ w) no t → Goesᴷ b d (leftW w′ t)
         (sucRC (renRConv (ρL e) lc)) (renRConv (ρS e) rc)
         (renameᵗ (extᵗ (toRenameᵗ (ρL e))) T)
         (renameᵗ (toRenameᵗ (ρS e)) T′)
         p₁ (extOnlyI (entryᴼ no) ((δ₁ ↑ᴵ e) ↑ᴼ no))
         p₂ (extOnlyI (entryᴼ no) ((δ₂ ↑ᴵ e) ↑ᴼ no)))
    → ∀ k sl sr {Vl Vr} → Value Vl → allOnly d k p₁ w δ₁ Vl Vr
    → allOnly d k p₂ w δ₂ (cvM b lc sl (`∀ T) Vl) (cvM b rc sr T′ Vr)
  onlyG {T} {T′} a₁ z₁ a₂ z₂ p₁ p₂ body k sl sr {Vl} {Vr} vl f =
    from (only⇔ d k a₂ z₂ p₂ w) clause
    where
    clause : Only d k p₂ w δ₂ (cvM b lc sl (`∀ T) Vl) (cvM b rc sr T′ Vr)
    clause e {n′} le no with to (only⇔ d k a₁ z₁ p₁ w) f e le no
    clause e {n′} le no | t , r = t ,
      ℰᵍ-≡ (sym (cong _• (cvM-ren b (ρL e) lc sl (`∀ T))))
        (sym (cvM-ren b (ρS e) rc sr T′))
        (ℰ-⤳ d n′ p₂ _ (cvAll b _ _ (renameᵗᵐ-preserves-Value (ρL e) vl))
          none (ℰ-conv b n′ p₁ p₂ _ _ (body e no t) r))
