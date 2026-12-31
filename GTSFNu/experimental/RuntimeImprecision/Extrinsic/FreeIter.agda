module experimental.RuntimeImprecision.Extrinsic.FreeIter where

-- File Charter:
--   * `proof.LR.FreeIter` over runtime imprecision: the free theorem of
--     `∀X. (X ⇒ X) ⇒ X ⇒ X` for compiled programs (`iter-rel`, `iter-id`
--     and `iter-double`).

open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤′_)
open import Data.Nat.Properties using (+-commutativeSemigroup)
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup
  using (interchange)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym)
open import Types
open import Primitives using (κℕ; addℕ; δ-add)
open import Consistency using (Env∼; X♯; _‼_; toRenameᵗ; flipᵐ)
open import Coercion using (_♯_; _♭_; _↦_; 〖_,_↑_〗♯; ♯-↦; ♯-seal; ♯-unseal)
open import CastTerms hiding (subst)
open import TermCtx using (Z)
open import Reduction
open import Elaborate using (tyApp; compileᴱ)
import GradualTerms as G
open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)
open import proof.LR.Precision
open import proof.LR.Frame
open import proof.LR.Relation using (≺; ≻)
open import proof.LR.SubstLemma using (to; from)
open import proof.LR.Observe using (PRel; rel; relRen; relDown; Returnsᴿ)
open import proof.LR.FreeTheorems using (IsTy; isTy-ren; isTy-≡; IsTm;
  isTm-ren; isTm-value; ∅⊢_⦂_; isTm-typed; Rel∞; X; tyArg; tmArg; Xᵖ; Exactly;
  exactly)
open import proof.LR.FreeIter using (IterTy)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import experimental.RuntimeImprecision.Extrinsic.Clauses using (Fun; fun⇔)
open import experimental.RuntimeImprecision.Extrinsic.Expression
open import experimental.RuntimeImprecision.Extrinsic.Guarantee using (w₀;
  reflℰ)
open import experimental.RuntimeImprecision.Extrinsic.Observe
open import experimental.RuntimeImprecision.Extrinsic.FreeTheorems

private
  variable
    Δ Δ′ : TyCtx

-- s and s′ take R-related values to R-related results
Preserves : PRel → Term 0 → Term 0 → Set₁
Preserves R s s′ = ∀ d k w {S : Term (ΔL w)} {S′ : Term (storeR w)} {V V′}
  → IsTm s S → IsTm s′ S′ → Value V → Value V′ → rel R k V V′
  → 𝒪 d k w R (S · V) (S′ · V′)

-- a pure step on each side
ℰ-pure : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml′ Mr Mr′}
  → Ml —→ Ml′ → Mr —→ Mr′
  → ℰ d n p w δ Ml′ Mr′ → ℰ d (suc n) p w δ Ml Mr
ℰ-pure ≺ n p w sl sr r = ℰ-stepL ≺ n p w sl (ℰ-stepR ≺ n p w sr r)
ℰ-pure ≻ n p w sl sr r = ℰ-stepL ≻ (suc n) p w sl (ℰ-stepR ≻ n p w sr r)

module Iterᴾ (R : PRel) {F : Term 0} {T T′ : Ty 0} {s s′ z z′ : Term 0}
    (vs : Value s) (vs′ : Value s′) (ts′ : ∅⊢ s′ ⦂ (T′ ⇒ T′))
    (hs : Preserves R s s′)
    (vz : Value z) (vz′ : Value z′) (tz′ : ∅⊢ z′ ⦂ T′)
    (rz : Rel∞ R z z′) where

  fᵖ : pair [] ⊢ X ⇒ X ⊑ X ⇒ X
  fᵖ = ⇒⊑⇒ Xᵖ Xᵖ

  p : pair [] ⊢ IterTy ⊑ IterTy
  p = ⇒⊑⇒ fᵖ fᵖ

  -- the step functions, unsealing the argument and sealing the result,
  -- are related at X ⇒ X
  step𝒱 : ∀ d k {w : World} {δ : Interp 1 1 (ΔL w) (ΔR w)} {α α′ S S′}
      {T₁ T₂ T₁′ T₂′} {μ : Env∼ (ΔL w)} {ν : Env∼ (storeR w)}
      {m₁ : flipᵐ μ ‼ α ≡ X♯} {m₂ : μ ‼ α ≡ X♯}
      {n₁ : flipᵐ ν ‼ α′ ≡ X♯} {n₂ : ν ‼ α′ ≡ X♯}
    → At T T′ R w δ zero zero α α′
    → IsTy T T₁ → IsTy T T₂ → IsTy T′ T₁′ → IsTy T′ T₂′
    → IsTm s S → IsTm s′ S′
    → 𝒱 d k fᵖ w δ
        (S ⟨ _♭_ {μ = flipᵐ μ} α T₁ ⦃ m₁ ⦄ ↦ _♯_ {μ = μ} α T₂ ⦃ m₂ ⦄ ⟩)
        (S′ ⟨ _♭_ {μ = flipᵐ ν} α′ T₁′ ⦃ n₁ ⦄
              ↦ _♯_ {μ = ν} α′ T₂′ ⦃ n₂ ⦄ ⟩)
  step𝒱 d k {w} {δ} {α} {α′} {S} {S′} {T₁} {T₂} {T₁′} {T₂′} {μ} {ν} {m₁} {m₂}
      {n₁} {n₂} h t₁ t₂ t₁′ t₂′ is is′ =
    from (fun⇔ d k Xᵖ Xᵖ w {δ} {L} {L′}) body
    where
    L : Term (ΔL w)
    L = S ⟨ _♭_ {μ = flipᵐ μ} α T₁ ⦃ m₁ ⦄ ↦ _♯_ {μ = μ} α T₂ ⦃ m₂ ⦄ ⟩

    L′ : Term (storeR w)
    L′ = S′ ⟨ _♭_ {μ = flipᵐ ν} α′ T₁′ ⦃ n₁ ⦄
                ↦ _♯_ {μ = ν} α′ T₂′ ⦃ n₂ ⦄ ⟩

    body : Fun d k Xᵖ Xᵖ w δ L L′
    body {w′} e {j} j<k Wl Wr vl vr rv tv =
      ℰ-pure d j Xᵖ w′ {δ ↑ᴵ e}
        (β-⇒ (isTm-value (isTm-ren (ρL e) is) vs) vl)
        (β-⇒ (isTm-value (isTm-ren (ρS e) is′) vs′) vr)
        (ℰᵍ-bind₂ d j w′ Xᵖ {δ ↑ᴵ e} (just (cast _)) (just (cast _)) applied
          (λ { {w″} e₁ {n₁} le₁ v v′ (lift q) →
            ℰ-sealed d n₁ ↔-here ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e₁ (At-↑ e h))
              (isTy-ren _ (isTy-ren _ t₂)) (isTy-ren _ (isTy-ren _ t₂′))
              v v′ q }))
      where
      applied : ∀ {μ₁ : Env∼ (ΔL w′)} {ν₁ : Env∼ (storeR w′)}
            {o : μ₁ ‼ toRenameᵗ (ρL e) α ≡ X♯}
            {o′ : ν₁ ‼ toRenameᵗ (ρS e) α′ ≡ X♯}
        → 𝒪 d j w′ R
            (renameᵗᵐ (ρL e) S
              · (Wl ⟨ _♭_ {μ = μ₁} _ (renameᵗ (toRenameᵗ (ρL e)) T₁)
                        ⦃ o ⦄ ⟩))
            (renameᵗᵐ (ρS e) S′
              · (Wr ⟨ _♭_ {μ = ν₁} _ (renameᵗ (toRenameᵗ (ρS e)) T₁′)
                        ⦃ o′ ⦄ ⟩))
      applied =
        𝒪-bind d j w′ R (app₂ _ (isTm-value (isTm-ren (ρL e) is) vs) ∷ [])
          (app₂ _ (isTm-value (isTm-ren (ρS e) is′) vs′) ∷ [])
          (unseal d j ↔-here ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e h) (isTy-ren _ t₁)
            (isTy-ren _ t₁′) vl vr rv)
          (λ { {w″} e₁ {n₁} le₁ v v′ (lift q) →
            hs d n₁ w″ (isTm-ren (ρL e₁) (isTm-ren (ρL e) is))
              (isTm-ren (ρS e₁) (isTm-ren (ρS e) is′)) v v′ q })

  -- the right step function is typed at X ⇒ X
  step-typed : ∀ {w : World} {δ : Interp 1 1 (ΔL w) (ΔR w)} {α α′ S′ T₁ T₂}
      {ν : Env∼ (storeR w)} {n₁ : flipᵐ ν ‼ α′ ≡ X♯} {n₂ : ν ‼ α′ ≡ X♯}
    → At T T′ R w δ zero zero α α′ → IsTm s′ S′ → IsTy T′ T₁ → IsTy T′ T₂
    → Typedᴿ w (δr δ zero ⇒ δr δ zero)
        (S′ ⟨ _♭_ {μ = flipᵐ ν} α′ T₁ ⦃ n₁ ⦄ ↦ _♯_ {μ = ν} α′ T₂ ⦃ n₂ ⦄ ⟩)
  step-typed {α′ = α′} h is′ t₁ t₂
      with isTy-≡ t₁ (boundA h) | isTy-≡ t₂ (boundA h)
  step-typed {w} {α′ = α′} h is′ t₁ t₂ | refl | refl =
    typedᴿ (＇ α′ ⇒ ＇ α′) (cong (λ A → A ⇒ A) (rightA h))
      (⊢⟨⟩ (isTm-typed is′ (cong (λ A → A ⇒ A) (boundA h)) ts′) (_ ↦ _)
        (♯-↦ (♯-unseal (storeA h)) (♯-seal (storeA h))))

  iter𝒪 : (∀ d n → ℰ d n (∀⊑∀ p) w₀ closedI F F)
    → ∀ d n
    → 𝒪 d n w₀ R (tyApp F IterTy T · s · z) (tyApp F IterTy T′ · s′ · z′)
  iter𝒪 hF d =
    atPair T T′ R R p (app₁ s ∷ app₁ z ∷ []) (app₁ s′ ∷ app₁ z′ ∷ [])
      _ _ d K (hF d)
    where
    K : Reveals T T′ R R p (app₁ s ∷ app₁ z ∷ []) (app₁ s′ ∷ app₁ z′ ∷ [])
      〖 zero , ⇑ᵗ T ↑ IterTy 〗♯ 〖 zero , ⇑ᵗ T′ ↑ IterTy 〗♯ d
    K {w = w} {zero} ρ ρ′ π π′ h u u′ r = 𝒪-zero d w R
    K {w = w} {suc k} ρ ρ′ π π′ {δ} h {U} {U′} u u′ r =
      𝒪-keep d k w R (ξ-·₁ (pure-step (β-⇒ u (isTm-value is vs))) refl)
        (ξ-·₁ (pure-step (β-⇒ u′ (isTm-value is′ vs′))) refl)
        (𝒪-bind d k w R (cast _ ∷ app₁ _ ∷ []) (cast _ ∷ app₁ _ ∷ [])
          (apply d k fᵖ fᵖ w {δ} {U} {U′} r (isTm-value is vs 《 fun 》)
            (isTm-value is′ vs′ 《 fun 》)
            (step𝒱 d k h (tyArg ρ π) (tyArg ρ π) (tyArg ρ′ π′) (tyArg ρ′ π′)
              is is′)
            (step-typed h is′ (tyArg ρ′ π′) (tyArg ρ′ π′)))
          second)
      where
      is = tmArg ρ π
      is′ = tmArg ρ′ π′

      second : ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ k) → ∀ {V V′}
        → Value V → Value V′ → 𝒱 d n′ fᵖ w′ (δ ↑ᴵ e) V V′ → _
      second {w′} e {zero} le g g′ q = 𝒪-zero d w′ R
      second {w′} e {suc n′} le g g′ q =
        𝒪-pure d n′ w′ R (β-⇒ g (isTm-value iz vz))
          (β-⇒ g′ (isTm-value iz′ vz′))
          (revealId d n′ ↔-here ⦃ _ ⦄ ⦃ _ ⦄ ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e h)
            (isTy-ren _ (tyArg ρ π)) (isTy-ren _ (tyArg ρ′ π′))
            (isTy-ren _ (tyArg ρ π)) (isTy-ren _ (tyArg ρ′ π′))
            g g′ q iz iz′ vz vz′ tz′ rz)
        where
        iz = isTm-ren (ρL e) (tmArg ρ π)
        iz′ = isTm-ren (ρS e) (tmArg ρ′ π′)

------------------------------------------------------------------------
-- The theorems, for compiled programs
------------------------------------------------------------------------

module _ {M : G.GTerm zero} (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ IterTy) where

  iter-rel : ∀ (R : PRel) {T T′ : Ty 0} {s s′ z z′ : Term 0} {m : ℕ}
      {χs : StoreChanges 0 m} {W : Term m}
    → Value s → Value s′ → ∅⊢ s′ ⦂ (T′ ⇒ T′) → Preserves R s s′
    → Value z → Value z′ → ∅⊢ z′ ⦂ T′ → Rel∞ R z z′
    → tyApp (compileᴱ M⊢) IterTy T · s · z —↠[ χs ] W → Value W
    → ∀ n → Returnsᴿ R n W (tyApp (compileᴱ M⊢) IterTy T′ · s′ · z′)
  iter-rel R vs vs′ ts′ hs vz vz′ tz′ rz =
    observe≺ R (Iterᴾ.iter𝒪 R vs vs′ ts′ hs vz vz′ tz′ rz (reflℰ M⊢) ≺)

  -- at the identity, every instance that returns, returns z; and then so
  -- does the instance at any other type and start value
  idᵗ : Term 0
  idᵗ = ƛ (` 0)

  iter-id : ∀ {T T′ : Ty 0} {z z′ : Term 0} {m : ℕ}
      {χs : StoreChanges 0 m} {W : Term m}
    → Value z → Value z′ → ∅⊢ z′ ⦂ T′
    → tyApp (compileᴱ M⊢) IterTy T · idᵗ · z —↠[ χs ] W → Value W
    → IsTm z W
      × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
          ((tyApp (compileᴱ M⊢) IterTy T′ · idᵗ · z′ —↠[ χs′ ] W′)
            × Value W′ × IsTm z′ W′)
  iter-id {T} {T′} {z} {z′} vz vz′ tz′ r v
      with iter-rel (Exactly z z′) {T} {T′} (ƛ _) (ƛ _) (⊢ƛ (⊢` Z)) keeps
             vz vz′ tz′ exactly r v 0
    where
    keeps : Preserves (Exactly z z′) idᵗ idᵗ
    keeps d zero w is is′ v v′ q = 𝒪-zero d w (Exactly z z′)
    keeps d (suc k) w (_ , refl) (_ , refl) v v′ q =
      𝒪-pure d k w (Exactly z z′) (β v) (β v′)
        (𝒪-value d k w (Exactly z z′) v v′ q)
  iter-id vz vz′ tz′ r v | n , χs′ , W′ , r′ , v′ , i , i′ =
    i , n , χs′ , W′ , r′ , v′ , i′

  -- iterating +1 from 0 returns n only if iterating +2 from 0 returns
  -- n + n
  add : ℕ → Term 0
  add i = ƛ (` 0 ⊕[ addℕ ] $ (κℕ i))

  Double : PRel
  rel Double k V V′ = Σ[ i ∈ ℕ ] (V ≡ $ (κℕ i) × V′ ≡ $ (κℕ (i + i)))
  relRen Double πL πR (i , refl , refl) = i , refl , refl
  relDown Double r = r

  iter-double : ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
    → tyApp (compileᴱ M⊢) IterTy (‵ `ℕ) · add 1 · $ (κℕ 0) —↠[ χs ] W
    → Value W
    → Σ[ i ∈ ℕ ] (W ≡ $ (κℕ i))
      × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ]
          (tyApp (compileᴱ M⊢) IterTy (‵ `ℕ) · add 2 · $ (κℕ 0)
            —↠[ χs′ ] $ (κℕ (i + i)))
  iter-double r v
      with iter-rel Double {‵ `ℕ} {‵ `ℕ} (ƛ _) (ƛ _)
             (⊢ƛ (⊢⊕ addℕ (⊢` Z) (⊢$ (κℕ 2)))) keeps
             ($ _) ($ _) (⊢$ (κℕ 0)) (λ k → 0 , refl , refl) r v 0
    where
    arith : ∀ i → (i + 1) + (i + 1) ≡ (i + i) + 2
    arith i = interchange i 1 i 1

    keeps : Preserves Double (add 1) (add 2)
    keeps d zero w is is′ v v′ q = 𝒪-zero d w Double
    keeps d (suc zero) w (_ , refl) (_ , refl) v v′ (i , refl , refl) =
      𝒪-pure d zero w Double (β v) (β v′) (𝒪-zero d w Double)
    keeps d (suc (suc k)) w (_ , refl) (_ , refl) v v′ (i , refl , refl) =
      𝒪-pure d (suc k) w Double (β v) (β v′)
        (𝒪-pure d k w Double (δ-⊕ δ-add) (δ-⊕ δ-add)
          (𝒪-value d k w Double ($ _) ($ _)
            (i + 1 , refl , cong (λ j → $ (κℕ j)) (sym (arith i)))))
  iter-double r v | n , χs′ , W′ , r′ , v′ , i , refl , refl =
    i , refl , n , χs′ , r′
