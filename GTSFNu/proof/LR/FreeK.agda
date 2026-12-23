module proof.LR.FreeK where

-- File Charter:
--   * The free theorem of `∀X. ∀Y. X ⇒ Y ⇒ X` for compiled programs, from
--     the relation that proves the dynamic gradual guarantee
--     (notes/one-relation.md).  Two binders, one chosen relation each.
--   * `Proxied T a M`: M is the closed term a, renamed, under zero or
--     more reflexive proxies at the closed type T.  The result is the
--     first argument under such proxies, not the argument itself: the
--     second binder's coercion, generated at the first binder's type
--     argument, does not mention its own variable, so it is reflexive
--     but not `id` (at ℕ ⇒ ℕ it is `id ↦ id`).
--   * `settle`: a reflexive proxy around a value is a value or steps
--     away, on each side separately, since the two type arguments
--     differ.
--   * `k`: if one instance returns, it returns its first argument under
--     proxies, and so does every other instance.

open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤-refl; n≤1+n; ≤-trans)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; subst; cong)

open import Types
open import TyStore using (TyStore)
open import Consistency using (Env∼; X♯; _‼_; _↪ᵗ_; toRenameᵗ; flipᵐ;
  id↪ᵗ; wk↪ᵗ; _∘↪_)
open import Coercion using (_⊢_⇝_; id; _♯_; _♭_; _↦_; replaceTy; 〖_,_↑_〗♯)
open import CastTerms hiding (subst)
open import Reduction
open import Elaborate using (tyApp; compileᴱ)
import GradualTerms as G
open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.ReflexiveProxy
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Steps
open import proof.LR.Relation
open import proof.LR.Frame
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone using (𝒱≤-cast; 𝒱-down)
open import proof.LR.Expression using (okL; okR)
open import proof.LR.Guarantee using (w₀)
open import proof.LR.Refl using (reflℰ)
open import proof.LR.Observe
open import proof.LR.FreeTheorems

private
  variable
    m n : TyCtx

------------------------------------------------------------------------
-- A closed term under reflexive proxies
------------------------------------------------------------------------

data Proxied (T : Ty 0) (a : Term 0) {m} : Term m → Set where
  bare : ∀ {M} → IsTm a M → Proxied T a M
  proxy : ∀ {M} {μ : Env∼ m} {S S′} {q : μ ⊢ S ⇝ S′}
    → Proxied T a M → Refl⇝ q → IsTy T S → IsTy T S′ → Proxied T a (M ⟨ q ⟩)

proxied-ren : ∀ {T a} (π : m ↪ᵗ n) {M : Term m}
  → Proxied T a M → Proxied T a (renameᵗᵐ π M)
proxied-ren π (bare i) = bare (isTm-ren π i)
proxied-ren π (proxy i r t t′) =
  proxy (proxied-ren π i) (Refl-ren _ _ r) (isTy-ren _ t) (isTy-ren _ t′)

proxied-typed : ∀ {T a} {M : Term m} {S} {Σ : TyStore m}
  → Proxied T a M → IsTy T S → ∅⊢ a ⦂ T → ⟨ m , Σ , [] ⟩ ⊢ M ⦂ S
proxied-typed (bare i) t ta = isTm-typed i t ta
proxied-typed (proxy i r t₁ t₂) t ta with isTy-≡ t t₂
proxied-typed (proxy i r t₁ t₂) t ta | refl =
  ⊢⟨⟩ (proxied-typed i t₁ ta) _ (Refl-⊢♯ r)

-- both sides are their arguments under proxies
Proxies : Ty 0 → Ty 0 → Term 0 → Term 0 → PRel
rel (Proxies T T′ a a′) k V V′ = Proxied T a V × Proxied T′ a′ V′
relRen (Proxies T T′ a a′) πL πR (i , i′) = proxied-ren πL i , proxied-ren πR i′
relDown (Proxies T T′ a a′) r = r

-- a step on one side alone
𝒪-left : ∀ d n w P {Ml Ml′ Mr} → Ml —→[ keep ] Ml′
  → (∀ i → i ≤ suc n → 𝒪 d i w P Ml′ Mr) → 𝒪 d (suc n) w P Ml Mr
𝒪-left ≺ n w P s r =
  𝒪-anti-≺ P {w = w} (done refl) (tag w) (okL w) (more s none) ↠-refl
    (r n (n≤1+n n))
𝒪-left ≻ n w P s r =
  𝒪-anti-≻ P {w = w} (done refl) (tag w) (okL w) (↠-step s ↠-refl) none
    (r (suc n) ≤-refl)

𝒪-right : ∀ d n w P {Ml Mr Mr′} → Mr —→[ keep ] Mr′
  → (∀ i → i ≤ suc n → 𝒪 d i w P Ml Mr′) → 𝒪 d (suc n) w P Ml Mr
𝒪-right ≺ n w P s r =
  𝒪-anti-≺ P {w = w} (Steps-keep (pre w)) (tag w) (okR w) none
    (↠-step s ↠-refl) (r (suc n) ≤-refl)
𝒪-right ≻ n w P s r =
  𝒪-anti-≻ P {w = w} (Steps-keep (pre w)) (tag w) (okR w) ↠-refl
    (more s none) (r n (n≤1+n n))

-- a reflexive proxy around the hole of a context on each side
settle : ∀ d j w P {C : Term (ΔL w) → Term (ΔL w)}
    {C′ : Term (storeR w) → Term (storeR w)}
  → (∀ {M N} → M —→ N → C M —→[ keep ] C N)
  → (∀ {M N} → M —→ N → C′ M —→[ keep ] C′ N)
  → ∀ {T T′ a a′ V V′ S₁ S₂ S₁′ S₂′} {μ : Env∼ (ΔL w)} {ν : Env∼ (storeR w)}
    {q : μ ⊢ S₁ ⇝ S₂} {q′ : ν ⊢ S₁′ ⇝ S₂′}
  → Refl⇝ q → IsTy T S₁ → IsTy T S₂ → Refl⇝ q′ → IsTy T′ S₁′ → IsTy T′ S₂′
  → Value V → Value V′ → Proxied T a V → Proxied T′ a′ V′
  → (∀ i → i ≤ j → ∀ {W W′} → Value W → Value W′
       → Proxied T a W → Proxied T′ a′ W′ → 𝒪 d i w P (C W) (C′ W′))
  → 𝒪 d j w P (C (V ⟨ q ⟩)) (C′ (V′ ⟨ q′ ⟩))
settle d zero w P sC sC′ r t₁ t₂ r′ t₁′ t₂′ v v′ i i′ K = 𝒪-zero d w P
settle d (suc j) w P sC sC′ r t₁ t₂ r′ t₁′ t₂′ v v′ i i′ K
    with reflStep r v | reflStep r′ v′
settle d (suc j) w P sC sC′ r t₁ t₂ r′ t₁′ t₂′ v v′ i i′ K
    | inj₁ x | inj₁ x′ =
  K (suc j) ≤-refl x x′ (proxy i r t₁ t₂) (proxy i′ r′ t₁′ t₂′)
settle d (suc j) w P sC sC′ r t₁ t₂ r′ t₁′ t₂′ v v′ i i′ K
    | inj₁ x | inj₂ s′ =
  𝒪-right d j w P (sC′ s′) (λ l le → K l le x v′ (proxy i r t₁ t₂) i′)
settle d (suc j) w P sC sC′ r t₁ t₂ r′ t₁′ t₂′ v v′ i i′ K
    | inj₂ s | inj₁ x′ =
  𝒪-left d j w P (sC s) (λ l le → K l le v x′ i (proxy i′ r′ t₁′ t₂′))
settle d (suc j) w P sC sC′ r t₁ t₂ r′ t₁′ t₂′ v v′ i i′ K
    | inj₂ s | inj₂ s′ =
  𝒪-keep d j w P (sC s) (sC′ s′) (K j (n≤1+n j) v v′ i i′)

------------------------------------------------------------------------
-- ∀X. ∀Y. X ⇒ Y ⇒ X
------------------------------------------------------------------------

KBody : Ty 2
KBody = ＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero

-- the body at X := T, under the binder of Y
KInst : Ty 0 → Ty 1
KInst T = ⇑ᵗ T ⇒ ＇ zero ⇒ ⇑ᵗ T

-- F [ T ] [ S ]
kApp₂ : Term 0 → Ty 0 → Ty 0 → Term 0
kApp₂ F T S = tyApp (tyApp F (`∀ KBody) T) (KInst T) S

-- replacing the binder's variable changes nothing in T
isTy-fresh : ∀ T (R : Ty 1) → IsTy T (replaceTy zero R (⇑ᵗ T))
isTy-fresh T R =
  subst (IsTy T) (sym (replace-fresh zero R suc T (λ Y ())))
    (isTy-ren suc isTy₀)

module Kᴾ {F : Term 0} {A A′ B B′ : Ty 0} {a a′ b b′ : Term 0}
    (va : Value a) (va′ : Value a′) (ta′ : ∅⊢ a′ ⦂ A′)
    (vb : Value b) (vb′ : Value b′) (tb′ : ∅⊢ b′ ⦂ B′) where

  RX RY : PRel
  RX = Proxies A A′ a a′
  RY = Exactly b b′

  x¹ : pair (pair []) ∋ suc zero ↔ suc zero
  x¹ = ↔-pair ↔-here

  Yᵖ : pair (pair []) ⊢ ＇ zero ⊑ ＇ zero
  Yᵖ = X⊑Y ↔-here

  X¹ : pair (pair []) ⊢ ＇ suc zero ⊑ ＇ suc zero
  X¹ = X⊑Y x¹

  gᵖ : pair (pair []) ⊢ ＇ zero ⇒ ＇ suc zero ⊑ ＇ zero ⇒ ＇ suc zero
  gᵖ = ⇒⊑⇒ Yᵖ X¹

  p : pair (pair []) ⊢ KBody ⊑ KBody
  p = ⇒⊑⇒ X¹ gᵖ

  -- the second application: the argument sealed at Y, the result
  -- unsealed at X and then under q⁺
  second : ∀ d j {w : World} {δ : Interp 2 2 (ΔL w) (ΔR w)}
      {αL αR βL βR}
    → At A A′ RX w δ (suc zero) (suc zero) αL αR
    → At B B′ RY w δ zero zero βL βR
    → ∀ {U U′ V V′} → Value U → Value U′ → 𝒱 d j gᵖ w δ U U′
    → IsTm b V → IsTm b′ V′
    → ∀ {μ μ₁ : Env∼ (ΔL w)} {ν ν₁ : Env∼ (storeR w)} {γL γR RL RR SL SR}
      {TL TL′ TR TR′}
      {oL : μ ‼ αL ≡ X♯} {oR : ν ‼ αR ≡ X♯}
      {sL : flipᵐ μ₁ ‼ βL ≡ X♯} {sR : flipᵐ ν₁ ‼ βR ≡ X♯}
      {q⁺ : μ₁ ⊢ TL ⇝ TL′} {q⁺′ : ν₁ ⊢ TR ⇝ TR′}
    → Refl⇝ q⁺ → IsTy A TL → IsTy A TL′
    → Refl⇝ q⁺′ → IsTy A′ TR → IsTy A′ TR′
    → IsTy A RL → IsTy A′ RR → IsTy B SL → IsTy B′ SR
    → 𝒪 d j w RX
        ((U ⟨ id {μ = flipᵐ μ} (＇ γL) ↦ _♭_ {μ = μ} αL RL ⦃ oL ⦄ ⟩
            ⟨ _♯_ {μ = flipᵐ μ₁} βL SL ⦃ sL ⦄ ↦ q⁺ ⟩) · V)
        ((U′ ⟨ id {μ = flipᵐ ν} (＇ γR) ↦ _♭_ {μ = ν} αR RR ⦃ oR ⦄ ⟩
            ⟨ _♯_ {μ = flipᵐ ν₁} βR SR ⦃ sR ⦄ ↦ q⁺′ ⟩) · V′)
  second d zero {w} hX hY u u′ r i i′ rq t₁ t₂ rq′ t₁′ t₂′ tR tR′ tS tS′ =
    𝒪-zero d w RX
  second d (suc zero) {w} hX hY u u′ r i i′
      rq t₁ t₂ rq′ t₁′ t₂′ tR tR′ tS tS′ =
    𝒪-pure d zero w RX (β-⇒ (u 《 fun 》) (isTm-value i vb))
      (β-⇒ (u′ 《 fun 》) (isTm-value i′ vb′)) (𝒪-zero d w RX)
  second d (suc (suc zero)) {w} hX hY u u′ r i i′
      rq t₁ t₂ rq′ t₁′ t₂′ tR tR′ tS tS′ =
    𝒪-pure d 1 w RX (β-⇒ (u 《 fun 》) (isTm-value i vb))
      (β-⇒ (u′ 《 fun 》) (isTm-value i′ vb′))
      (𝒪-keep d zero w RX
        (ξ-⟨⟩ (pure-step (β-⇒ u (isTm-value i vb 《 seal ⦃ _ ⦄ 》))) refl)
        (ξ-⟨⟩ (pure-step (β-⇒ u′ (isTm-value i′ vb′ 《 seal ⦃ _ ⦄ 》))) refl)
        (𝒪-zero d w RX))
  second d (suc (suc (suc j))) {w} {δ} hX hY u u′ r i i′
      rq t₁ t₂ rq′ t₁′ t₂′ tR tR′ tS tS′ =
    𝒪-pure d (suc (suc j)) w RX (β-⇒ (u 《 fun 》) (isTm-value i vb))
      (β-⇒ (u′ 《 fun 》) (isTm-value i′ vb′))
      (𝒪-keep d (suc j) w RX
        (ξ-⟨⟩ (pure-step (β-⇒ u vs)) refl)
        (ξ-⟨⟩ (pure-step (β-⇒ u′ vs′)) refl)
        (𝒪-keep d j w RX
          (ξ-⟨⟩ (ξ-⟨⟩ (ξ-·₂ u (pure-step (β-id vs)) refl) refl) refl)
          (ξ-⟨⟩ (ξ-⟨⟩ (ξ-·₂ u′ (pure-step (β-id vs′)) refl) refl) refl)
          (𝒪-bind d j w RX (cast _ ∷ cast _ ∷ []) (cast _ ∷ cast _ ∷ [])
            (apply d j Yᵖ X¹ w
              (𝒱-down d (≤-trans (n≤1+n _) (n≤1+n _)) gᵖ w r) vs vs′
              (sealed-in d j ↔-here ⦃ _ ⦄ ⦃ _ ⦄ hY tS tS′ (i , i′))
              (sealed-typed ⦃ _ ⦄ hY i′ tS′ tb′))
            reveal)))
    where
    vs = isTm-value i vb 《 seal ⦃ _ ⦄ 》
    vs′ = isTm-value i′ vb′ 《 seal ⦃ _ ⦄ 》

    reveal : ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ j) → ∀ {V V′}
      → Value V → Value V′ → _ → _
    reveal {w′} e {n′} le v v′ s =
      𝒪-bind d n′ w′ RX (cast _ ∷ []) (cast _ ∷ [])
        (unseal d n′ x¹ ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e hX) (isTy-ren _ tR)
          (isTy-ren _ tR′) v v′ (result d le X¹ e s))
        (λ { {w″} e₁ {n₁} le₁ g g′ (lift (ip , ip′)) →
          settle d n₁ w″ RX {C = λ M → M} {C′ = λ M → M} pure-step pure-step
            (Refl-ren _ _ (Refl-ren _ _ rq)) (isTy-ren _ (isTy-ren _ t₁))
            (isTy-ren _ (isTy-ren _ t₂))
            (Refl-ren _ _ (Refl-ren _ _ rq′)) (isTy-ren _ (isTy-ren _ t₁′))
            (isTy-ren _ (isTy-ren _ t₂′)) g g′ ip ip′
            (λ l _ x x′ y y′ → 𝒪-value d l w″ RX x x′ (y , y′)) })

  -- the first application: the argument under q⁻, then sealed at X
  first : ∀ d j {w : World} {δ : Interp 2 2 (ΔL w) (ΔR w)}
      {αL αR βL βR}
    → At A A′ RX w δ (suc zero) (suc zero) αL αR
    → At B B′ RY w δ zero zero βL βR
    → ∀ {U U′ V V′ N N′} → Value U → Value U′ → 𝒱 d j p w δ U U′
    → IsTm a V → IsTm a′ V′ → IsTm b N → IsTm b′ N′
    → ∀ {μ μ₁ : Env∼ (ΔL w)} {ν ν₁ : Env∼ (storeR w)} {γL γR RL RR SL SR}
      {TL₁ TL₂ TL₃ TL₄ TR₁ TR₂ TR₃ TR₄}
      {cL : flipᵐ μ ‼ αL ≡ X♯} {cR : flipᵐ ν ‼ αR ≡ X♯}
      {oL : μ ‼ αL ≡ X♯} {oR : ν ‼ αR ≡ X♯}
      {sL : flipᵐ μ₁ ‼ βL ≡ X♯} {sR : flipᵐ ν₁ ‼ βR ≡ X♯}
      {q⁻ : flipᵐ μ₁ ⊢ TL₁ ⇝ TL₂} {q⁺ : μ₁ ⊢ TL₃ ⇝ TL₄}
      {q⁻′ : flipᵐ ν₁ ⊢ TR₁ ⇝ TR₂} {q⁺′ : ν₁ ⊢ TR₃ ⇝ TR₄}
    → Refl⇝ q⁻ → IsTy A TL₁ → IsTy A TL₂
    → Refl⇝ q⁻′ → IsTy A′ TR₁ → IsTy A′ TR₂
    → Refl⇝ q⁺ → IsTy A TL₃ → IsTy A TL₄
    → Refl⇝ q⁺′ → IsTy A′ TR₃ → IsTy A′ TR₄
    → IsTy A RL → IsTy A′ RR → IsTy B SL → IsTy B′ SR
    → 𝒪 d j w RX
        (((U ⟨ _♯_ {μ = flipᵐ μ} αL RL ⦃ cL ⦄
                ↦ (id {μ = flipᵐ μ} (＇ γL) ↦ _♭_ {μ = μ} αL RL ⦃ oL ⦄) ⟩
              ⟨ q⁻ ↦ (_♯_ {μ = flipᵐ μ₁} βL SL ⦃ sL ⦄ ↦ q⁺) ⟩) · V) · N)
        (((U′ ⟨ _♯_ {μ = flipᵐ ν} αR RR ⦃ cR ⦄
                ↦ (id {μ = flipᵐ ν} (＇ γR) ↦ _♭_ {μ = ν} αR RR ⦃ oR ⦄) ⟩
              ⟨ q⁻′ ↦ (_♯_ {μ = flipᵐ ν₁} βR SR ⦃ sR ⦄ ↦ q⁺′) ⟩) · V′) · N′)
  first d zero {w} hX hY u u′ r i i′ k k′ rm m₁ m₂ rm′ m₁′ m₂′
      rq t₁ t₂ rq′ t₁′ t₂′ tR tR′ tS tS′ = 𝒪-zero d w RX
  first d (suc j) {w} {δ} hX hY {U} {U′} {N = N} {N′} u u′ r i i′ k k′
      rm m₁ m₂ rm′ m₁′ m₂′ rq t₁ t₂ rq′ t₁′ t₂′ tR tR′ tS tS′ =
    𝒪-keep d j w RX
      (ξ-·₁ (pure-step (β-⇒ (u 《 fun 》) (isTm-value i va))) refl)
      (ξ-·₁ (pure-step (β-⇒ (u′ 《 fun 》) (isTm-value i′ va′))) refl)
      (settle d j w RX {C = λ M → ((_ · M) ⟨ _ ⟩) · N}
        {C′ = λ M → ((_ · M) ⟨ _ ⟩) · N′}
        (λ s → ξ-·₁ (ξ-⟨⟩ (ξ-·₂ (u 《 fun 》) (pure-step s) refl) refl) refl)
        (λ s → ξ-·₁ (ξ-⟨⟩ (ξ-·₂ (u′ 《 fun 》) (pure-step s) refl) refl) refl)
        rm m₁ m₂ rm′ m₁′ m₂′ (isTm-value i va) (isTm-value i′ va′)
        (bare i) (bare i′) sealing)
    where
    sealing : ∀ l → l ≤ j → ∀ {W W′} → Value W → Value W′
      → Proxied A a W → Proxied A′ a′ W′ → _
    sealing zero le v v′ y y′ = 𝒪-zero d w RX
    sealing (suc l) le v v′ y y′ =
      𝒪-keep d l w RX (ξ-·₁ (ξ-⟨⟩ (pure-step (β-⇒ u v)) refl) refl)
        (ξ-·₁ (ξ-⟨⟩ (pure-step (β-⇒ u′ v′)) refl) refl)
        (𝒪-bind d l w RX (cast _ ∷ cast _ ∷ app₁ N ∷ [])
          (cast _ ∷ cast _ ∷ app₁ N′ ∷ [])
          (apply d l X¹ gᵖ w
            (𝒱-down d (≤-trans le (n≤1+n j)) p w r)
            (v 《 seal ⦃ _ ⦄ 》) (v′ 《 seal ⦃ _ ⦄ 》)
            (sealed-in d l x¹ ⦃ _ ⦄ ⦃ _ ⦄ hX tR tR′ (y , y′))
            (seal-typed ⦃ _ ⦄ hX tR′ (proxied-typed y′ tR′ ta′)))
          (λ {w′} e {n′} le′ g g′ s →
            second d n′ (At-↑ e hX) (At-↑ e hY) g g′ (result d le′ gᵖ e s)
              (isTm-ren _ k) (isTm-ren _ k′)
              (Refl-ren _ _ rq) (isTy-ren _ t₁) (isTy-ren _ t₂)
              (Refl-ren _ _ rq′) (isTy-ren _ t₁′) (isTy-ren _ t₂′)
              (isTy-ren _ tR) (isTy-ren _ tR′)
              (isTy-ren _ tS) (isTy-ren _ tS′)))

  cX : (T : Ty 0) → _ ⊢ `∀ KBody ⇝ replaceTy zero (⇑ᵗ T) (`∀ KBody)
  cX T = 〖 zero , ⇑ᵗ T ↑ `∀ KBody 〗♯

  cY : (T S : Ty 0) → _ ⊢ KInst T ⇝ replaceTy zero (⇑ᵗ S) (KInst T)
  cY T S = 〖 zero , ⇑ᵗ S ↑ KInst T 〗♯

  k𝒪 : (∀ d n → ℰ d n (∀⊑∀ (∀⊑∀ p)) w₀ closedI F F)
    → ∀ d n
    → 𝒪 d n w₀ RX (kApp₂ F A B · a · b) (kApp₂ F A′ B′ · a′ · b′)
  k𝒪 hF d =
    atPair A A′ RX RX (∀⊑∀ p) Fl Fr (cX A) (cX A′) d K (hF d)
    where
    Fl Fr : Frames 0
    Fl = bodyν B (cY A B) ∷ app₁ a ∷ app₁ b ∷ []
    Fr = bodyν B′ (cY A′ B′) ∷ app₁ a′ ∷ app₁ b′ ∷ []

    -- the outer binder's reveal, then the inner binder
    K : Reveals A A′ RX RX (∀⊑∀ p) Fl Fr (cX A) (cX A′) d
    K {w = w} {zero} ρ ρ′ π π′ h u u′ r = 𝒪-zero d w RX
    K {w = w} {suc k} ρ ρ′ π π′ {δ} h {U} {U′} u u′ r = go k refl
      where
      open Fresh B B′ RY w
        {renameᵗ (toRenameᵗ π′)
          (renameᵗ (toRenameᵗ (id↪ᵗ ∘↪ wk↪ᵗ)) (renameᵗ (toRenameᵗ ρ′) B′))}
        (isTy-ren _ (isTy-ren _ (isTy-ren _ isTy₀)))

      clause : ∀ d → 𝒱 d (suc k) (∀⊑∀ p) w δ U U′
        → allPair d (suc k) p w δ U U′
      clause ≺ r₁ = r₁
      clause ≻ r₁ = r₁

      -- the clause's body is read at the stage left after the
      -- allocation and `β-∀•`; the new left name's tag depends on it
      go : ∀ j → j ≡ k → 𝒪 d (suc j) w RX _ _
      go zero refl =
        𝒪-pair d zero w RX np (proj₁
            (clause d r (⊒-refl w) (≤′-step ≤′-refl) np))
          (plugs-steps (app₁ _ ∷ app₁ _ ∷ []) (more (ν-step (u 《 all 》)) none))
          (plugs-steps (app₁ _ ∷ app₁ _ ∷ [])
            (more (ν-step (u′ 《 all 》)) none))
          (𝒪-zero d (pairW w np _) RX)
      go (suc l) refl =
        𝒪-pair d (suc l) w RX np t
          (plugs-steps (app₁ _ ∷ app₁ _ ∷ []) (more (ν-step (u 《 all 》)) none))
          (plugs-steps (app₁ _ ∷ app₁ _ ∷ [])
            (more (ν-step (u′ 《 all 》)) none))
          inner
        where
        bodies = clause d r (⊒-refl w) (≤′-step (≤′-step ≤′-refl)) np
        t = proj₁ bodies

        inner : 𝒪 d (suc l) (pairW w np t) RX _ _
        inner =
         𝒪-keep d l (pairW w np t) RX
          (ξ-·₁ (ξ-·₁ (ξ-⟨⟩ (pure-step (β-∀• u)) refl) refl) refl)
          (ξ-·₁ (ξ-·₁ (ξ-⟨⟩ (pure-step (β-∀• u′)) refl) refl) refl)
          (𝒪-bind d l (pairW w np t) RX
            (cast _ ∷ cast _ ∷ app₁ _ ∷ app₁ _ ∷ [])
            (cast _ ∷ cast _ ∷ app₁ _ ∷ app₁ _ ∷ [])
            (ℰᵍ-≡ (cong _• (renameᵗᵐ-id U)) (cong _• (renameᵗᵐ-id U′))
              (proj₂ bodies))
            (λ e le v v′ s →
              first d _ (At-↑ e (At-old np _ h)) (At-↑ e (at-new _ _)) v v′
                (𝒱≤-cast d (≤′-trans le (≤′-step (≤′-step ≤′-refl))) ≤′-refl
                  p _ s)
                (tm (tmArg ρ π)) (tm (tmArg ρ′ π′))
                (tm (tmArg ρ π)) (tm (tmArg ρ′ π′))
                (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _
                  (refl-con zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))))
                (ty (isTy-fresh A _)) (ty (isTy-ren suc isTy₀))
                (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _
                  (refl-con zero (⇑ᵗ B′) suc A′ ⦃ _ ⦄ (λ Y ()))))))
                (ty (isTy-fresh A′ _)) (ty (isTy-ren suc isTy₀))
                (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _
                  (refl-gen zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))))
                (ty (isTy-ren suc isTy₀)) (ty (isTy-fresh A _))
                (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _
                  (refl-gen zero (⇑ᵗ B′) suc A′ ⦃ _ ⦄ (λ Y ()))))))
                (ty (isTy-ren suc isTy₀)) (ty (isTy-fresh A′ _))
                (isTy-ren _ (isTy-ren _ (isTy-ren _
                  (isTy-ren suc (isTy-ren suc isTy₀)))))
                (isTy-ren _ (isTy-ren _ (isTy-ren _
                  (isTy-ren suc (isTy-ren suc isTy₀)))))
                (ty (isTy-ren suc isTy₀)) (ty (isTy-ren suc isTy₀))))
          where
          -- the frames are renamed four times, the arguments five
          tm : ∀ {c m₁ m₂ m₃} {ρ₁ : m₁ ↪ᵗ m₂} {ρ₂ : m₂ ↪ᵗ m₃} {M}
            → IsTm c M → IsTm c (renameᵗᵐ ρ₂ (renameᵗᵐ ρ₁ M))
          tm i = isTm-ren _ (isTm-ren _ i)

          ty : ∀ {S m₁ m₂ m₃ m₄ m₅} {f₁ : m₁ ⇒ʳ m₂} {f₂ : m₂ ⇒ʳ m₃}
              {f₃ : m₃ ⇒ʳ m₄} {f₄ : m₄ ⇒ʳ m₅} {R}
            → IsTy S R
            → IsTy S (renameᵗ f₄ (renameᵗ f₃ (renameᵗ f₂ (renameᵗ f₁ R))))
          ty i = isTy-ren _ (isTy-ren _ (isTy-ren _ (isTy-ren _ i)))

------------------------------------------------------------------------
-- The theorem, for compiled programs
------------------------------------------------------------------------

-- if one instance returns, it returns its first argument under reflexive
-- proxies, and so does the instance at any other types and arguments
k : ∀ {M : G.GTerm zero} (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (`∀ KBody))
    {A A′ B B′ : Ty 0} {a a′ b b′ : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m} {W : Term m}
  → Value a → Value b
  → Value a′ → Value b′ → ∅⊢ a′ ⦂ A′ → ∅⊢ b′ ⦂ B′
  → kApp₂ (compileᴱ M⊢) A B · a · b —↠[ χs ] W → Value W
  → Proxied A a W
    × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
        ((kApp₂ (compileᴱ M⊢) A′ B′ · a′ · b′ —↠[ χs′ ] W′)
          × Value W′ × Proxied A′ a′ W′)
k M⊢ {A} {A′} {B} {B′} {a} {a′} va vb va′ vb′ ta′ tb′ r v
    with observe≺ (Proxies A A′ a a′)
           (Kᴾ.k𝒪 {A = A} {A′} {B} {B′} va va′ ta′ vb vb′ tb′ (reflℰ M⊢) ≺)
           r v 0
k M⊢ va vb va′ vb′ ta′ tb′ r v | n , χs′ , W′ , r′ , v′ , i , i′ =
  i , n , χs′ , W′ , r′ , v′ , i′
