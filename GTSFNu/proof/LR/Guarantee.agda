module proof.LR.Guarantee where

-- File Charter:
--   * The dynamic gradual guarantee for closed programs, from the
--     fundamental lemma (notes/logrel-dgg.md, Sections 1, 6.8; step 5).
--   * The closed instance (`closedℰ`): at Φ = [], γ = [], the initial
--     world w₀ and the empty interpretation, `FundI` and `𝒢` are vacuous
--     and closing is the identity; so related closed programs are in
--     `ℰ d n` for both directions and every stage.
--   * Adequacy, by determinism of reduction (`proof.Reduction.Determinism`):
--       - the left reaches a value V in k steps: `ℰ ≺ (k + suc n)`
--         forces the right to a value related at stage n (`rightOf`);
--       - the right reaches a value V′ in k steps: `ℰ ≻ (k + suc n)`
--         forces the left to blame or to a value related at stage n
--         (`leftOf`);
--       - the right blames: `ℰ ≻` forces the left to blame;
--       - the left reaches a term N in k steps: `ℰ ≺ (suc k)` says N is
--         `blame`, steps, or the right converges.
--   * Adequacy gives final values related at every stage n, in a world
--     over the two final stores, by `𝒱` in both directions' sense
--     (`part1`, `part3`).  The statement (`dgg`, the proof of
--     `GradualGuarantee.dynamic-gradual-guarantee`) observes only
--     constants: at a base type, `𝒱` at stage 0 relates a constant to
--     itself (`ι⊑ι`) or to its injection (`ι⊑★`), and only `ι⊑ι` relates
--     into a base type (`⊑-base`).
--   * Parametricity (`reflℰ`): a closed compiled program is related to
--     itself.

open import Level using (lift)
open import Data.Empty using (⊥-elim; ⊥)
open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_)
open import Data.Nat.Properties using (+-cancelˡ-≡; n≤1+n; ≤-pred; m+[n∸m]≡n;
  +-identityʳ; +-cancelˡ-≤)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst;
  subst₂; sym; trans)
open import Types
open import TyStore using (store-empty)
open import Consistency using (empty; Env∼)
import Imprecision as I
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import CastTerms using (Term; Value; blame; `_; renameᵗᵐ)
import CastTerms as CT
open import Elaborate using (compileᴱ)
open import Reduction using (StoreChange; StoreChanges; _—→[_]_; _—↠[_]_;
  applyStores; Divergesᶜ; DivergeOrBlameᶜ; ConstOrInj; same-const; ↠-refl;
  ↠-step; injected-const)
open import proof.Reduction.Determinism using (det-value-run; det-value-↠;
  value-run-stops; blame-no-step; det; notValue-blame)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Coercion using (_⊢_⇝_; id; _↦_; ∀ᶜ_; _!; ？_; ν̅ᶜ_; νᶜ_; bot-elim;
  bot-intro; _♯_; _♭_)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Relation
open import proof.LR.Steps using (_—→^_[_]_; none; more)
open import proof.LR.Meta using (elaboration-preserves-precision)
open import proof.LR.Refl using (reflᵖ; refl⊑)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.StoreSteps using (Prefix; pid; more)
open import proof.LR.Semantic
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Fundamental using (fundamental)
open import proof.LR.CompatSubst using (subst-id)

------------------------------------------------------------------------
-- Runs
------------------------------------------------------------------------

↠→^ : ∀ {Θ Θ′} {M : Term Θ} {χs : StoreChanges Θ Θ′} {N : Term Θ′}
  → M —↠[ χs ] N → Σ[ k ∈ ℕ ] (M —→^ k [ χs ] N)
↠→^ ↠-refl = zero , none
↠→^ (↠-step s r) with ↠→^ r
↠→^ (↠-step s r) | k , r′ = suc k , more s r′

-- a run is a prefix of a longer one
prefix : ∀ {Θ Θ₁ Θ₂ a b} {M : Term Θ} {χs₁ : StoreChanges Θ Θ₁}
    {P : Term Θ₁} {χs : StoreChanges Θ Θ₂} {N : Term Θ₂}
  → M —→^ a [ χs₁ ] P → M —→^ (a + b) [ χs ] N
  → Σ[ χs₂ ∈ StoreChanges Θ₁ Θ₂ ] (P —→^ b [ χs₂ ] N)
prefix none r = _ , r
prefix (more s ss) (more s′ ss′) with det s s′
prefix (more s ss) (more s′ ss′) | refl = prefix ss ss′

-- a shorter run is a prefix
prefix≤ : ∀ {Θ Θ₁ Θ₂ a c} {M : Term Θ} {χs₁ : StoreChanges Θ Θ₁}
    {P : Term Θ₁} {χs : StoreChanges Θ Θ₂} {N : Term Θ₂}
  → M —→^ a [ χs₁ ] P → a ≤ c → M —→^ c [ χs ] N
  → Σ[ b ∈ ℕ ] Σ[ χs₂ ∈ StoreChanges Θ₁ Θ₂ ] (P —→^ b [ χs₂ ] N)
prefix≤ {a = a} {c} r le r′ =
  c ∸ a , prefix r (subst (λ i → _ —→^ i [ _ ] _)
    (sym (m+[n∸m]≡n le)) r′)

-- a term does not run both to a value and to blame
valBlame : ∀ {Θ Θ₁ Θ₂ j k} {M : Term Θ} {χs₁ : StoreChanges Θ Θ₁}
    {V : Term Θ₁} {χs₂ : StoreChanges Θ Θ₂}
  → M —→^ j [ χs₁ ] V → Value V → M —→^ k [ χs₂ ] blame → ⊥
valBlame rv v rb with prefix≤ rb (value-run-stops rv v rb) rv
valBlame rv v rb | zero , χs , none = notValue-blame v
valBlame rv v rb | suc b , χs , more s ss = blame-no-step s

close₀ : (M : Term zero) → close empty `_ M ≡ M
close₀ M = trans (subst-id `_ (λ x → refl) (renameᵗᵐ empty M))
  (renameᵗᵐ-id M)

------------------------------------------------------------------------
-- Related final values
------------------------------------------------------------------------

-- a run to blame has no longer continuation
noExtend : ∀ {Θ Θ₁ Θ₂ k} {M : Term Θ} {χs : StoreChanges Θ Θ₁}
    {χs′ : StoreChanges Θ Θ₂} {N : Term Θ₂}
  → M —→^ k [ χs ] blame → M —→^ suc k [ χs′ ] N → ⊥
noExtend none (more s ss) = blame-no-step s
noExtend (more s ss) (more s′ ss′) with det s s′
noExtend (more s ss) (more s′ ss′) | refl = noExtend ss ss′

-- the term a run reaches steps, if a longer run exists
nextStep : ∀ {Θ Θ₁ Θ₂ k} {M : Term Θ} {χs : StoreChanges Θ Θ₁}
    {N : Term Θ₁} {χs′ : StoreChanges Θ Θ₂} {P : Term Θ₂}
  → M —→^ k [ χs ] N → M —→^ suc k [ χs′ ] P
  → ∃[ Δ″ ] Σ[ χ ∈ StoreChange Θ₁ Δ″ ] ∃[ N′ ] (N —→[ χ ] N′)
nextStep none (more s ss) = _ , _ , _ , s
nextStep (more s ss) (more s′ ss′) with det s s′
nextStep (more s ss) (more s′ ss′) | refl = nextStep ss ss′

longer : ∀ k n → k + suc n ≤ k → ⊥
longer k n le with +-cancelˡ-≤ k (suc n) zero
  (subst (k + suc n ≤_) (sym (+-identityʳ k)) le)
longer k n le | ()

private
------------------------------------------------------------------------
-- Observing constants
------------------------------------------------------------------------

-- a precision into a base type is the base type's own
  base-occ : ∀ {Δ} {X : TyVar Δ} {ι} → X ∈ᵗ ‵ ι → ⊥
  base-occ ()

⊑-base : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A : Ty Δ} {ι}
  → Φ ⊢ A ⊑ ‵ ι → A ≡ ‵ ι
⊑-base ι⊑ι = refl
⊑-base (∀⊑ Anv z p) = ⊥-elim (base-occ (subst (_ ∈ᵗ_) (⊑-base p) z))
⊑-base (∀⊑ᴸ y Anv z p) = ⊥-elim (base-occ (subst (_ ∈ᵗ_) (⊑-base p) z))

∀≢base : ∀ {Δ} {A : Ty (suc Δ)} {ι} → `∀ A ≡ ‵ ι → ⊥
∀≢base ()

-- an injection at a base type, applied to a constant
injBase : ∀ {Θ} {μ : Env∼ Θ} {A B : Ty Θ} {ι κ} (c : μ ⊢ A ⇝ B)
  → IsInjBase ι c → ConstOrInj ι κ (CT.$ κ CT.⟨ c ⟩)
injBase (id a) ()
injBase (c ↦ d) ()
injBase (∀ᶜ c) ()
injBase (_! ⦃ Gᵍ = ＇ X ⦄ c) ()
injBase (_! ⦃ Gᵍ = ‵ ι′ ⦄ c) refl = injected-const
injBase (_! ⦃ Gᵍ = ★⇒★ ⦄ c) ()
injBase (_! ⦃ Gᵍ = ∀★ ⦄ c) ()
injBase (？ c) ()
injBase ((ν̅ᶜ c) B≢★) ()
injBase ((νᶜ c) A≢★) ()
injBase bot-elim ()
injBase bot-intro ()
injBase (_♯_ X R) ()
injBase (_♭_ X R) ()

-- a constant against its injection, read off two values
fromBaseInj : ∀ {ΘL ΘR ι} {V : Term ΘL} {V′ : Term ΘR}
  → Value V → Value V′ → baseInj ι V V′
  → ∃[ κ ] (V ≡ CT.$ κ × ConstOrInj ι κ V′)
fromBaseInj (CT.ƛ N) v′ ()
fromBaseInj (CT.Λ v) v′ ()
fromBaseInj (v CT.《 i 》) v′ ()
fromBaseInj (CT.$ κ) (CT.ƛ N) ()
fromBaseInj (CT.$ κ) (CT.Λ v) ()
fromBaseInj (CT.$ κ) (CT.$ k) ()
fromBaseInj (CT.$ κ) (CT._《_》 {c = c} v i) (inj , refl) =
  κ , refl , injBase c inj

------------------------------------------------------------------------
-- The closed instance
------------------------------------------------------------------------

-- the initial world: both stores empty
w₀ : World
w₀ = mkWorld zero zero (λ ()) zero pid store-empty

fund₀ : FundI [] w₀ empty empty closedI
δl≡ fund₀ ()
δr≡ fund₀ ()
tagP fund₀ ()
tagO fund₀ ()
pairs (ok fund₀) ()
onlys (ok fund₀) ()

-- semantically related closed programs are related in the initial world
closed⊨ : ∀ {M M′ A B} {q : [] ⊢ A ⊑ B}
  → [] ∣ [] ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ q → ∀ d n → ℰ d n q w₀ closedI M M′
closed⊨ {M} {M′} {q = q} h d n =
  subst₂ (ℰ d n q w₀ closedI) (close₀ M) (close₀ M′)
    (run h d n w₀ empty empty closedI fund₀ `_ `_ (λ ()))

closedℰ : ∀ {M M′ A B} {q : [] ⊢ A ⊑ B}
  → [] ∣ [] ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ q → ∀ d n → ℰ d n q w₀ closedI M M′
closedℰ M⊑ = closed⊨ (fundamental M⊑)

-- parametricity: a closed compiled program is related to itself
reflℰ : ∀ {M : GTerm zero} {A : Ty zero}
  → (M⊢ : zero ∣ [] ⊢ M ⦂ A) (d : Dir) (n : ℕ)
  → ℰ d n (reflᵖ A) w₀ closedI (compileᴱ M⊢) (compileᴱ M⊢)
reflℰ M⊢ = closedℰ (refl⊑ M⊢)

------------------------------------------------------------------------
-- Observing constants
------------------------------------------------------------------------

-- `≺` from a base type: a constant against itself or its injection
obsBase≺ : ∀ {ι B} (q : [] ⊢ ‵ ι ⊑ B) {n w δ} {V : Term (ΔL w)}
    {V′ : Term (storeR w)}
  → Value V → Value V′ → 𝒱 ≺ n q w δ V V′
  → ∃[ κ ] (V ≡ CT.$ κ × ConstOrInj ι κ V′)
obsBase≺ ι⊑ι v v′ (lift (κ , refl , refl)) = κ , refl , same-const
obsBase≺ ι⊑★ v v′ (lift r) = fromBaseInj v v′ r

-- `≻` into a base type: the same constant
obsBase≻ : ∀ {ι A} (q : [] ⊢ A ⊑ ‵ ι) {n w δ} {V : Term (ΔL w)}
    {V′ : Term (storeR w)}
  → 𝒱 ≻ n q w δ V V′ → ∃[ κ ] (V ≡ CT.$ κ × V′ ≡ CT.$ κ)
obsBase≻ ι⊑ι (lift r) = r
obsBase≻ q@(∀⊑ Anv z p) r = ⊥-elim (∀≢base (⊑-base q))

------------------------------------------------------------------------
-- Adequacy
------------------------------------------------------------------------

module _ {A B} (q : [] ⊢ A ⊑ B) {L R : Term zero}
    (E : ∀ d n → ℰ d n q w₀ closedI L R) where

  -- related at stage n, in a world over the two final stores
  RelAt : Dir → ℕ → ∀ {Δᴸ Δᴿ} → StoreChanges zero Δᴿ → Term Δᴸ
    → Term Δᴿ → Set₁
  RelAt d n {Δᴸ} {Δᴿ} χs′ V V′ =
    Σ[ Δ₁ ∈ TyCtx ] Σ[ tags ∈ (TyVar Δᴸ → Entry Δᴸ Δ₁) ]
    Σ[ pr ∈ Prefix Δᴿ Δ₁ ] Σ[ δ ∈ Interp zero zero Δᴸ Δ₁ ]
      𝒱 d n q (mkWorld Δᴸ Δ₁ tags Δᴿ pr (applyStores χs′ store-empty)) δ
        V V′

  RightRes : ℕ → ∀ {Δᴸ} → Term Δᴸ → Set₁
  RightRes n V = ∃[ Δᴿ ] Σ[ χs′ ∈ StoreChanges zero Δᴿ ] ∃[ V′ ]
    ((R —↠[ χs′ ] V′) × Value V′ × RelAt ≺ n χs′ V V′)

  LeftRes : ℕ → ∀ {Δᴿ} → StoreChanges zero Δᴿ → Term Δᴿ → Set₁
  LeftRes n χs′ V′ =
    (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] ∃[ V ]
      ((L —↠[ χs ] V) × Value V × RelAt ≻ n χs′ V V′))
    ⊎ (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] (L —↠[ χs ] blame))

  -- the left reaches a value: the right reaches a related one
  rightOf : ∀ {k Δᴸ} {χs : StoreChanges zero Δᴸ} {V : Term Δᴸ}
    → L —→^ k [ χs ] V → Value V → ∀ n
    → RightRes n V
  rightOf {k} {V = V} r v n = go (E ≺ (k + suc n))
    where
    go : ℰ ≺ (k + suc n) q w₀ closedI L R → RightRes n V
    go (inj₁ (Δ″ , χs₂ , N , ss)) =
      ⊥-elim (longer k n (value-run-stops r v ss))
    go (inj₂ (inj₁ (j , Δ″ , χs₂ , lt , ss))) = ⊥-elim (valBlame r v ss)
    go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
        sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a)))
        with det-value-run r v sl vl
    go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
        sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a)))
        | refl , refl =
      ΘR′ , χsR , Vr , sr , vr , Δ₁ , tags , p₁ , δa ,
      𝒱-down ≺ (n≤1+n n) q _
        (subst (λ i → 𝒱 ≺ i q _ δa Vl Vr) (+-cancelˡ-≡ k _ _ eq) a)
      where
      δa = closedI ↑ᴵ stepExt {w = w₀} χsL χsR st tags ok

  -- the right reaches a value: the left blames or reaches a related one
  leftOf : ∀ {k Δᴿ} {χs′ : StoreChanges zero Δᴿ} {V′ : Term Δᴿ}
    → R —→^ k [ χs′ ] V′ → Value V′ → ∀ n
    → LeftRes n χs′ V′
  leftOf {k} {χs′ = χs′} {V′} r v n = go (E ≻ (k + suc n))
    where
    go : ℰ ≻ (k + suc n) q w₀ closedI L R → LeftRes n χs′ V′
    go (inj₁ (Δ″ , χs₂ , N , ss)) =
      ⊥-elim (longer k n (value-run-stops r v ss))
    go (inj₂ (inj₁ (Δ″ , χs₂ , b))) = inj₂ (Δ″ , χs₂ , b)
    go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
        sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a)))
        with det-value-run r v sr vr
    go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
        sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a)))
        | refl , refl =
      inj₁ (ΔL′ , χsL , Vl , sl , vl , Δ₁ , tags , p₁ , δa ,
        𝒱-down ≻ (n≤1+n n) q _
          (subst (λ i → 𝒱 ≻ i q _ δa Vl Vr) (+-cancelˡ-≡ k _ _ eq) a))
      where
      δa = closedI ↑ᴵ stepExt {w = w₀} χsL χsR st tags ok

  -- part 1: the left reaches a value
  part1 : ∀ {Δᴸ} (V : Term Δᴸ) (χs : StoreChanges zero Δᴸ)
    → L —↠[ χs ] V → Value V
    → ∃[ Δᴿ ] Σ[ χs′ ∈ StoreChanges zero Δᴿ ] ∃[ V′ ]
        ((R —↠[ χs′ ] V′) × Value V′ × (∀ n → RelAt ≺ n χs′ V V′))
  part1 V χs r v = fin (rightOf rc v 0)
    where
    rc = proj₂ (↠→^ r)

    fin : RightRes 0 V → _
    fin (Δᴿ , χs′ , V′ , sr₀ , vr₀ , _) = Δᴿ , χs′ , V′ , sr₀ , vr₀ , rel
      where
      same : ∀ n → RightRes n V → RelAt ≺ n χs′ V V′
      same n (Δ₂ , χs₂ , V₂ , sr₂ , vr₂ , rl)
          with det-value-↠ (proj₂ (↠→^ sr₀)) vr₀ sr₂ vr₂
      same n (Δ₂ , χs₂ , V₂ , sr₂ , vr₂ , rl) | refl = rl

      rel : ∀ n → RelAt ≺ n χs′ V V′
      rel n = same n (rightOf rc v n)

  -- part 3: the right reaches a value
  part3 : ∀ {Δᴿ} (V′ : Term Δᴿ) (χs′ : StoreChanges zero Δᴿ)
    → R —↠[ χs′ ] V′ → Value V′
    → (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] ∃[ V ]
        ((L —↠[ χs ] V) × Value V × (∀ n → RelAt ≻ n χs′ V V′)))
      ⊎ (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] (L —↠[ χs ] blame))
  part3 V′ χs′ r v = fin (leftOf rc v 0)
    where
    rc = proj₂ (↠→^ r)

    fin : LeftRes 0 χs′ V′ → _
    fin (inj₂ b) = inj₂ b
    fin (inj₁ (Δᴸ , χs , V , sl₀ , vl₀ , _)) =
      inj₁ (Δᴸ , χs , V , sl₀ , vl₀ , rel)
      where
      same : ∀ n → LeftRes n χs′ V′ → RelAt ≻ n χs′ V V′
      same n (inj₂ (Δ₂ , χs₂ , b)) =
        ⊥-elim (valBlame (proj₂ (↠→^ sl₀)) vl₀ (proj₂ (↠→^ b)))
      same n (inj₁ (Δ₂ , χs₂ , V₂ , sl₂ , vl₂ , rl))
          with det-value-↠ (proj₂ (↠→^ sl₀)) vl₀ sl₂ vl₂
      same n (inj₁ (Δ₂ , χs₂ , V₂ , sl₂ , vl₂ , rl)) | refl = rl

      rel : ∀ n → RelAt ≻ n χs′ V V′
      rel n = same n (leftOf rc v n)

  -- part 1, observed at a base type
  obs1 : ∀ {Δᴸ} (V : Term Δᴸ) (χs : StoreChanges zero Δᴸ)
    → L —↠[ χs ] V → Value V
    → ∃[ Δᴿ ] Σ[ χs′ ∈ StoreChanges zero Δᴿ ] ∃[ V′ ]
        ((R —↠[ χs′ ] V′) × Value V′
         × (∀ {ι} → A ≡ ‵ ι → ∃[ κ ] (V ≡ CT.$ κ × ConstOrInj ι κ V′)))
  obs1 V χs r v with part1 V χs r v
  obs1 V χs r v | Δᴿ , χs′ , V′ , r′ , v′ , rel =
    Δᴿ , χs′ , V′ , r′ , v′ , at
    where
    at : ∀ {ι} → A ≡ ‵ ι → ∃[ κ ] (V ≡ CT.$ κ × ConstOrInj ι κ V′)
    at refl = obsBase≺ q v v′ (proj₂ (proj₂ (proj₂ (proj₂ (rel 0)))))

  -- part 3, observed at a base type
  obs3 : ∀ {Δᴿ} (V′ : Term Δᴿ) (χs′ : StoreChanges zero Δᴿ)
    → R —↠[ χs′ ] V′ → Value V′
    → (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] ∃[ V ]
        ((L —↠[ χs ] V) × Value V
         × (∀ {ι} → B ≡ ‵ ι → ∃[ κ ] (V ≡ CT.$ κ × V′ ≡ CT.$ κ))))
      ⊎ (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] (L —↠[ χs ] blame))
  obs3 V′ χs′ r v with part3 V′ χs′ r v
  obs3 V′ χs′ r v | inj₂ b = inj₂ b
  obs3 V′ χs′ r v | inj₁ (Δᴸ , χs , V , l , vl , rel) =
    inj₁ (Δᴸ , χs , V , l , vl , at)
    where
    at : ∀ {ι} → B ≡ ‵ ι → ∃[ κ ] (V ≡ CT.$ κ × V′ ≡ CT.$ κ)
    at refl = obsBase≻ q (proj₂ (proj₂ (proj₂ (proj₂ (rel 0)))))

  -- the right blames, so does the left
  blameOf : ∀ {Δᴿ} {χs′ : StoreChanges zero Δᴿ} → R —↠[ χs′ ] blame
    → ∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] (L —↠[ χs ] blame)
  blameOf r = go (E ≻ (suc (proj₁ (↠→^ r))))
    where
    rc = proj₂ (↠→^ r)

    go : ℰ ≻ (suc (proj₁ (↠→^ r))) q w₀ closedI L R → _
    go (inj₁ (Δ″ , χs₂ , N₂ , ss)) = ⊥-elim (noExtend rc ss)
    go (inj₂ (inj₁ b)) = b
    go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
        sl , sr , vl , vr , rest))) = ⊥-elim (valBlame sr vr rc)

  -- part 2: the left diverges, so does the right
  part2 : Divergesᶜ L → Divergesᶜ R
  part2 divL (Δ′ , N , χs , r , inj₁ v) with part3 N χs r v
  part2 divL (Δ′ , N , χs , r , inj₁ v)
      | inj₁ (Δᴸ , χsl , V , sl , vl , rel) =
    divL (Δᴸ , V , χsl , sl , inj₁ vl)
  part2 divL (Δ′ , N , χs , r , inj₁ v) | inj₂ (Δᴸ , χsl , b) =
    divL (Δᴸ , blame , χsl , b , inj₂ refl)
  part2 divL (Δ′ , .blame , χs , r , inj₂ refl) with blameOf r
  part2 divL (Δ′ , .blame , χs , r , inj₂ refl) | Δᴸ , χsl , b =
    divL (Δᴸ , blame , χsl , b , inj₂ refl)

  -- part 4: the right diverges, so the left never gets stuck
  part4 : Divergesᶜ R → DivergeOrBlameᶜ L
  part4 divR N r = go (E ≺ (suc (proj₁ (↠→^ r))))
    where
    rc = proj₂ (↠→^ r)

    go : ℰ ≺ (suc (proj₁ (↠→^ r))) q w₀ closedI L R
      → (N ≡ blame) ⊎ (∃[ Δ″ ] Σ[ χ ∈ StoreChange _ Δ″ ] ∃[ N′ ]
           (N —→[ χ ] N′))
    go (inj₁ (Δ″ , χs₂ , N₂ , ss)) = inj₂ (nextStep rc ss)
    go (inj₂ (inj₁ (j , Δ″ , χs₂ , lt , ss)))
        with prefix≤ ss (≤-pred lt) rc
    go (inj₂ (inj₁ (j , Δ″ , χs₂ , lt , ss))) | zero , χs₃ , none =
      inj₁ refl
    go (inj₂ (inj₁ (j , Δ″ , χs₂ , lt , ss))) | suc b , χs₃ , more s rs =
      ⊥-elim (blame-no-step s)
    go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
        sl , sr , vl , vr , rest))) =
      ⊥-elim (divR (ΘR′ , Vr , χsR , sr , inj₁ vr))

------------------------------------------------------------------------
-- The guarantee
------------------------------------------------------------------------

-- the dynamic gradual guarantee: closed programs related by source
-- precision, compiled from any typing derivations
dgg : ∀ {μ : I.ImpEnv zero} {M M′ : GTerm zero} {A B : Ty zero}
    {p : μ I.⊢ A ⊑ B}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p
  → (M⊢ : zero ∣ [] ⊢ M ⦂ A) (M′⊢ : zero ∣ [] ⊢ M′ ⦂ B)
  → (∀ {Δᴸ} (V : Term Δᴸ) (χs : StoreChanges zero Δᴸ)
     → compileᴱ M⊢ —↠[ χs ] V → Value V
     → ∃[ Δᴿ ] Σ[ χs′ ∈ StoreChanges zero Δᴿ ] ∃[ V′ ]
         ((compileᴱ M′⊢ —↠[ χs′ ] V′) × Value V′
          × (∀ {ι} → A ≡ ‵ ι
             → ∃[ κ ] (V ≡ CT.$ κ × ConstOrInj ι κ V′))))
  × (Divergesᶜ (compileᴱ M⊢) → Divergesᶜ (compileᴱ M′⊢))
  × (∀ {Δᴿ} (V′ : Term Δᴿ) (χs′ : StoreChanges zero Δᴿ)
     → compileᴱ M′⊢ —↠[ χs′ ] V′ → Value V′
     → (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] ∃[ V ]
          ((compileᴱ M⊢ —↠[ χs ] V) × Value V
           × (∀ {ι} → B ≡ ‵ ι → ∃[ κ ] (V ≡ CT.$ κ × V′ ≡ CT.$ κ))))
       ⊎ (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ]
            (compileᴱ M⊢ —↠[ χs ] blame)))
  × (Divergesᶜ (compileᴱ M′⊢) → DivergeOrBlameᶜ (compileᴱ M⊢))
dgg M⊑ M⊢ M′⊢ with elaboration-preserves-precision M⊑ M⊢ M′⊢
dgg M⊑ M⊢ M′⊢ | q , L⊑ = obs1 q E , part2 q E , obs3 q E , part4 q E
  where
  E = closedℰ L⊑
