module experimental.RuntimeImprecision.Extrinsic.Guarantee where

-- File Charter:
--   * `proof.LR.Guarantee` over runtime imprecision: adequacy of the
--     expression relation for closed programs, and the dynamic gradual
--     guarantee (`dgg`) from the fundamental lemma.  Facts about runs and
--     constants alone are imported.
--   * At a base type, the value relation at stage 0 relates a constant to
--     itself or, in `ι⊑★`, to its injection.

open import Level using (lift)
open import Data.Empty using (⊥-elim)
open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-cancelˡ-≡; n≤1+n; ≤-pred)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst;
  subst₂)

open import Types
open import TyStore using (store-empty)
open import Consistency using (empty)
import Imprecision as I
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import CastTerms using (Term; Value; blame; `_)
import CastTerms as CT
open import Elaborate using (compileᴱ)
open import Reduction using (StoreChange; StoreChanges; _—→[_]_; _—↠[_]_;
  applyStores; Divergesᶜ; DivergeOrBlameᶜ; ConstOrInj; same-const)
open import proof.Reduction.Determinism using (det-value-run; det-value-↠;
  value-run-stops; blame-no-step)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Relation using (Dir; ≺; ≻)
open import proof.LR.Steps using (_—→^_[_]_; none; more)
open import proof.LR.Meta using (elaboration-preserves-precision)
open import proof.LR.Refl using (reflᵖ; refl⊑)
open import proof.LR.Guarantee using (↠→^; prefix≤; valBlame; close₀; noExtend;
  nextStep; longer; ⊑-base; ∀≢base; fromBaseInj)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import experimental.RuntimeImprecision.Extrinsic.Semantic
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (𝒱-down)
open import experimental.RuntimeImprecision.Extrinsic.Fundamental using (
  fundamental)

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
