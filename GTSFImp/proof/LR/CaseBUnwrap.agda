module proof.LR.CaseBUnwrap where

-- File Charter:
--   * The expression relation with the right value read under one
--     reveal (`ℰᵘ`): the right reaches `P ↑ c`, and the value relation
--     holds of P.  The value-level case 6 replays the right from before
--     its allocation of α′ by a term whose run ends at `P ↑ c`
--     (`proof.LR.CaseBV6`, the left-only case).
--   * Its lemmas, as `proof.LR.Expression`'s and `proof.LR.CastLemma`'s
--     for `ℰ`: backward reduction (`ℰᵘ-anti-≺`, `ℰᵘ-anti-≻`), values
--     (`ℰᵘ-value`), the right's allocation (`antiR₁⁺ᵘ`), a right run
--     (`ℰᵘ-runR`), the replay (`ℰᵘ-replay≻`, `ℰᵘ-replay≺`), and the
--     reading back at P (`ℰᵘ→ℰ`).

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _≤?_; s≤s; z≤n;
  _≤′_; ≤′-refl)
open import Data.Nat.Properties using (≤⇒≤′; ≤′⇒≤; +-assoc; m≤n+m; ≤-refl;
  ≤-reflexive; <⇒≤; ≰⇒>; m+[n∸m]≡n; n≤1+n)
open import Data.Product using (Σ-syntax; _,_; _×_)
open import Data.Sum using (inj₁; inj₂)
import Data.Empty
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ)
open import Conversion using (Conv↑)
open import CastTerms using (Term; Value; _↑_; renameᵗᵐ)
open import TyStore using (TyStore)
open import Reduction using (StoreChange; StoreChanges; []; _∷_;
  _—↠[_]_; ↠-refl; ↠-step; _—→[_]_; applyStores)
open import proof.Reduction using (_++χ_; composeReduction)
open import proof.Reduction.Determinism using (det-value-run;
  det-value-↠; value-run-stops)
open import proof.DGG.CenterRename using (_∘↪_)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps
open import proof.LR.Relation
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.FrameProps
open import proof.LR.Monotone using (GoodI; GoodI-↑; 𝒱≤-cast)
open import proof.LR.Expression using (stepExt; runs-prefix)
open import proof.LR.CastLemma using (AllocB; RunB; arrW; arrE; arrTags;
  arrOk)
open import proof.LR.Replay using (replayW; replayArr; releaseArr;
  replayExt; releaseExt; OkL; ℰ-replay≻; ℰ-replay≺; 𝒱-release)

------------------------------------------------------------------------
-- The relation
------------------------------------------------------------------------

-- the right value is P ↑ c, with P related to the left value
UV : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
  → Φ ⊢ A ⊑ A′ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Term (ΔL w) → Term (storeR w) → Set
UV d le p w δ Vl Vr =
  Σ[ B ∈ Ty (storeR w) ] Σ[ B′ ∈ Ty (storeR w) ]
  Σ[ c ∈ Conv↑ (storeR w) B B′ ] Σ[ P ∈ Term (storeR w) ]
    ((Vr ≡ P ↑ c) × 𝒱≤ d le p w δ Vl P)

UV-map : ∀ d {n₁ n₁′ n₂ n₂′} {le₁ : n₁′ ≤′ n₁} {le₂ : n₂′ ≤′ n₂}
    {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} {p : Φ ⊢ A ⊑ A′} {w₁ w₂ : World}
    {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)} {δ₂ : Interp Δ Δ′ (ΔL w₂) (ΔR w₂)}
    {Vl : Term (ΔL w₁)} {Vl′ : Term (ΔL w₂)} {Vr : Term (storeR w₁)}
    {Vr′ : Term (storeR w₂)}
  → (∀ {B B′} {c : Conv↑ (storeR w₁) B B′} {P}
       → Vr ≡ P ↑ c → 𝒱≤ d le₁ p w₁ δ₁ Vl P
       → UV d le₂ p w₂ δ₂ Vl′ Vr′)
  → UV d le₁ p w₁ δ₁ Vl Vr → UV d le₂ p w₂ δ₂ Vl′ Vr′
UV-map d f (B , B′ , c , P , eq , r) = f eq r

ℰᵘ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
  → Φ ⊢ A ⊑ A′ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Term (ΔL w) → Term (storeR w) → Set
ℰᵘ d n p w δ = ℰᵍ d n w (λ le w′ e → UV d le p w′ (δ ↑ᴵ e))

------------------------------------------------------------------------
-- Backward reduction
------------------------------------------------------------------------

private
  arrive-back : ∀ d {n₁ n n′} (le₁ : n₁ ≤′ n) {Δ Δ′} {Φ : Corr Δ Δ′}
      {A A′} (p : Φ ⊢ A ⊑ A′) {w : World}
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΔL₁ ΘR₁ Δ₁ ΔL₂ ΘR₂}
      {χsL : StoreChanges (ΔL w) ΔL₁} {χsR : StoreChanges (storeR w) ΘR₁}
      {χsL′ : StoreChanges ΔL₁ ΔL₂} {χsR′ : StoreChanges ΘR₁ ΘR₂}
      {p₁ : Prefix ΘR₁ Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
      (st : Steps (pre w) χsR p₁ ρ)
      (tags : TyVar ΔL₁ → Tag ΔL₁ Δ₁)
      (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
                ≡ renameTag (embedᶜˢ χsL) ρ (tag w X))
      {le : n′ ≤′ n₁} {Vl Vr}
    → Arrive n₁ n′ (mkWorld ΔL₁ Δ₁ tags ΘR₁ p₁ (applyStores χsR (ΣR w)))
        χsL′ χsR′
        (λ le′ w′ e′ → UV d le′ p w′
          ((δ ↑ᴵ stepExt {w = w} χsL χsR st tags ok) ↑ᴵ e′))
        le Vl Vr
    → Arrive n n′ w (χsL ++χ χsL′) (χsR ++χ χsR′)
        (λ le′ w′ e′ → UV d le′ p w′ (δ ↑ᴵ e′))
        (≤′-trans le le₁) Vl Vr
  arrive-back d le₁ p {w} {δ} {ΔL₁} {ΘR₁} {Δ₁} {χsL = χsL} {χsR} {χsL′}
      {χsR′} {p₁} {ρ = ρ} st tags ok {le}
      (Δ₂ , p₂ , ρ′ , st′ , tags′ , ok′ , (B , B′ , c , P , eq , r)) =
    Δ₂ , p₂ , ρ′ ∘↪ ρ , st₂ , tags′ , ok₂ ,
    (B , B′ , c , P , eq ,
      𝒱≤-cast d le (≤′-trans le le₁) p _
        (𝒱≤-Σ′ (sym (applyStores-++ χsR χsR′ (ΣR w)))
          (𝒱≤-resp d le p _ h r)))
    where
    st₂ = Steps-++ st st′
    e₁ = stepExt {w = w} χsL χsR st tags ok
    e′ = stepExt
      {w = mkWorld ΔL₁ Δ₁ tags ΘR₁ p₁ (applyStores χsR (ΣR w))}
      χsL′ χsR′ st′ tags′ ok′

    𝒱≤-Σ′ : ∀ {Θ ΔL ΔR} {tg : TyVar ΔL → Tag ΔL ΔR} {pr : Prefix Θ ΔR}
        {Σ Σ′ : TyStore Θ} → Σ ≡ Σ′
      → {δ′ : Interp _ _ ΔL ΔR} {Vl′ : Term ΔL} {P′ : Term Θ}
      → 𝒱≤ d le p (mkWorld ΔL ΔR tg Θ pr Σ) δ′ Vl′ P′
      → 𝒱≤ d le p (mkWorld ΔL ΔR tg Θ pr Σ′) δ′ Vl′ P′
    𝒱≤-Σ′ refl x = x

    ok₂ : ∀ X → tags′ (toRenameᵗ (embedᶜˢ (χsL ++χ χsL′)) X)
      ≡ renameTag (embedᶜˢ (χsL ++χ χsL′)) (ρ′ ∘↪ ρ) (tag w X)
    ok₂ X =
      subst (λ a → tags′ (toRenameᵗ a X) ≡ renameTag a (ρ′ ∘↪ ρ) (tag w X))
        (sym (embedᶜˢ-++ χsL χsL′))
        (tags≡ (⊒-trans e′ e₁) X)

    h : (δ ↑ᴵ e₁) ↑ᴵ e′
      ≈ᴵ δ ↑ᴵ stepExt {w = w} (χsL ++χ χsL′) (χsR ++χ χsR′) st₂ tags′ ok₂
    h = ≈ᴵ-trans (↑ᴵ-trans δ e′ e₁)
          (transportI-≡ (sym (embedᶜˢ-++ χsL χsL′)) refl δ)

ℰᵘ-anti-≺ : ∀ {j n₁} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΔL₁ ΘR₁ Δ₁}
    {Ml : Term (ΔL w)} {Ml′ : Term ΔL₁} {Mr : Term (storeR w)}
    {Mr′ : Term ΘR₁}
    {χsL : StoreChanges (ΔL w) ΔL₁} {χsR : StoreChanges (storeR w) ΘR₁}
    {p₁ : Prefix ΘR₁ Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → Ml —→^ j [ χsL ] Ml′
  → Mr —↠[ χsR ] Mr′
  → (st : Steps (pre w) χsR p₁ ρ)
  → (tags : TyVar ΔL₁ → Tag ΔL₁ Δ₁)
  → (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
            ≡ renameTag (embedᶜˢ χsL) ρ (tag w X))
  → ℰᵘ ≺ n₁ p (mkWorld ΔL₁ Δ₁ tags ΘR₁ p₁ (applyStores χsR (ΣR w)))
      (δ ↑ᴵ stepExt {w = w} χsL χsR st tags ok) Ml′ Mr′
  → ℰᵘ ≺ (j + n₁) p w δ Ml Mr
ℰᵘ-anti-≺ p sl sr st tags ok (inj₁ (Δ″ , χs , N , ss)) =
  inj₁ (Δ″ , _ , N , steps-++ sl ss)
ℰᵘ-anti-≺ {j} p sl sr st tags ok (inj₂ (inj₁ (k , Δ″ , χs , k<n₁ , ss))) =
  inj₂ (inj₁ (j + k , Δ″ , _ , +-monoʳ-<′ j k<n₁ , steps-++ sl ss))
  where
  +-monoʳ-<′ : ∀ j {k n} → k Data.Nat.< n → j + k Data.Nat.< j + n
  +-monoʳ-<′ zero lt = lt
  +-monoʳ-<′ (suc j) lt = s≤s (+-monoʳ-<′ j lt)
ℰᵘ-anti-≺ {j} {n₁} p {χsL = χsL} {χsR} sl sr st tags ok
    (inj₂ (inj₂ (k , n′ , le , ΔL₂ , χsL′ , Vl , ΘR₂ , χsR′ , Vr ,
      eq , sl′ , sr′ , vl , vr , a))) =
  inj₂ (inj₂ (j + k , n′ , ≤′-trans le (≤⇒≤′ (m≤n+m n₁ j)) ,
    ΔL₂ , _ , Vl , ΘR₂ , _ , Vr ,
    trans (+-assoc j k n′) (cong (j +_) eq) ,
    steps-++ sl sl′ , composeReduction sr sr′ , vl , vr ,
    arrive-back ≺ (≤⇒≤′ (m≤n+m n₁ j)) p
      {χsL = χsL} {χsR} {χsL′} {χsR′} st tags ok a))

ℰᵘ-anti-≻ : ∀ {j n₁} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΔL₁ ΘR₁ Δ₁}
    {Ml : Term (ΔL w)} {Ml′ : Term ΔL₁} {Mr : Term (storeR w)}
    {Mr′ : Term ΘR₁}
    {χsL : StoreChanges (ΔL w) ΔL₁} {χsR : StoreChanges (storeR w) ΘR₁}
    {p₁ : Prefix ΘR₁ Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → Ml —↠[ χsL ] Ml′
  → Mr —→^ j [ χsR ] Mr′
  → (st : Steps (pre w) χsR p₁ ρ)
  → (tags : TyVar ΔL₁ → Tag ΔL₁ Δ₁)
  → (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
            ≡ renameTag (embedᶜˢ χsL) ρ (tag w X))
  → ℰᵘ ≻ n₁ p (mkWorld ΔL₁ Δ₁ tags ΘR₁ p₁ (applyStores χsR (ΣR w)))
      (δ ↑ᴵ stepExt {w = w} χsL χsR st tags ok) Ml′ Mr′
  → ℰᵘ ≻ (j + n₁) p w δ Ml Mr
ℰᵘ-anti-≻ p sl sr st tags ok (inj₁ (Δ″ , χs , N , ss)) =
  inj₁ (Δ″ , _ , N , steps-++ sr ss)
ℰᵘ-anti-≻ p sl sr st tags ok (inj₂ (inj₁ (Δ″ , χs , b))) =
  inj₂ (inj₁ (Δ″ , _ , composeReduction sl b))
ℰᵘ-anti-≻ {j} {n₁} p {χsL = χsL} {χsR} sl sr st tags ok
    (inj₂ (inj₂ (k , n′ , le , ΔL₂ , χsL′ , Vl , ΘR₂ , χsR′ , Vr ,
      eq , sl′ , sr′ , vl , vr , a))) =
  inj₂ (inj₂ (j + k , n′ , ≤′-trans le (≤⇒≤′ (m≤n+m n₁ j)) ,
    ΔL₂ , _ , Vl , ΘR₂ , _ , Vr ,
    trans (+-assoc j k n′) (cong (j +_) eq) ,
    composeReduction sl sl′ , steps-++ sr sr′ , vl , vr ,
    arrive-back ≻ (≤⇒≤′ (m≤n+m n₁ j)) p
      {χsL = χsL} {χsR} {χsL′} {χsR′} st tags ok a))

------------------------------------------------------------------------
-- Values, the right's allocation, and a right run
------------------------------------------------------------------------

ℰᵘ-value : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl : Term (ΔL w)}
    {P : Term (storeR w)} {B B′} {c : Conv↑ (storeR w) B B′}
  → Value Vl → Value (P ↑ c) → 𝒱 d n p w δ Vl P
  → ℰᵘ d n p w δ Vl (P ↑ c)
ℰᵘ-value ≺ n p w {δ} {Vl} {P} {c = c} vl vr r =
  inj₂ (inj₂ (zero , n , ≤′-refl , ΔL w , [] , Vl , storeR w , [] , P ↑ c ,
    refl , none , ↠-refl , vl , vr , ΔR w , pre w , id↪ᵗ , done refl ,
    tag w , tags≡ (⊒-refl w) ,
    (_ , _ , c , P , refl , 𝒱-resp ≺ n p w (≈ᴵ-sym (↑ᴵ-refl {w = w} δ)) r)))
ℰᵘ-value ≻ n p w {δ} {Vl} {P} {c = c} vl vr r =
  inj₂ (inj₂ (zero , n , ≤′-refl , ΔL w , [] , Vl , storeR w , [] , P ↑ c ,
    refl , ↠-refl , none , vl , vr , ΔR w , pre w , id↪ᵗ , done refl ,
    tag w , tags≡ (⊒-refl w) ,
    (_ , _ , c , P , refl , 𝒱-resp ≻ n p w (≈ᴵ-sym (↑ᴵ-refl {w = w} δ)) r)))

-- the right's allocation step, counted in `≻`
antiR₁⁺ᵘ : ∀ d {n} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΘR Δ₁} {Ml : Term (ΔL w)}
    {Mr : Term (storeR w)} {Mr′ : Term ΘR} {χR : StoreChange (storeR w) ΘR}
    {p₁ : Prefix ΘR Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → Mr —→[ χR ] Mr′
  → (st : Steps (pre w) (χR ∷ []) p₁ ρ)
  → (tags : TyVar (ΔL w) → Tag (ΔL w) Δ₁)
  → (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ ([] {ΔL w})) X)
            ≡ renameTag (embedᶜˢ ([] {ΔL w})) ρ (tag w X))
  → (∀ {s} → s ≤ n → AllocB d s n
       → ℰᵘ d s p
           (mkWorld (ΔL w) Δ₁ tags ΘR p₁ (applyStores (χR ∷ []) (ΣR w)))
           (δ ↑ᴵ stepExt {w = w} [] (χR ∷ []) st tags ok) Ml Mr′)
  → ℰᵘ d n p w δ Ml Mr
antiR₁⁺ᵘ ≺ p sr st tags ok k =
  ℰᵘ-anti-≺ p none (↠-step sr ↠-refl) st tags ok (k ≤-refl ≤-refl)
antiR₁⁺ᵘ ≻ {zero} p sr st tags ok k = inj₁ (_ , [] , _ , none)
antiR₁⁺ᵘ ≻ {suc s} p sr st tags ok k =
  ℰᵘ-anti-≻ p ↠-refl (more sr none) st tags ok (k (n≤1+n s) ≤-refl)

-- the left is a value and the right runs to `P ↑ c`
ℰᵘ-runR : ∀ d {s} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml : Term (ΔL w)}
    {Mr : Term (storeR w)} {k Θ′} {χs : StoreChanges (storeR w) Θ′}
    {P : Term Θ′} {B B′} {c : Conv↑ Θ′ B B′}
  → Value Ml → Mr —→^ k [ χs ] P ↑ c → Value (P ↑ c)
  → (∀ {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ} (st : Steps (pre w) χs p₁ ρ) {m}
       → RunB d k m s → 𝒱 d m q (arrW w st) (δ ↑ᴵ arrE w st) Ml P)
  → ℰᵘ d s q w δ Ml Mr
ℰᵘ-runR ≺ {s} q w {χs = χs} vl run vW H with steps (pre w) χs
ℰᵘ-runR ≺ {s} q w {χs = χs} vl run vW H | Δ₁ , p₁ , ρ , st =
  ℰᵘ-anti-≺ q none (steps→↠ run) st (arrTags w ρ) (arrOk w ρ)
    (ℰᵘ-value ≺ s q _ vl vW (H st ≤-refl))
ℰᵘ-runR ≻ {s} q w {k = k} vl run vW H with k ≤? s
ℰᵘ-runR ≻ {s} q w {k = k} vl run vW H | no k≰s =
  inj₁ (runs-prefix run (<⇒≤ (≰⇒> k≰s)))
ℰᵘ-runR ≻ {s} q w {δ = δ} {Ml} {Mr} {k = k} {χs = χs} vl run vW H
    | yes k≤s with steps (pre w) χs
ℰᵘ-runR ≻ {s} q w {δ = δ} {Ml} {Mr} {k = k} {χs = χs} vl run vW H
    | yes k≤s | Δ₁ , p₁ , ρ , st =
  subst (λ m → ℰᵘ ≻ m q w δ Ml Mr) (m+[n∸m]≡n k≤s)
    (ℰᵘ-anti-≻ q ↠-refl run st (arrTags w ρ) (arrOk w ρ)
      (ℰᵘ-value ≻ (s ∸ k) q _ vl vW
        (H st (≤-reflexive (m+[n∸m]≡n k≤s)))))

------------------------------------------------------------------------
-- The replay, and the reading back at P
------------------------------------------------------------------------


-- the right value P ↑ c read back at P
ℰᵘ→ℰ : ∀ d m {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml : Term (ΔL w)}
    {P : Term (storeR w)} {B B′} {c : Conv↑ (storeR w) B B′}
  → Value P → Value (P ↑ c) → ℰᵘ d m q w δ Ml (P ↑ c) → ℰ d m q w δ Ml P
ℰᵘ→ℰ ≺ m q w vP vPc (inj₁ ru) = inj₁ ru
ℰᵘ→ℰ ≺ m q w vP vPc (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵘ→ℰ ≺ m q w vP vPc
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , st , tags , ok , a)))
    with det-value-↠ none vPc sr vr
ℰᵘ→ℰ ≺ m q w vP vPc
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , st , tags , ok ,
      (B₁ , B₁′ , c₁ , P₁ , refl , x))))
    | refl =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , _ , [] , P₁ , eq , sl ,
    ↠-refl , vl , vP , Δ′ , p′ , ρ , st , tags , ok , x))
ℰᵘ→ℰ ≻ zero q w vP vPc (inj₁ ru) = inj₁ (_ , [] , _ , none)
ℰᵘ→ℰ ≻ (suc m) q w vP vPc (inj₁ (Δ″ , χs , N , ss)) =
  ⊥-elim (noSteps (value-run-stops none vPc ss))
  where
  noSteps : ∀ {k} → suc k ≤ zero → Data.Empty.⊥
  noSteps ()
ℰᵘ→ℰ ≻ m q w vP vPc (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵘ→ℰ ≻ m q w vP vPc
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , st , tags , ok , a)))
    with det-value-run none vPc sr vr
ℰᵘ→ℰ ≻ m q w vP vPc
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , st , tags , ok ,
      (B₁ , B₁′ , c₁ , P₁ , refl , x))))
    | refl , refl =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , _ , [] , P₁ , eq , sl ,
    none , vl , vP , Δ′ , p′ , ρ , st , tags , ok , x))

-- the replay against a term whose run ends at `P ↑ c`, read back at P
module ReplayU {w′ : World} {Θ₁ Θ₂} (p₀ : Prefix Θ₁ (ΔR w′))
    (room : Prefix Θ₂ (ΔR w′)) {k₀} {χs₀ : StoreChanges Θ₁ Θ₂}
    {Σ₁ : TyStore Θ₁} {Mr : Term Θ₁} {P : Term Θ₂} {B B′}
    {c : Conv↑ Θ₂ B B′} (σ : Θ₂ ↪ᵗ storeR w′)
    {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    {δ : Interp Δ Δ′ (ΔL w′) (ΔR w′)} {Ml : Term (ΔL w′)}
    (ch : Coh room (pre w′) σ id↪ᵗ)
    (hR : StoreRen σ (applyStores χs₀ Σ₁) (ΣR w′))
    (g : GoodI δ) (r : Mr —→^ k₀ [ χs₀ ] P ↑ c) (vP : Value P)
    (vPc : Value (P ↑ c))
  where

  mv : ∀ d {n} {ΔL′} {χsL : StoreChanges (ΔL w′) ΔL′}
       (st : Steps p₀ χs₀ room id↪ᵗ) {tags} (ok : OkL w′ χsL tags)
       {n′} (le : n′ ≤′ n) Vl
    → UV d le q (replayArr w′ room tags (applyStores χs₀ Σ₁))
        (δ ↑ᴵ replayExt {w′ = w′} {p₀ = p₀} {room = room} {χsL = χsL}
          {χs₀} {Σ₁} st {tags} ok) Vl (P ↑ c)
    → UV d le q (releaseArr w′ tags)
        (δ ↑ᴵ releaseExt {w′ = w′} {χsL = χsL} {tags = tags} ok) Vl
        (renameᵗᵐ σ (P ↑ c))
  mv d {χsL = χsL} st {tags} ok {n′} le Vl
      (B₁ , B₁′ , c₁ , P₁ , refl , x) =
    _ , _ , _ , renameᵗᵐ σ P₁ , refl ,
    𝒱≤-cast d ≤′-refl le q _ {δ = δ ↑ᴵ e′}
      (𝒱-release d n′ q (releaseArr w′ tags) room σ ch hR
        {δ = δ ↑ᴵ e′} (GoodI-↑ {δ = δ} g e′)
        (𝒱≤-cast d le ≤′-refl q _ {δ = δ ↑ᴵ e′} x))
    where
    e′ = releaseExt {w′ = w′} {χsL = χsL} {tags = tags} ok

  replay≻ : ∀ {n} → ℰᵘ ≻ (k₀ + n) q (replayW w′ p₀ Σ₁) δ Ml Mr
    → ℰ ≻ n q w′ δ Ml (renameᵗᵐ σ P)
  replay≻ {n} h =
    ℰᵘ→ℰ ≻ n q w′ (renameᵗᵐ-preserves-Value σ vP)
      (renameᵗᵐ-preserves-Value σ vPc)
      (ℰ-replay≻ p₀ room σ
        {VR = λ le w e → UV ≻ le q w (δ ↑ᴵ e)}
        {VR′ = λ le w e → UV ≻ le q w (δ ↑ᴵ e)} r vPc
        (λ {ΔL′} {χsL} st {tags} ok le Vl x →
          mv≻ {χsL = χsL} st {tags} ok le Vl x) h)
    where
    mv≻ : ∀ {ΔL′} {χsL : StoreChanges (ΔL w′) ΔL′}
         (st : Steps p₀ χs₀ room id↪ᵗ) {tags} (ok : OkL w′ χsL tags)
         (le : n ≤′ k₀ + n) Vl
      → UV ≻ le q (replayArr w′ room tags (applyStores χs₀ Σ₁))
          (δ ↑ᴵ replayExt {w′ = w′} {p₀ = p₀} {room = room} {χsL = χsL}
            {χs₀} {Σ₁} st {tags} ok) Vl (P ↑ c)
      → UV ≻ (≤′-refl {n}) q (releaseArr w′ tags)
          (δ ↑ᴵ releaseExt {w′ = w′} {χsL = χsL} {tags = tags} ok) Vl
          (renameᵗᵐ σ (P ↑ c))
    mv≻ {χsL = χsL} st {tags} ok le Vl (B₁ , B₁′ , c₁ , P₁ , refl , x) =
      _ , _ , _ , renameᵗᵐ σ P₁ , refl ,
      𝒱-release ≻ n q (releaseArr w′ tags) room σ ch hR
        {δ = δ ↑ᴵ e′} (GoodI-↑ {δ = δ} g e′)
        (𝒱≤-cast ≻ le ≤′-refl q _ {δ = δ ↑ᴵ e′} x)
      where
      e′ = releaseExt {w′ = w′} {χsL = χsL} {tags = tags} ok

  replay≺ : ∀ {n} → ℰᵘ ≺ n q (replayW w′ p₀ Σ₁) δ Ml Mr
    → ℰ ≺ n q w′ δ Ml (renameᵗᵐ σ P)
  replay≺ {n} h =
    ℰᵘ→ℰ ≺ n q w′ (renameᵗᵐ-preserves-Value σ vP)
      (renameᵗᵐ-preserves-Value σ vPc)
      (ℰ-replay≺ p₀ room σ
        {VR = λ le w e → UV ≺ le q w (δ ↑ᴵ e)}
        {VR′ = λ le w e → UV ≺ le q w (δ ↑ᴵ e)} r vPc
        (λ {ΔL′} {χsL} st ok le Vl x → mv ≺ {χsL = χsL} st ok le Vl x) h)
