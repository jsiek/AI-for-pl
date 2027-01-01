module proof.LR.Observe where

-- File Charter:
--   * Reading free theorems off the relation of the dynamic gradual
--     guarantee (notes/one-relation.md).
--   * `PRel`: a stage-indexed relation between terms of any two stores,
--     kept by renaming and closed downward; `atomOf` makes it an atom of
--     a new name's entry.
--   * `𝒪 d n w P M M′`: the expression closure whose results are related
--     by P.  The two sides may have unrelated types (ℕ against 𝔹), so
--     `ℰ`, whose results are related at one precision, does not state
--     it.  Backward reduction (`𝒪-anti-≺`, `𝒪-anti-≻`), pure steps, and
--     the bind lemma (`𝒪-bind`), through any number of frames.
--   * Adequacy (`observe≺`, `observe≻`): if the counted side of related
--     closed programs returns a value, then so does the other (or, when
--     the right is counted, the left blames), and P relates the values.
--     If the right blames, so does the left (`blames≻`).

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; List; map)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _≤′_; ≤′-refl; s≤s)
open import Data.Nat.Properties using (≤⇒≤′; +-assoc; m≤n+m; +-monoʳ-<;
  +-cancelˡ-≡; ≤′⇒≤)
open import Data.Product using (Σ-syntax; _,_; _×_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans;
  cong; subst)
open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_)
open import CastTerms using (Term; Value; blame; renameᵗᵐ)
open import Reduction using (StoreChanges; []; _∷_; keep; bind; _—→_; _—→[_]_;
  _—↠[_]_; ↠-refl; ↠-step; pure-step; applyStores)
open import proof.Reduction using (_++χ_; composeReduction)
open import proof.Reduction.Determinism using (det-value-run; value-run-stops)
open import Level using (Lift; lift)
open import proof.LR.Steps
open import proof.LR.FrameProps
open import proof.LR.Relation
open import proof.LR.Guarantee using (valBlame; longer; noExtend; ↠→^; w₀)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.StoreSteps using (Prefix; Steps; done; more; ∘↪-idˡ;
  Steps-keep; Steps-++)
open import proof.LR.Expression using (okL)
open import proof.LR.TyAppReveal using (okNew)
open import proof.LR.Frame

------------------------------------------------------------------------
-- Relations between results
------------------------------------------------------------------------

record PRel : Set₁ where
  field
    rel : ∀ {m n} → ℕ → Term m → Term n → Set
    relRen : ∀ {m n m′ n′} (πL : m ↪ᵗ m′) (πR : n ↪ᵗ n′) {k V V′}
      → rel k V V′ → rel k (renameᵗᵐ πL V) (renameᵗᵐ πR V′)
    relDown : ∀ {m n k} {V : Term m} {V′ : Term n}
      → rel (suc k) V V′ → rel k V V′

open PRel public

atomOf : ∀ {Θ Θ′} → PRel → AtomRel Θ Θ′
atomRel (atomOf P) ρl ρr ι k V V′ = rel P k V V′
atomMono (atomOf P) πL πR πS h r = relRen P πL πS r
atomDown (atomOf P) r = relDown P r

------------------------------------------------------------------------
-- Several frames, innermost first
------------------------------------------------------------------------

Frames : TyCtx → Set
Frames Δ = List (Frame Δ)

plugs : ∀ {Δ} → Frames Δ → Term Δ → Term Δ
plugs [] M = M
plugs (F ∷ Fs) M = plugs Fs (plug F M)

renFs : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → Frames Δ → Frames Δ′
renFs ρ = map (renameFrame ρ)

plugs-steps : ∀ {Δ Δ′ k} (Fs : Frames Δ) {M : Term Δ} {N : Term Δ′}
    {χs : StoreChanges Δ Δ′}
  → M —→^ k [ χs ] N → plugs Fs M —→^ k [ χs ] plugs (renFs (embedᶜˢ χs) Fs) N
plugs-steps [] ss = ss
plugs-steps (F ∷ Fs) ss = plugs-steps Fs (frame-steps F ss)

plugs-↠ : ∀ {Δ Δ′} (Fs : Frames Δ) {M : Term Δ} {N : Term Δ′}
    {χs : StoreChanges Δ Δ′}
  → M —↠[ χs ] N → plugs Fs M —↠[ χs ] plugs (renFs (embedᶜˢ χs) Fs) N
plugs-↠ [] ss = ss
plugs-↠ (F ∷ Fs) ss = plugs-↠ Fs (frame-↠ F ss)

-- blame passes through the frames, or the steps run out
Blames : ∀ {Δ} → ℕ → Term Δ → Set
Blames {Δ} n M = Runs M n
  ⊎ (Σ[ k ∈ ℕ ] Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges Δ Δ′ ]
       (k < n × (M —→^ k [ χs ] blame)))

blames-plugs : ∀ {Δ n} (Fs : Frames Δ) {M : Term Δ}
  → Blames n M → Blames n (plugs Fs M)
blames-plugs [] b = b
blames-plugs (F ∷ Fs) (inj₁ (Δ″ , χs , N , ss)) =
  blames-plugs Fs (inj₁ (Δ″ , χs , _ , frame-steps F ss))
blames-plugs (F ∷ Fs) (inj₂ (k , Δ″ , χs , lt , ss)) with ≤⇒≤′ lt
blames-plugs (F ∷ Fs) (inj₂ (k , Δ″ , χs , lt , ss)) | ≤′-refl =
  blames-plugs Fs
    (inj₁ (Δ″ , _ , _ , steps-snoc (frame-steps F ss) (frame-blame _)))
blames-plugs (F ∷ Fs) (inj₂ (k , Δ″ , χs , lt , ss)) | _≤′_.≤′-step lt′ =
  blames-plugs Fs (inj₂ (suc k , Δ″ , _ , s≤s (≤′⇒≤ lt′) ,
    steps-snoc (frame-steps F ss) (frame-blame _)))

blame-↠ : ∀ {Δ Δ′} (Fs : Frames Δ) {M : Term Δ} {χs : StoreChanges Δ Δ′}
  → M —↠[ χs ] blame
  → Σ[ χs′ ∈ StoreChanges Δ Δ′ ] (plugs Fs M —↠[ χs′ ] blame)
blame-↠ [] b = _ , b
blame-↠ (F ∷ Fs) b =
  blame-↠ Fs (composeReduction (frame-↠ F b)
    (↠-step (frame-blame _) ↠-refl))

------------------------------------------------------------------------
-- Adequacy
------------------------------------------------------------------------

-- the right returns a value related to W at stage n
Returnsᴿ : PRel → ℕ → ∀ {m} → Term m → Term 0 → Set
Returnsᴿ P n W M′ =
  Σ[ m′ ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 m′ ] Σ[ W′ ∈ Term m′ ]
    ((M′ —↠[ χs′ ] W′) × Value W′ × rel P n W W′)

-- the left returns a value related to W′ at stage n
Returnsᴸ : PRel → ℕ → ∀ {m} → Term m → Term 0 → Set
Returnsᴸ P n W′ M =
  Σ[ m′ ∈ ℕ ] Σ[ χs ∈ StoreChanges 0 m′ ] Σ[ W ∈ Term m′ ]
    ((M —↠[ χs ] W) × Value W × rel P n W W′)

------------------------------------------------------------------------
-- The closure
------------------------------------------------------------------------

𝒪 : Dir → ℕ → (w : World) → PRel → Rel w
𝒪 d n w P = ℰᵍ d n w (λ {n′} le w′ e V V′ → Lift _ (rel P n′ V V′))

𝒪-zero : ∀ d w P {Ml Mr} → 𝒪 d zero w P Ml Mr
𝒪-zero ≺ w P = inj₁ (_ , _ , _ , none)
𝒪-zero ≻ w P = inj₁ (_ , _ , _ , none)

𝒪-value : ∀ d n w P {Vl Vr}
  → Value Vl → Value Vr → rel P n Vl Vr → 𝒪 d n w P Vl Vr
𝒪-value ≺ n w P vl vr r =
  inj₂ (inj₂ (zero , n , ≤′-refl , ΔL w , [] , _ , storeR w , [] , _ ,
    refl , none , ↠-refl , vl , vr , ΔR w , pre w , id↪ᵗ , done refl ,
    tag w , tags≡ (⊒-refl w) , lift r))
𝒪-value ≻ n w P vl vr r =
  inj₂ (inj₂ (zero , n , ≤′-refl , ΔL w , [] , _ , storeR w , [] , _ ,
    refl , ↠-refl , none , vl , vr , ΔR w , pre w , id↪ᵗ , done refl ,
    tag w , tags≡ (⊒-refl w) , lift r))

------------------------------------------------------------------------
-- Backward reduction
------------------------------------------------------------------------

module _ (P : PRel) {w : World} {ΔL₁ ΘR₁ Δ₁}
    {χsL : StoreChanges (ΔL w) ΔL₁} {χsR : StoreChanges (storeR w) ΘR₁}
    {p₁ : Prefix ΘR₁ Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
    (st : Steps (pre w) χsR p₁ ρ) (tags : TyVar ΔL₁ → Entry ΔL₁ Δ₁)
    (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
              ≡ renE (embedᶜˢ χsL) ρ (tag w X)) where

  private
    w₁ : World
    w₁ = mkWorld ΔL₁ Δ₁ tags ΘR₁ p₁ (applyStores χsR (ΣR w))

    ok₂ : ∀ {ΔL₂ Δ₂} (χsL′ : StoreChanges ΔL₁ ΔL₂) {ρ′ : Δ₁ ↪ᵗ Δ₂}
        {tags′ : TyVar ΔL₂ → Entry ΔL₂ Δ₂} {ΘR₂}
        {χsR′ : StoreChanges ΘR₁ ΘR₂} {p₂}
      → Steps p₁ χsR′ p₂ ρ′
      → (∀ X → tags′ (toRenameᵗ (embedᶜˢ χsL′) X)
               ≡ renE (embedᶜˢ χsL′) ρ′ (tags X))
      → ∀ X → tags′ (toRenameᵗ (embedᶜˢ (χsL ++χ χsL′)) X)
              ≡ renE (embedᶜˢ (χsL ++χ χsL′)) (ρ′ ∘↪ ρ) (tag w X)
    ok₂ χsL′ {ρ′} {tags′} {χsR′ = χsR′} st′ ok′ X =
      subst (λ a → tags′ (toRenameᵗ a X)
               ≡ renE a (ρ′ ∘↪ ρ) (tag w X))
        (sym (embedᶜˢ-++ χsL χsL′))
        (tags≡ (⊒-trans (stepExt {w = w₁} χsL′ χsR′ st′ tags′ ok′)
          (stepExt {w = w} χsL χsR st tags ok)) X)

  𝒪-anti-≺ : ∀ {j n Ml Ml′ Mr Mr′}
    → Ml —→^ j [ χsL ] Ml′ → Mr —↠[ χsR ] Mr′
    → 𝒪 ≺ n w₁ P Ml′ Mr′ → 𝒪 ≺ (j + n) w P Ml Mr
  𝒪-anti-≺ sl sr (inj₁ (Δ″ , χs , N , ss)) =
    inj₁ (Δ″ , _ , N , steps-++ sl ss)
  𝒪-anti-≺ {j} sl sr (inj₂ (inj₁ (k , Δ″ , χs , lt , ss))) =
    inj₂ (inj₁ (j + k , Δ″ , _ , +-monoʳ-< j lt , steps-++ sl ss))
  𝒪-anti-≺ {j} {n} sl sr
      (inj₂ (inj₂ (k , n′ , le , ΔL₂ , χsL′ , Vl , ΘR₂ , χsR′ , Vr ,
        eq , sl′ , sr′ , vl , vr , Δ₂ , p₂ , ρ′ , st′ , tags′ , ok′ , r))) =
    inj₂ (inj₂ (j + k , n′ , ≤′-trans le (≤⇒≤′ (m≤n+m n j)) ,
      ΔL₂ , _ , Vl , ΘR₂ , _ , Vr ,
      trans (+-assoc j k n′) (cong (j +_) eq) ,
      steps-++ sl sl′ , composeReduction sr sr′ , vl , vr ,
      Δ₂ , p₂ , ρ′ ∘↪ ρ , Steps-++ st st′ , tags′ ,
      ok₂ χsL′ {tags′ = tags′} st′ ok′ , r))

  𝒪-anti-≻ : ∀ {j n Ml Ml′ Mr Mr′}
    → Ml —↠[ χsL ] Ml′ → Mr —→^ j [ χsR ] Mr′
    → 𝒪 ≻ n w₁ P Ml′ Mr′ → 𝒪 ≻ (j + n) w P Ml Mr
  𝒪-anti-≻ sl sr (inj₁ (Δ″ , χs , N , ss)) =
    inj₁ (Δ″ , _ , N , steps-++ sr ss)
  𝒪-anti-≻ sl sr (inj₂ (inj₁ (Δ″ , χs , b))) =
    inj₂ (inj₁ (Δ″ , _ , composeReduction sl b))
  𝒪-anti-≻ {j} {n} sl sr
      (inj₂ (inj₂ (k , n′ , le , ΔL₂ , χsL′ , Vl , ΘR₂ , χsR′ , Vr ,
        eq , sl′ , sr′ , vl , vr , Δ₂ , p₂ , ρ′ , st′ , tags′ , ok′ , r))) =
    inj₂ (inj₂ (j + k , n′ , ≤′-trans le (≤⇒≤′ (m≤n+m n j)) ,
      ΔL₂ , _ , Vl , ΘR₂ , _ , Vr ,
      trans (+-assoc j k n′) (cong (j +_) eq) ,
      composeReduction sl sl′ , steps-++ sr sr′ , vl , vr ,
      Δ₂ , p₂ , ρ′ ∘↪ ρ , Steps-++ st st′ , tags′ ,
      ok₂ χsL′ {tags′ = tags′} st′ ok′ , r))

-- a step on each side that keeps the stores
𝒪-keep : ∀ d n w P {Ml Ml′ Mr Mr′}
  → Ml —→[ keep ] Ml′ → Mr —→[ keep ] Mr′
  → 𝒪 d n w P Ml′ Mr′ → 𝒪 d (suc n) w P Ml Mr
𝒪-keep ≺ n w P sl sr r =
  𝒪-anti-≺ P {w = w} (Steps-keep (pre w)) (tag w) (okL w)
    (more sl none) (↠-step sr ↠-refl) r
𝒪-keep ≻ n w P sl sr r =
  𝒪-anti-≻ P {w = w} (Steps-keep (pre w)) (tag w) (okL w)
    (↠-step sl ↠-refl) (more sr none) r

𝒪-pure : ∀ d n w P {Ml Ml′ Mr Mr′}
  → Ml —→ Ml′ → Mr —→ Mr′ → 𝒪 d n w P Ml′ Mr′ → 𝒪 d (suc n) w P Ml Mr
𝒪-pure d n w P sl sr = 𝒪-keep d n w P (pure-step sl) (pure-step sr)

-- a counted pure step on the left alone
𝒪-pureL : ∀ n w P {Ml Ml′ Mr}
  → Ml —→ Ml′ → 𝒪 ≺ n w P Ml′ Mr → 𝒪 ≺ (suc n) w P Ml Mr
𝒪-pureL n w P sl r =
  𝒪-anti-≺ P {w = w} (done refl) (tag w) (okL w)
    (more (pure-step sl) none) ↠-refl r

-- both sides allocate, at a new pair of names
𝒪-pair : ∀ d n w P (np : NewPair w) (t : Entry (suc (ΔL w)) (ΔRᴺ np))
    {T Ml Ml′ Mr Mr′}
  → Ml —→^ 1 [ bind T ∷ [] ] Ml′ → Mr —→^ 1 [ bind (Ar np) ∷ [] ] Mr′
  → 𝒪 d n (pairW w np t) P Ml′ Mr′ → 𝒪 d (suc n) w P Ml Mr
𝒪-pair ≺ n w P np t sl sr r =
  𝒪-anti-≺ P {w = w}
    (more (stepᴺ np) (done refl) (sym (∘↪-idˡ (ρᴺ np))))
    (newTags w (ρᴺ np) t) (okNew w (ρᴺ np) t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    sl (steps→↠ sr) r
𝒪-pair ≻ n w P np t sl sr r =
  𝒪-anti-≻ P {w = w}
    (more (stepᴺ np) (done refl) (sym (∘↪-idˡ (ρᴺ np))))
    (newTags w (ρᴺ np) t) (okNew w (ρᴺ np) t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (steps→↠ sl) sr r

-- only the left allocates, counted
𝒪-only : ∀ n w P (t : Entry (suc (ΔL w)) (ΔR w))
    {T Ml Ml′ Mr}
  → Ml —→^ 1 [ bind T ∷ [] ] Ml′
  → 𝒪 ≺ n (leftW w t) P Ml′ Mr → 𝒪 ≺ (suc n) w P Ml Mr
𝒪-only n w P t sl r =
  𝒪-anti-≺ P {w = w} (done refl) (newTags w id↪ᵗ t)
    (okNew w id↪ᵗ t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ)) sl ↠-refl r

------------------------------------------------------------------------
-- The bind lemma
------------------------------------------------------------------------

𝒪-bind : ∀ d n w P {VR : VRel n w} (Fl : Frames (ΔL w))
    (Fr : Frames (storeR w)) {Ml Mr}
  → ℰᵍ d n w VR Ml Mr
  → (∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) → ∀ {Vl Vr}
       → Value Vl → Value Vr → VR le w′ e Vl Vr
       → 𝒪 d n′ w′ P (plugs (renFs (ρL e) Fl) Vl)
           (plugs (renFs (ρS e) Fr) Vr))
  → 𝒪 d n w P (plugs Fl Ml) (plugs Fr Mr)
𝒪-bind ≺ n w P Fl Fr (inj₁ r) K = inj₁ (runs r)
  where
  runs : Runs _ n → Runs _ n
  runs (Δ″ , χs , N , ss) = Δ″ , χs , _ , plugs-steps Fl ss
𝒪-bind ≺ n w P Fl Fr (inj₂ (inj₁ b)) K with blames-plugs Fl (inj₂ b)
𝒪-bind ≺ n w P Fl Fr (inj₂ (inj₁ b)) K | inj₁ r = inj₁ r
𝒪-bind ≺ n w P Fl Fr (inj₂ (inj₁ b)) K | inj₂ b′ = inj₂ (inj₁ b′)
𝒪-bind ≺ n w P Fl Fr {Ml} {Mr}
    (inj₂ (inj₂ (k , n′ , le , ΔL₁ , χsL , Vl , ΘR₁ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , r))) K =
  subst (λ m → 𝒪 ≺ m w P (plugs Fl Ml) (plugs Fr Mr)) eq
    (𝒪-anti-≺ P {w = w} st tags ok (plugs-steps Fl sl) (plugs-↠ Fr sr)
      (K (stepExt {w = w} χsL χsR st tags ok) le vl vr r))
𝒪-bind ≻ n w P Fl Fr (inj₁ (Δ″ , χs , N , ss)) K =
  inj₁ (Δ″ , χs , _ , plugs-steps Fr ss)
𝒪-bind ≻ n w P Fl Fr (inj₂ (inj₁ (Δ″ , χs , b))) K =
  inj₂ (inj₁ (Δ″ , blame-↠ Fl b))
𝒪-bind ≻ n w P Fl Fr {Ml} {Mr}
    (inj₂ (inj₂ (k , n′ , le , ΔL₁ , χsL , Vl , ΘR₁ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , r))) K =
  subst (λ m → 𝒪 ≻ m w P (plugs Fl Ml) (plugs Fr Mr)) eq
    (𝒪-anti-≻ P {w = w} st tags ok (plugs-↠ Fl sl) (plugs-steps Fr sr)
      (K (stepExt {w = w} χsL χsR st tags ok) le vl vr r))

------------------------------------------------------------------------
-- Adequacy
------------------------------------------------------------------------

observe≺ : ∀ P {M M′ : Term 0} → (∀ n → 𝒪 ≺ n w₀ P M M′)
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → M —↠[ χs ] W → Value W → ∀ n → Returnsᴿ P n W M′
observe≺ P {M} {M′} E {W = W} r v n with ↠→^ r
observe≺ P {M} {M′} E {W = W} r v n | k , rc = go (E (k + suc n))
  where
  go : 𝒪 ≺ (k + suc n) w₀ P M M′ → Returnsᴿ P n W M′
  go (inj₁ (Δ″ , χs₂ , N , ss)) = ⊥-elim (longer k n (value-run-stops rc v ss))
  go (inj₂ (inj₁ (j , Δ″ , χs₂ , lt , ss))) = ⊥-elim (valBlame rc v ss)
  go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
      sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a)))
      with det-value-run rc v sl vl
  go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
      sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , lift a)))
      | refl , refl =
    ΘR′ , χsR , Vr , sr , vr ,
    relDown P (subst (λ i → rel P i Vl Vr) (+-cancelˡ-≡ k _ _ eq) a)

observe≻ : ∀ P {M M′ : Term 0} → (∀ n → 𝒪 ≻ n w₀ P M M′)
  → ∀ {m} {χs : StoreChanges 0 m} {W′ : Term m}
  → M′ —↠[ χs ] W′ → Value W′ → ∀ n
  → Returnsᴸ P n W′ M
    ⊎ (Σ[ m′ ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 m′ ] (M —↠[ χs′ ] blame))
observe≻ P {M} {M′} E {W′ = W′} r v n with ↠→^ r
observe≻ P {M} {M′} E {W′ = W′} r v n | k , rc = go (E (k + suc n))
  where
  go : 𝒪 ≻ (k + suc n) w₀ P M M′ → _
  go (inj₁ (Δ″ , χs₂ , N , ss)) = ⊥-elim (longer k n (value-run-stops rc v ss))
  go (inj₂ (inj₁ (Δ″ , χs₂ , b))) = inj₂ (Δ″ , χs₂ , b)
  go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
      sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a)))
      with det-value-run rc v sr vr
  go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
      sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , lift a)))
      | refl , refl =
    inj₁ (ΔL′ , χsL , Vl , sl , vl ,
      relDown P (subst (λ i → rel P i Vl Vr) (+-cancelˡ-≡ k _ _ eq) a))

blames≻ : ∀ P {M M′ : Term 0} → (∀ n → 𝒪 ≻ n w₀ P M M′)
  → ∀ {m} {χs : StoreChanges 0 m} → M′ —↠[ χs ] blame
  → Σ[ m′ ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 m′ ] (M —↠[ χs′ ] blame)
blames≻ P {M} {M′} E r with ↠→^ r
blames≻ P {M} {M′} E r | k , rc = go (E (suc k))
  where
  go : 𝒪 ≻ (suc k) w₀ P M M′ → _
  go (inj₁ (Δ″ , χs₂ , N , ss)) = ⊥-elim (noExtend rc ss)
  go (inj₂ (inj₁ (Δ″ , χs₂ , b))) = Δ″ , χs₂ , b
  go (inj₂ (inj₂ (k′ , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
      sl , sr , vl , vr , a))) = ⊥-elim (valBlame sr vr rc)
