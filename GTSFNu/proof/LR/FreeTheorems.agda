module proof.LR.FreeTheorems where

-- File Charter:
--   * Free theorems of compiled programs, from the relation that proves
--     the dynamic gradual guarantee (notes/one-relation.md).  No
--     hypothesis (`Resizing`) is needed.
--   * A new name's entry holds a chosen relation (`atomOf R`).  `At` and
--     `AtO` say so of an interpretation's variable, for a new pair of
--     names and for a new left name alone; both are kept by extension.
--   * `atPair`, `atOnly`: a type application is related once its reveal
--     is, at every relation between the two type arguments' values.
--   * `ident-rel` (`∀X. X ⇒ X`), `const-rel` (`∀X. X ⇒ ι`), `choice-rel`
--     (`∀X. X ⇒ X ⇒ X`) and `empty` (`∀X. X`) are parametricity: one
--     program at two types.
--   * `ident-⊑` is parametricity and graduality at once: a program of
--     type `∀X. X ⇒ X` against a less precise one of type `★ ⇒ ★`.

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤′_; ≤′-refl; ≤′-step)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Level using (Lift; lift)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Types
open import Primitives using (Const)
open import TyStore using (TyStore; store-empty; _∋_⦂_; Z∋)
open import Consistency using (Env∼; X♯; _‼_; _↪ᵗ_; toRenameᵗ; id↪ᵗ;
  wk↪ᵗ; ε↪ᵗ; _∘↪_)
  renaming (keep to keepᵗ)
open import Coercion using (_⊢_⇝_; id; _♯_; _♭_; _↦_; renameᵐ⇝;
  〖_,_↑_〗♯; ♯-seal)
open import CastTerms hiding (subst)
open import Reduction
open import Elaborate using (tyApp; compileᴱ)
import GradualTerms as G
open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)
import Imprecision as I
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import proof.TermRename using (renameᵗᵐ-∘; renameᵗᵐ-id)
open import TypeRenaming using (renameᵗ-id)
open import proof.TypeInTermSubst using (typing-renameᵗ; toRename-wk-eq;
  renameᵗᵐ-preserves-Value)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps
open import proof.LR.Relation
open import proof.LR.Frame
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone using (𝒱≤-cast)
open import proof.LR.ConvBase using (sealedL; sealedR; sealedL-inv;
  sealedR-inv)
open import proof.LR.CompatBase using (𝒱⇒; 𝒱ι)
open import proof.LR.TyAppReveal using (entrySealL; peelSealR; IsSeal-≡)
open import proof.LR.Guarantee using (w₀; closedℰ)
open import proof.LR.Meta using (elaboration-preserves-precision)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.Refl using (reflℰ)
open import proof.LR.Observe

private
  variable
    Δ Δ′ Θ Θ′ m n : TyCtx

------------------------------------------------------------------------
-- Closed types and terms, renamed into a store
------------------------------------------------------------------------

none₀ : 0 ⇒ʳ m
none₀ ()

IsTy : Ty 0 → Ty m → Set
IsTy T S = S ≡ renameᵗ none₀ T

isTy₀ : ∀ {T} → IsTy T T
isTy₀ {T} = sym (trans (renameᵗ-cong T (λ ())) (renameᵗ-id T))

isTy-ren : ∀ {T} (ρ : m ⇒ʳ n) {S : Ty m} → IsTy T S → IsTy T (renameᵗ ρ S)
isTy-ren {T = T} ρ refl =
  trans (renameᵗ-comp none₀ ρ T) (renameᵗ-cong T (λ ()))

isTy-≡ : ∀ {T} {S S′ : Ty m} → IsTy T S → IsTy T S′ → S ≡ S′
isTy-≡ e e′ = trans e (sym e′)

-- M is a renaming of the closed term a
IsTm : Term 0 → Term m → Set
IsTm {m} a M = Σ[ ρ ∈ 0 ↪ᵗ m ] M ≡ renameᵗᵐ ρ a

isTm₀ : ∀ {a} → IsTm a a
isTm₀ {a} = id↪ᵗ , sym (renameᵗᵐ-id a)

isTm-ren : ∀ {a} (π : m ↪ᵗ n) {M : Term m}
  → IsTm a M → IsTm a (renameᵗᵐ π M)
isTm-ren {a = a} π (ρ , refl) = π ∘↪ ρ , renameᵗᵐ-∘ π ρ a

isTm-value : ∀ {a} {M : Term m} → IsTm a M → Value a → Value M
isTm-value (ρ , refl) v = renameᵗᵐ-preserves-Value ρ v

∅⊢_⦂_ : Term 0 → Ty 0 → Set
∅⊢ M ⦂ A = ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A

isTm-typed : ∀ {a T} {M : Term m} {S} {Σ : TyStore m}
  → IsTm a M → IsTy T S → ∅⊢ a ⦂ T → ⟨ m , Σ , [] ⟩ ⊢ M ⦂ S
isTm-typed {T = T} (ρ , refl) refl t =
  subst (λ S → ⟨ _ , _ , [] ⟩ ⊢ _ ⦂ S) (renameᵗ-cong T (λ ()))
    (typing-renameᵗ {rho = ρ} (λ ()) t)

-- related at every stage and in every store
Rel∞ : PRel → Term 0 → Term 0 → Set
Rel∞ R a a′ = ∀ k → rel R k a a′

rel-ren : ∀ (R : PRel) {a a′} {M : Term m} {M′ : Term n}
  → Rel∞ R a a′ → IsTm a M → IsTm a′ M′ → ∀ k → rel R k M M′
rel-ren R r (ρ , refl) (ρ′ , refl) k = relRen R ρ ρ′ (r k)

-- both results are the same constant
SameConst : PRel
rel SameConst k V V′ = Σ[ κ ∈ Const ] (V ≡ $ κ × V′ ≡ $ κ)
relRen SameConst πL πR (κ , refl , refl) = κ , refl , refl
relDown SameConst r = r

------------------------------------------------------------------------
-- A variable whose entry holds a chosen relation
------------------------------------------------------------------------

-- X and Y are read at the new pair α, α′, whose payloads R relates
record At (T T′ : Ty 0) (R : PRel) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (X : TyVar Δ) (Y : TyVar Δ′)
    (α : TyVar (ΔL w)) (α′ : TyVar (storeR w)) : Set₁ where
  field
    ρl : 0 ↪ᵗ ΔL w
    ρr : 0 ↪ᵗ ΔR w
    leafA : leaf δ X ≡ seals α [] (rseal (toRenameᵗ (ιʷ w) α′) ∷ [])
              (atom T T′ (atomOf R) ρl ρr)
    rightA : δr δ Y ≡ ＇ toRenameᵗ (ιʷ w) α′
    {bound} : Ty (storeR w)
    storeA : ΣR w ∋ α′ ⦂ bound
    boundA : IsTy T′ bound

open At

At-↑ : ∀ {T T′ R} {w w′ : World} (e : w′ ⊒ w)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {X Y α α′}
  → At T T′ R w δ X Y α α′
  → At T T′ R w′ (δ ↑ᴵ e) X Y (toRenameᵗ (ρL e) α) (toRenameᵗ (ρS e) α′)
ρl (At-↑ e h) = ρL e ∘↪ ρl h
ρr (At-↑ e h) = ρR e ∘↪ ρr h
leafA (At-↑ {T = T} {T′} {R} e {α = α} {α′} h) =
  trans (cong (renameEntry (ρL e) (ρR e)) (leafA h))
    (cong (λ Y → seals (toRenameᵗ (ρL e) α) [] (rseal Y ∷ [])
        (atom T T′ (atomOf R) (ρL e ∘↪ ρl h) (ρR e ∘↪ ρr h)))
      (coh e α′))
rightA (At-↑ e {α′ = α′} h) =
  trans (cong (renameᵗ (toRenameᵗ (ρR e))) (rightA h)) (cong ＇_ (coh e α′))
bound (At-↑ e h) = renameᵗ (toRenameᵗ (ρS e)) (bound h)
storeA (At-↑ e h) = ΣR⊒ e (storeA h)
boundA (At-↑ e h) = isTy-ren _ (boundA h)

-- a sealed payload pair is related at the variable
sealed-in : ∀ d k {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X Y α α′} {Φ : Corr Δ Δ′} (x : Φ ∋ X ↔ Y) {V V′ S S′}
    {μ : Env∼ (ΔL w)} {ν : Env∼ (storeR w)}
    ⦃ a : μ ‼ α ≡ X♯ ⦄ ⦃ b : ν ‼ α′ ≡ X♯ ⦄
  → At T T′ R w δ X Y α α′ → IsTy T S → IsTy T′ S′
  → rel R k V V′
  → 𝒱 d k (X⊑Y x) w δ (V ⟨ _♯_ {μ = μ} α S ⟩) (V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩)
sealed-in d k {T} {T′} {R} {w} {δ} {X} {α = α} {α′} x {V} {V′} {S} {S′}
    {μ} {ν} h tS tS′ r = go d
  where
  E = seals α [] (rseal (toRenameᵗ (ιʷ w) α′) ∷ [])
        (atom T T′ (atomOf R) (ρl h) (ρr h))

  eL : S ≡ renameᵗ (toRenameᵗ (ρl h)) T
  eL = isTy-≡ tS (isTy-ren _ isTy₀)

  eR : renameᵗ (toRenameᵗ (ιʷ w)) S′ ≡ renameᵗ (toRenameᵗ (ρr h)) T′
  eR = isTy-≡ (isTy-ren _ tS′) (isTy-ren _ isTy₀)

  body : ∀ d k → rel R k V V′ → contents d k w later
    (atom T T′ (atomOf R) (ρl h) (ρr h)) V V′
  body d zero r = tt
  body d (suc k) r = lift (relDown R r)

  en : ∀ d → entry d k w E (V ⟨ _♯_ {μ = μ} α S ⟩) (V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩)
  en ≺ = (refl , eL) , (refl , eR) , body ≺ k r
  en ≻ = (refl , eL) , (refl , eR) , body ≻ k r

  go : ∀ d → 𝒱 d k (X⊑Y x) w δ
    (V ⟨ _♯_ {μ = μ} α S ⟩) (V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩)
  go ≺ rewrite leafA h = en ≺
  go ≻ rewrite leafA h = en ≻

-- values related at the variable are sealed payloads
sealed-out : ∀ d k {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X Y α α′} {Φ : Corr Δ Δ′} (x : Φ ∋ X ↔ Y) {V V′}
  → At T T′ R w δ X Y α α′ → 𝒱 d (suc k) (X⊑Y x) w δ V V′
  → Σ[ S ∈ Ty (ΔL w) ] Σ[ S′ ∈ Ty (storeR w) ]
    (IsTy T S × IsTy T′ S′
      × sealedL α S (sealedR α′ S′ (λ W W′ → Lift _ (rel R k W W′)))
          V V′)
sealed-out d k {T} {T′} {R} {w} {δ} {X} {α = α} {α′} x h r =
  _ , _ , isTy-ren _ isTy₀ , boundA h , go d r
  where
  c = atom T T′ (atomOf R) (ρl h) (ρr h)
  E = seals α [] (rseal (toRenameᵗ (ιʷ w) α′) ∷ []) c

  eR : renameᵗ (toRenameᵗ (ιʷ w)) (bound h) ≡ rightTy c
  eR = isTy-≡ (isTy-ren _ (boundA h)) (isTy-ren _ isTy₀)

  out : ∀ d {V V′} → entry d (suc k) w E V V′
    → sealedL α (leftTy c)
        (sealedR α′ (bound h) (λ W W′ → Lift _ (rel R k W W′))) V V′
  out ≺ e = entrySealL {d = ≺} {suc k} {w} (λ y → proj₁ y ,
    peelSealR {ι = ιʷ w} refl eR (λ z → z) (proj₂ y)) e
  out ≻ e = entrySealL {d = ≻} {suc k} {w} (λ y → proj₁ y ,
    peelSealR {ι = ιʷ w} refl eR (λ z → z) (proj₂ y)) e

  go : ∀ d {V V′} → 𝒱 d (suc k) (X⊑Y x) w δ V V′
    → sealedL α (leftTy c)
        (sealedR α′ (bound h) (λ W W′ → Lift _ (rel R k W W′))) V V′
  go ≺ {V} {V′} v =
    out ≺ (subst (λ E′ → entry ≺ (suc k) w E′ V V′) (leafA h) v)
  go ≻ {V} {V′} v =
    out ≻ (subst (λ E′ → entry ≻ (suc k) w E′ V V′) (leafA h) v)

under : ∀ {V : Term m} {μ : Env∼ m} {A B} {c : μ ⊢ A ⇝ B}
  → Value (V ⟨ c ⟩) → Value V
under (v 《 i 》) = v

-- revealing the variable gives the payloads
unseal : ∀ d k {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X Y α α′} {Φ : Corr Δ Δ′} (x : Φ ∋ X ↔ Y) {V V′ S S′}
    {μ : Env∼ (ΔL w)} {ν : Env∼ (storeR w)}
    ⦃ a : μ ‼ α ≡ X♯ ⦄ ⦃ b : ν ‼ α′ ≡ X♯ ⦄
  → At T T′ R w δ X Y α α′ → IsTy T S → IsTy T′ S′
  → Value V → Value V′ → 𝒱 d k (X⊑Y x) w δ V V′
  → 𝒪 d k w R (V ⟨ _♭_ {μ = μ} α S ⟩) (V′ ⟨ _♭_ {μ = ν} α′ S′ ⟩)
unseal d zero {R = R} {w} x h tS tS′ v v′ r = 𝒪-zero d w R
unseal d (suc k) x h tS tS′ v v′ r with sealed-out d k x h r
unseal d (suc k) x h tS tS′ v v′ r | S₁ , S₁′ , t₁ , t₁′ , s
    with sealedL-inv s
unseal d (suc k) x h tS tS′ v v′ r | S₁ , S₁′ , t₁ , t₁′ , s
    | W , (_ , m₁ , refl) , s′ with sealedR-inv s′
unseal d (suc k) {R = R} {w} x h tS tS′ v v′ r | S₁ , S₁′ , t₁ , t₁′ , s
    | W , (_ , m₁ , refl) , s′ | W′ , (_ , n₁ , refl) , lift q
    with isTy-≡ tS t₁ | isTy-≡ tS′ t₁′
unseal d (suc k) {R = R} {w} x h tS tS′ v v′ r | S₁ , S₁′ , t₁ , t₁′ , s
    | W , (_ , m₁ , refl) , s′ | W′ , (_ , n₁ , refl) , lift q
    | refl | refl =
  𝒪-pure d k w R (seal-unseal ⦃ m₁ ⦄ (under v))
    (seal-unseal ⦃ n₁ ⦄ (under v′))
    (𝒪-value d k w R (under v) (under v′) q)

-- a sealed value is typed at the variable
seal-typed : ∀ {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X Y α α′} {V′ S′} {ν : Env∼ (storeR w)} ⦃ b : ν ‼ α′ ≡ X♯ ⦄
  → At T T′ R w δ X Y α α′ → IsTy T′ S′
  → ⟨ storeR w , ΣR w , [] ⟩ ⊢ V′ ⦂ S′
  → Typedᴿ w (δr δ Y) (V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩)
seal-typed {α′ = α′} h tS′ t with isTy-≡ tS′ (boundA h)
seal-typed {α′ = α′} h tS′ t | refl =
  typedᴿ (＇ α′) (rightA h) (⊢⟨⟩ t (_♯_ α′ _) (♯-seal (storeA h)))

sealed-typed : ∀ {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X Y α α′} {a′ V′ S′} {ν : Env∼ (storeR w)} ⦃ b : ν ‼ α′ ≡ X♯ ⦄
  → At T T′ R w δ X Y α α′ → IsTm a′ V′ → IsTy T′ S′ → ∅⊢ a′ ⦂ T′
  → Typedᴿ w (δr δ Y) (V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩)
sealed-typed h i tS′ t = seal-typed h tS′ (isTm-typed i tS′ t)

------------------------------------------------------------------------
-- Applying a related function in the same world
------------------------------------------------------------------------

apply : ∀ d k {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′)
    (q : Φ ⊢ B ⊑ B′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {U U′ V V′}
  → 𝒱 d (suc k) (⇒⊑⇒ p q) w δ U U′ → Value V → Value V′
  → 𝒱 d k p w δ V V′ → Typedᴿ w (substᵗ (δr δ) A′) V′
  → ℰᵍ d k w (λ {n′} le w′ e → 𝒱≤ d (≤′-trans le (≤′-step ≤′-refl)) q w′
       ((δ ↑ᴵ ⊒-refl w) ↑ᴵ e)) (U · V) (U′ · V′)
apply d k {A′ = A′} p q w {δ} {U} {U′} r v v′ a t =
  ℰᵍ-≡ (cong (_· _) (renameᵗᵐ-id U)) (cong (_· _) (renameᵗᵐ-id U′))
    (𝒱⇒ d (suc k) p q w r (⊒-refl w) (≤′-step ≤′-refl) _ _ v v′
      (𝒱≤-cast d ≤′-refl (≤′-step ≤′-refl) p w
        (𝒱-resp d k p w (≈ᴵ-sym (↑ᴵ-refl {w = w} δ)) a))
      (Typedᴿ-resp A′ (≈ᴵ-sym (↑ᴵ-refl {w = w} δ)) t))

-- the result, read at the interpretation extended once
result : ∀ d {k n′} (le : n′ ≤′ k) {Φ : Corr Δ Δ′} {B B′} (q : Φ ⊢ B ⊑ B′)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱≤ d (≤′-trans le (≤′-step ≤′-refl)) q w′ ((δ ↑ᴵ ⊒-refl w) ↑ᴵ e) V V′
  → 𝒱 d n′ q w′ (δ ↑ᴵ e) V V′
result d le q {w} {w′} e {δ} r =
  𝒱-resp d _ q w′ (↑ᴵ-resp (↑ᴵ-refl {w = w} δ) e)
    (𝒱≤-cast d (≤′-trans le (≤′-step ≤′-refl)) ≤′-refl q w′ r)

------------------------------------------------------------------------
-- A new pair of names whose entry holds a chosen relation
------------------------------------------------------------------------

At-resp : ∀ {T T′ R} {w : World} {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X Y α α′} → δ ≈ᴵ δ′ → At T T′ R w δ X Y α α′ → At T T′ R w δ′ X Y α α′
ρl (At-resp e h) = ρl h
ρr (At-resp e h) = ρr h
leafA (At-resp {X = X} e h) = trans (sym (leaf≡ e X)) (leafA h)
rightA (At-resp {Y = Y} e h) = trans (sym (δr≡ e Y)) (rightA h)
bound (At-resp e h) = bound h
storeA (At-resp e h) = storeA h
boundA (At-resp e h) = boundA h

module Fresh (T T′ : Ty 0) (R : PRel) (w : World) {Tr : Ty (storeR w)}
    (tr : IsTy T′ Tr) where

  private
    s1 = step1 (pre w) (bind Tr)
    preN = proj₁ (proj₂ s1)

    cN : Desc (suc (ΔL w)) (proj₁ s1)
    cN = atom T T′ (atomOf R) ε↪ᵗ ε↪ᵗ

  np : NewPair w
  np = newPair Tr preN (proj₁ (proj₂ (proj₂ s1)))
    (proj₂ (proj₂ (proj₂ s1)))
    (seals zero [] (rseal (toRenameᵗ (ιᴾ preN) zero) ∷ []) cN)
    (pair-entry tt (isTy-≡ (isTy-ren _ isTy₀) (isTy-ren _ (isTy-ren suc tr))))

  -- the bound variable is read at the new pair
  at-new : ∀ t (δ : Interp Δ Δ′ (suc (ΔL w)) (ΔRᴺ np))
    → At T T′ R (pairW w np t)
        (extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) δ) zero zero zero zero
  ρl (at-new t δ) = ε↪ᵗ
  ρr (at-new t δ) = ε↪ᵗ
  leafA (at-new t δ) = refl
  rightA (at-new t δ) = refl
  bound (at-new t δ) = ⇑ᵗ Tr
  storeA (at-new t δ) = Z∋ refl
  boundA (at-new t δ) = isTy-ren suc tr

-- the older variables, in the world with the new pair and under its binder
At-old : ∀ {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {X Y α α′}
    (np : NewPair w) t
  → At T T′ R w δ X Y α α′
  → At T T′ R (pairW w np t)
      (extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np)
        ((δ ↑ᴵ ⊒-refl w) ↑ᴾ np)) (suc X) (suc Y) (suc α) (suc α′)
At-old {T = T} {T′} {R} {w} {δ} {X} {Y} {α} {α′} np t h =
  subst (λ β → At T T′ R (pairW w np t) δ₁ (suc X) (suc Y) β (suc α′))
    (toRename-wk-eq α)
    (subst (λ β → At T T′ R (pairW w np t) δ₁ (suc X) (suc Y)
        (toRenameᵗ wk↪ᵗ α) β) (toRename-wk-eq α′) h₁)
  where
  δ₀ = (δ ↑ᴵ ⊒-refl w) ↑ᴾ np
  δ₁ = extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) δ₀

  h₀ : At T T′ R (pairW w np t) δ₀ X Y (toRenameᵗ wk↪ᵗ α) (toRenameᵗ wk↪ᵗ α′)
  h₀ = At-resp (↑ᴾ-resp (≈ᴵ-sym (↑ᴵ-refl {w = w} δ)) np)
    (At-↑ (pairW⊒ w np t) h)

  h₁ : At T T′ R (pairW w np t) δ₁ (suc X) (suc Y)
    (toRenameᵗ wk↪ᵗ α) (toRenameᵗ wk↪ᵗ α′)
  ρl h₁ = ρl h₀
  ρr h₁ = ρr h₀
  leafA h₁ = leafA h₀
  rightA h₁ = rightA h₀
  bound h₁ = bound h₀
  storeA h₁ = storeA h₀
  boundA h₁ = boundA h₀

------------------------------------------------------------------------
-- A type application at a chosen relation, on both sides
------------------------------------------------------------------------

-- the frames of a type application in a store, after its allocation
νFs : 0 ↪ᵗ m → Frames 0 → Frames (suc m)
νFs ρ Fs = renFs (id↪ᵗ ∘↪ wk↪ᵗ) (renFs ρ Fs)

module _ (T T′ : Ty 0) (R Q : PRel) {A A′ : Ty 1}
    (p : pair [] ⊢ A ⊑ A′) (Fl Fr : Frames 0)
    {B B′ : Ty 1} {μ : Env∼ 1} {ν : Env∼ 1}
    (c : μ ⊢ A ⇝ B) (c′ : ν ⊢ A′ ⇝ B′) where

  -- the reveal of the instantiated bodies, in any world after the
  -- allocation
  Reveals : Dir → Set₁
  Reveals d = ∀ {mL mR w k} (ρ : 0 ↪ᵗ mL) (ρ′ : 0 ↪ᵗ mR)
      (π : suc mL ↪ᵗ ΔL w) (π′ : suc mR ↪ᵗ storeR w)
      {δ : Interp 1 1 (ΔL w) (ΔR w)}
    → At T T′ R w δ zero zero (toRenameᵗ π zero) (toRenameᵗ π′ zero)
    → ∀ {U U′} → Value U → Value U′ → 𝒱 d k p w δ U U′
    → 𝒪 d k w Q
        (plugs (renFs π (νFs ρ Fl)) (U ⟨ renameᵐ⇝ π (renameᵐ⇝ (keepᵗ ρ) c) ⟩))
        (plugs (renFs π′ (νFs ρ′ Fr))
          (U′ ⟨ renameᵐ⇝ π′ (renameᵐ⇝ (keepᵗ ρ′) c′) ⟩))

  atPair : ∀ {F F′ : Term 0} d → Reveals d
    → (∀ n → ℰ d n (∀⊑∀ p) w₀ closedI F F′)
    → ∀ n → 𝒪 d n w₀ Q (plugs Fl (ν:= T ∙ F ⟨ c ⟩))
                       (plugs Fr (ν:= T′ ∙ F′ ⟨ c′ ⟩))
  atPair {F} {F′} d K hF n =
    𝒪-bind d n w₀ Q (bodyν T c ∷ Fl) (bodyν T′ c′ ∷ Fr) (hF n) atF
    where
    atF : ∀ {w} (e : w ⊒ w₀) {k} (le : k ≤′ n) → ∀ {V V′}
      → Value V → Value V′ → 𝒱≤ d le (∀⊑∀ p) w (closedI ↑ᴵ e) V V′
      → 𝒪 d k w Q (plugs (renFs (ρL e) (bodyν T c ∷ Fl)) V)
          (plugs (renFs (ρS e) (bodyν T′ c′ ∷ Fr)) V′)
    atF {w} e {zero} le v v′ r = 𝒪-zero d w Q
    atF {w} e {suc k} le {V} {V′} v v′ r =
      𝒪-pair d k w Q np t
        (plugs-steps (renFs (ρL e) Fl) (more (ν-step v) none))
        (plugs-steps (renFs (ρS e) Fr) (more (ν-step v′) none))
        (𝒪-bind d k (pairW w np t) Q (cast _ ∷ νFs (ρL e) Fl)
          (cast _ ∷ νFs (ρS e) Fr)
          (ℰᵍ-≡ (cong _• (renameᵗᵐ-id V)) (cong _• (renameᵗᵐ-id V′))
            (proj₂ body))
          (λ e′ le′ u u′ s →
            K (ρL e) (ρS e) (ρL e′) (ρS e′) (At-↑ e′ (at-new t _)) u u′
              (𝒱≤-cast d (≤′-trans le′ (≤′-step ≤′-refl)) ≤′-refl p _ s)))
      where
      open Fresh T T′ R w {renameᵗ (toRenameᵗ (ρS e)) T′} (isTy-ren _ isTy₀)

      clause : ∀ d → 𝒱≤ d le (∀⊑∀ p) w (closedI ↑ᴵ e) V V′
        → allPair d (suc k) p w (closedI ↑ᴵ e) V V′
      clause ≺ r₁ = 𝒱≤-cast ≺ le ≤′-refl (∀⊑∀ p) w r₁
      clause ≻ r₁ = 𝒱≤-cast ≻ le ≤′-refl (∀⊑∀ p) w r₁

      body = clause d r (⊒-refl w) (≤′-step ≤′-refl) np
      t = proj₁ body

------------------------------------------------------------------------
-- The identity: ∀X. X ⇒ X
------------------------------------------------------------------------

X : Ty 1
X = ＇ zero

-- a revealed `X ⇒ X` function applied to related arguments
revealId : ∀ d k {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X₀ Y₀ α α′} {Φ : Corr Δ Δ′} (x : Φ ∋ X₀ ↔ Y₀) {U U′ V V′ S S′ S₂ S₂′}
    {a a′}
    {μ₁ μ₂ : Env∼ (ΔL w)} {ν₁ ν₂ : Env∼ (storeR w)}
    ⦃ m₁ : μ₁ ‼ α ≡ X♯ ⦄ ⦃ n₁ : ν₁ ‼ α′ ≡ X♯ ⦄
    ⦃ m₂ : μ₂ ‼ α ≡ X♯ ⦄ ⦃ n₂ : ν₂ ‼ α′ ≡ X♯ ⦄
  → At T T′ R w δ X₀ Y₀ α α′
  → IsTy T S → IsTy T′ S′ → IsTy T S₂ → IsTy T′ S₂′
  → Value U → Value U′ → 𝒱 d (suc k) (⇒⊑⇒ (X⊑Y x) (X⊑Y x)) w δ U U′
  → IsTm a V → IsTm a′ V′ → Value a → Value a′ → ∅⊢ a′ ⦂ T′ → Rel∞ R a a′
  → 𝒪 d k w R ((U · (V ⟨ _♯_ {μ = μ₁} α S ⟩)) ⟨ _♭_ {μ = μ₂} α S₂ ⟩)
              ((U′ · (V′ ⟨ _♯_ {μ = ν₁} α′ S′ ⟩)) ⟨ _♭_ {μ = ν₂} α′ S₂′ ⟩)
revealId d k {R = R} {w} {δ} x h tS tS′ t₂ t₂′ u u′ r i i′ va va′ ta′ ra =
  𝒪-bind d k w R (cast _ ∷ []) (cast _ ∷ [])
    (apply d k (X⊑Y x) (X⊑Y x) w r (isTm-value i va 《 seal ⦃ _ ⦄ 》)
      (isTm-value i′ va′ 《 seal ⦃ _ ⦄ 》)
      (sealed-in d k x h tS tS′ (rel-ren R ra i i′ k))
      (sealed-typed h i′ tS′ ta′))
    (λ e {n′} le v v′ s →
      unseal d n′ x ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e h) (isTy-ren _ t₂) (isTy-ren _ t₂′)
        v v′ (result d le (X⊑Y x) e s))

-- a type application's type argument and term argument, in the world its
-- body is revealed in
tyArg : ∀ {T} (ρ : 0 ↪ᵗ m) (π : suc m ↪ᵗ n)
  → IsTy T (renameᵗ (toRenameᵗ π) (renameᵗ (toRenameᵗ (keepᵗ ρ)) (⇑ᵗ T)))
tyArg ρ π = isTy-ren (toRenameᵗ π)
  (isTy-ren (toRenameᵗ (keepᵗ ρ)) (isTy-ren suc isTy₀))

tmArg : ∀ {a} (ρ : 0 ↪ᵗ m) (π : suc m ↪ᵗ n)
  → IsTm a (renameᵗᵐ π (renameᵗᵐ (id↪ᵗ ∘↪ wk↪ᵗ) (renameᵗᵐ ρ a)))
tmArg ρ π = isTm-ren π (isTm-ren (id↪ᵗ ∘↪ wk↪ᵗ) (isTm-ren ρ isTm₀))

-- the reflexive derivation at X, under one binder
Xᵖ : pair [] ⊢ X ⊑ X
Xᵖ = X⊑Y ↔-here

-- F at T against F at T′, applied to arguments that R relates
module Params (R : PRel) {F : Term 0} {T T′ : Ty 0} {a a′ : Term 0}
    (va : Value a) (va′ : Value a′) (ta′ : ∅⊢ a′ ⦂ T′)
    (ra : Rel∞ R a a′) where

  ident𝒪 : (∀ d n → ℰ d n (∀⊑∀ (⇒⊑⇒ Xᵖ Xᵖ)) w₀ closedI F F)
    → ∀ d n
    → 𝒪 d n w₀ R (tyApp F (X ⇒ X) T · a) (tyApp F (X ⇒ X) T′ · a′)
  ident𝒪 hF d = atPair T T′ R R (⇒⊑⇒ Xᵖ Xᵖ) (app₁ a ∷ []) (app₁ a′ ∷ [])
    _ _ d K (hF d)
    where
    K : Reveals T T′ R R (⇒⊑⇒ Xᵖ Xᵖ) (app₁ a ∷ []) (app₁ a′ ∷ [])
      〖 zero , ⇑ᵗ T ↑ X ⇒ X 〗♯ 〖 zero , ⇑ᵗ T′ ↑ X ⇒ X 〗♯ d
    K {w = w} {zero} ρ ρ′ π π′ h u u′ r = 𝒪-zero d w R
    K {w = w} {suc k} ρ ρ′ π π′ h u u′ r =
      𝒪-pure d k w R (β-⇒ u (isTm-value (tmArg ρ π) va))
        (β-⇒ u′ (isTm-value (tmArg ρ′ π′) va′))
        (revealId d k ↔-here ⦃ _ ⦄ ⦃ _ ⦄ ⦃ _ ⦄ ⦃ _ ⦄ h (tyArg ρ π)
          (tyArg ρ′ π′) (tyArg ρ π) (tyArg ρ′ π′) u u′ r
          (tmArg ρ π) (tmArg ρ′ π′) va va′ ta′ ra)

  const𝒪 : ∀ {ι} → (∀ d n → ℰ d n (∀⊑∀ (⇒⊑⇒ Xᵖ (ι⊑ι {ι = ι}))) w₀ closedI
      F F)
    → ∀ d n
    → 𝒪 d n w₀ SameConst (tyApp F (X ⇒ ‵ ι) T · a)
        (tyApp F (X ⇒ ‵ ι) T′ · a′)
  const𝒪 {ι} hF d = atPair T T′ R SameConst p (app₁ a ∷ []) (app₁ a′ ∷ [])
    _ _ d K (hF d)
    where
    p : pair [] ⊢ X ⇒ ‵ ι ⊑ X ⇒ ‵ ι
    p = ⇒⊑⇒ Xᵖ ι⊑ι

    last : ∀ n w {δ : Interp 1 1 (ΔL w) (ΔR w)} {V V′}
        {μ : Env∼ (ΔL w)} {ν : Env∼ (storeR w)}
      → 𝒱 d n (ι⊑ι {Φ = pair []} {ι = ι}) w δ V V′
      → 𝒪 d n w SameConst (V ⟨ id {μ = μ} (‵ ι) ⟩) (V′ ⟨ id {μ = ν} (‵ ι) ⟩)
    last zero w r = 𝒪-zero d w SameConst
    last (suc n) w r with 𝒱ι d (suc n) w r
    last (suc n) w r | κ , refl , refl =
      𝒪-pure d n w SameConst (β-id ($ κ)) (β-id ($ κ))
        (𝒪-value d n w SameConst ($ κ) ($ κ) (κ , refl , refl))

    K : Reveals T T′ R SameConst p (app₁ a ∷ []) (app₁ a′ ∷ [])
      〖 zero , ⇑ᵗ T ↑ X ⇒ ‵ ι 〗♯ 〖 zero , ⇑ᵗ T′ ↑ X ⇒ ‵ ι 〗♯ d
    K {w = w} {zero} ρ ρ′ π π′ h u u′ r = 𝒪-zero d w SameConst
    K {w = w} {suc k} ρ ρ′ π π′ h u u′ r =
      𝒪-pure d k w SameConst (β-⇒ u v) (β-⇒ u′ v′)
        (𝒪-bind d k w SameConst (cast _ ∷ []) (cast _ ∷ [])
          (apply d k Xᵖ ι⊑ι w r (v 《 seal ⦃ _ ⦄ 》) (v′ 《 seal ⦃ _ ⦄ 》)
            (sealed-in d k ↔-here ⦃ _ ⦄ ⦃ _ ⦄ h (tyArg ρ π) (tyArg ρ′ π′)
              (rel-ren R ra (tmArg ρ π) (tmArg ρ′ π′) k))
            (sealed-typed ⦃ _ ⦄ h (tmArg ρ′ π′) (tyArg ρ′ π′) ta′))
          (λ {w′} e {n′} le _ _ s → last n′ w′ (result d le ι⊑ι e s)))
      where
      v = isTm-value (tmArg ρ π) va
      v′ = isTm-value (tmArg ρ′ π′) va′

  choice𝒪 : ∀ {b b′} → Value b → Value b′ → ∅⊢ b′ ⦂ T′ → Rel∞ R b b′
    → (∀ d n → ℰ d n (∀⊑∀ (⇒⊑⇒ Xᵖ (⇒⊑⇒ Xᵖ Xᵖ))) w₀ closedI F F)
    → ∀ d n
    → 𝒪 d n w₀ R (tyApp F (X ⇒ X ⇒ X) T · a · b)
        (tyApp F (X ⇒ X ⇒ X) T′ · a′ · b′)
  choice𝒪 {b} {b′} vb vb′ tb′ rb hF d =
    atPair T T′ R R p (app₁ a ∷ app₁ b ∷ []) (app₁ a′ ∷ app₁ b′ ∷ [])
      _ _ d K (hF d)
    where
    p = ⇒⊑⇒ Xᵖ (⇒⊑⇒ Xᵖ Xᵖ)

    K : Reveals T T′ R R p (app₁ a ∷ app₁ b ∷ []) (app₁ a′ ∷ app₁ b′ ∷ [])
      〖 zero , ⇑ᵗ T ↑ X ⇒ X ⇒ X 〗♯ 〖 zero , ⇑ᵗ T′ ↑ X ⇒ X ⇒ X 〗♯ d
    K {w = w} {zero} ρ ρ′ π π′ h u u′ r = 𝒪-zero d w R
    K {w = w} {suc k} ρ ρ′ π π′ h u u′ r =
      𝒪-keep d k w R (ξ-·₁ (pure-step (β-⇒ u v)) refl)
        (ξ-·₁ (pure-step (β-⇒ u′ v′)) refl)
        (𝒪-bind d k w R (cast _ ∷ app₁ _ ∷ []) (cast _ ∷ app₁ _ ∷ [])
          (apply d k Xᵖ (⇒⊑⇒ Xᵖ Xᵖ) w r (v 《 seal ⦃ _ ⦄ 》) (v′ 《 seal ⦃ _ ⦄ 》)
            (sealed-in d k ↔-here ⦃ _ ⦄ ⦃ _ ⦄ h (tyArg ρ π) (tyArg ρ′ π′)
              (rel-ren R ra (tmArg ρ π) (tmArg ρ′ π′) k))
            (sealed-typed ⦃ _ ⦄ h (tmArg ρ′ π′) (tyArg ρ′ π′) ta′))
          second)
      where
      v = isTm-value (tmArg ρ π) va
      v′ = isTm-value (tmArg ρ′ π′) va′

      second : ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ k) → ∀ {V V′}
        → Value V → Value V′ → _ → _
      second {w′} e {zero} le g g′ s = 𝒪-zero d w′ R
      second {w′} e {suc n′} le g g′ s =
        𝒪-pure d n′ w′ R (β-⇒ g (isTm-value ib vb))
          (β-⇒ g′ (isTm-value ib′ vb′))
          (revealId d n′ ↔-here ⦃ _ ⦄ ⦃ _ ⦄ ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e h)
            (isTy-ren _ (tyArg ρ π)) (isTy-ren _ (tyArg ρ′ π′))
            (isTy-ren _ (tyArg ρ π)) (isTy-ren _ (tyArg ρ′ π′))
            g g′ (result d le (⇒⊑⇒ Xᵖ Xᵖ) e s) ib ib′ vb vb′ tb′ rb)
        where
        ib = isTm-ren (ρL e) (tmArg ρ π)
        ib′ = isTm-ren (ρS e) (tmArg ρ′ π′)

empty𝒪 : (R : PRel) {F : Term 0} (T T′ : Ty 0)
  → (∀ d n → ℰ d n (∀⊑∀ Xᵖ) w₀ closedI F F)
  → ∀ d n → 𝒪 d n w₀ R (tyApp F X T) (tyApp F X T′)
empty𝒪 R T T′ hF d = atPair T T′ R R Xᵖ [] [] _ _ d K (hF d)
  where
  K : Reveals T T′ R R Xᵖ [] []
    〖 zero , ⇑ᵗ T ↑ X 〗♯ 〖 zero , ⇑ᵗ T′ ↑ X 〗♯ d
  K {k = k} ρ ρ′ π π′ h u u′ r =
    unseal d k ↔-here ⦃ _ ⦄ ⦃ _ ⦄ h (tyArg ρ π) (tyArg ρ′ π′) u u′ r

------------------------------------------------------------------------
-- A type application on the left alone, in `≺`
------------------------------------------------------------------------

-- X is read at the new left name α, whose payloads R relates to right
-- values of type `★`
AtO : Ty 0 → PRel → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
  → TyVar Δ → TyVar (ΔL w) → Set₁
AtO T R w δ X α =
  Σ[ ρl ∈ 0 ↪ᵗ ΔL w ] Σ[ ρr ∈ 0 ↪ᵗ ΔR w ]
    leaf δ X ≡ seals α [] [] (atom T ★ (atomOf R) ρl ρr)

AtO-↑ : ∀ {T R} {w w′ : World} (e : w′ ⊒ w)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {X α}
  → AtO T R w δ X α → AtO T R w′ (δ ↑ᴵ e) X (toRenameᵗ (ρL e) α)
AtO-↑ e (ρl , ρr , eq) =
  ρL e ∘↪ ρl , ρR e ∘↪ ρr , cong (renameEntry (ρL e) (ρR e)) eq

module IdentOnly (R : PRel) {F G : Term 0} {T : Ty 0} {a v : Term 0}
    (va : Value a) (vv : Value v) (tv : ∅⊢ v ⦂ ★) (ra : Rel∞ R a v) where

  Xᴼ : only [] ⊢ X ⊑ ★
  Xᴼ = X⊑★ only-here

  revealO : ∀ k {w} {δ : Interp 1 0 (ΔL w) (ΔR w)} {α V V′ S}
      {μ : Env∼ (ΔL w)} ⦃ m : μ ‼ α ≡ X♯ ⦄
    → AtO T R w δ zero α → IsTy T S → Value V → Value V′
    → 𝒱 ≺ k Xᴼ w δ V V′ → 𝒪 ≺ k w R (V ⟨ _♭_ {μ = μ} α S ⟩) V′
  revealO zero {w} h t g g′ r = 𝒪-zero ≺ w R
  revealO (suc k) {w} {δ} {α} {V} {V′} (ρl , ρr , eq) t g g′ r
      with sealedL-inv (entrySealL {d = ≺} {suc k} {w}
             {P = λ W W′ → Lift _ (rel R k W W′)} (λ y → y)
             (subst (λ E → entry ≺ (suc k) w E V V′) eq r))
  revealO (suc k) {w} {δ} {α} {V} {V′} (ρl , ρr , eq) t g g′ r
      | W , (_ , m₁ , refl) , lift q
      with isTy-≡ t (isTy-ren (toRenameᵗ ρl) isTy₀)
  revealO (suc k) {w} {δ} {α} {V} {V′} (ρl , ρr , eq) t g g′ r
      | W , (_ , m₁ , refl) , lift q | refl =
    𝒪-pureL k w R (seal-unseal ⦃ m₁ ⦄ (under g))
      (𝒪-value ≺ k w R (under g) g′ q)

  payload : ∀ k {w} {ρl : 0 ↪ᵗ ΔL w} {ρr : 0 ↪ᵗ ΔR w}
      {V : Term (ΔL w)} {V′ : Term (storeR w)}
    → (∀ j → rel R j V V′)
    → contents ≺ k w later (atom {Θ′ = 0} T ★ (atomOf R) ρl ρr) V V′
  payload zero r = tt
  payload (suc k) r = lift (r k)

  identOnly𝒪 : ∀ {Anv z}
    → (∀ n → ℰ ≺ n (∀⊑ Anv z (⇒⊑⇒ Xᴼ Xᴼ)) w₀ closedI F G)
    → ∀ n → 𝒪 ≺ n w₀ R (tyApp F (X ⇒ X) T · a) (G · v)
  identOnly𝒪 {Anv} {z} hF n =
    𝒪-bind ≺ n w₀ R (bodyν T c ∷ app₁ a ∷ []) (app₁ v ∷ []) (hF n) atF
    where
    p = ⇒⊑⇒ Xᴼ Xᴼ
    c = 〖 zero , ⇑ᵗ T ↑ X ⇒ X 〗♯

    atF : ∀ {w} (e : w ⊒ w₀) {k} (le : k ≤′ n) → ∀ {V V′}
      → Value V → Value V′ → 𝒱≤ ≺ le (∀⊑ Anv z p) w (closedI ↑ᴵ e) V V′
      → 𝒪 ≺ k w R (plugs (renFs (ρL e) (bodyν T c ∷ app₁ a ∷ [])) V)
          (V′ · renameᵗᵐ (ρS e) v)
    atF {w} e {zero} le g g′ r = 𝒪-zero ≺ w R
    atF {w} e {suc k} le {V} {V′} g g′ r =
      𝒪-only k w R no t
        (plugs-steps (app₁ (renameᵗᵐ (ρL e) a) ∷ []) (more (ν-step g) none))
        (𝒪-bind ≺ k (onlyW w no t) R {VR = VR₁}
          (cast _ ∷ νFs (ρL e) (app₁ a ∷ [])) (app₁ _ ∷ [])
          (ℰᵍ-≡ {≺} {k} {onlyW w no t} {VR₁}
            (cong _• (renameᵗᵐ-id V)) (renameᵗᵐ-id V′) (proj₂ body))
          inner)
      where
      no : NewOnly w
      no = newOnly (seals zero [] [] (atom T ★ (atomOf R) ε↪ᵗ ε↪ᵗ))
        (only-entry tt refl)

      body = 𝒱≤-cast ≺ le ≤′-refl (∀⊑ Anv z p) w r (⊒-refl w)
        (≤′-step ≤′-refl) no
      t = proj₁ body

      δ₁ : Interp 1 0 (suc (ΔL w)) (ΔR w)
      δ₁ = extOnlyI (＇ zero) (entryᴼ no)
        (((closedI ↑ᴵ e) ↑ᴵ ⊒-refl w) ↑ᴼ no)

      VR₁ : VRel k (onlyW w no t)
      VR₁ le₁ w₁ e₁ = 𝒱≤ ≺ (≤′-trans le₁ (≤′-step ≤′-refl)) p w₁ (δ₁ ↑ᴵ e₁)

      inner : ∀ {w′} (e′ : w′ ⊒ onlyW w no t) {n′} (le′ : n′ ≤′ k)
        → ∀ {U U′} → Value U → Value U′ → VR₁ le′ w′ e′ U U′
        → 𝒪 ≺ n′ w′ R
            (plugs (renFs (ρL e′) (cast (renameᵐ⇝ (keepᵗ (ρL e)) c)
              ∷ νFs (ρL e) (app₁ a ∷ []))) U)
            (U′ · renameᵗᵐ (ρS e′) (renameᵗᵐ (ρS e) v))
      inner {w′} e′ {zero} le′ u u′ s = 𝒪-zero ≺ w′ R
      inner {w′} e′ {suc j} le′ u u′ s =
        𝒪-pureL j w′ R (β-⇒ u (isTm-value i va))
          (𝒪-bind ≺ j w′ R {VR = VR₂} (cast _ ∷ []) []
            (apply ≺ j Xᴼ Xᴼ w′ {δ₂}
              (𝒱≤-cast ≺ (≤′-trans le′ (≤′-step ≤′-refl)) ≤′-refl p w′ s)
              (isTm-value i va 《 seal ⦃ _ ⦄ 》) (isTm-value i′ vv)
              ((refl , isTy-≡ (tyArg (ρL e) (ρL e′)) (isTy-ren _ isTy₀)) ,
                payload j {w′} {ρL e′ ∘↪ ε↪ᵗ} {ρR e′ ∘↪ ε↪ᵗ}
                  (rel-ren R ra i i′))
              (typedᴿ ★ refl (isTm-typed i′ refl tv)))
            (λ {w″} e″ {m} le″ x x′ q →
              revealO m {w″} {δ₂ ↑ᴵ e″} ⦃ _ ⦄ (AtO-↑ e″ {δ₂} {zero} at)
                (isTy-ren _ (tyArg (ρL e) (ρL e′))) x x′
                (result ≺ le″ Xᴼ e″ {δ₂} q)))
        where
        i = tmArg (ρL e) (ρL e′)
        i′ = isTm-ren (ρS e′) (isTm-ren (ρS e) isTm₀)
        δ₂ = δ₁ ↑ᴵ e′
        at = AtO-↑ e′
          {δ₁} {zero} {zero} (ε↪ᵗ , ε↪ᵗ , refl)

        VR₂ : VRel j w′
        VR₂ {m} le₂ w₂ e₂ = 𝒱≤ ≺ (≤′-trans le₂ (≤′-step ≤′-refl)) Xᴼ w₂
          ((δ₂ ↑ᴵ ⊒-refl w′) ↑ᴵ e₂)

------------------------------------------------------------------------
-- The exact theorems, for compiled programs
------------------------------------------------------------------------

-- exactly the pair a, a′
Exactly : Term 0 → Term 0 → PRel
rel (Exactly a a′) k V V′ = IsTm a V × IsTm a′ V′
relRen (Exactly a a′) πL πR (i , i′) = isTm-ren πL i , isTm-ren πR i′
relDown (Exactly a a′) r = r

exactly : ∀ {a a′} → Rel∞ (Exactly a a′) a a′
exactly k = isTm₀ , isTm₀

-- either of two pairs
Either : Term 0 → Term 0 → Term 0 → Term 0 → PRel
rel (Either a a′ b b′) k V V′ =
  (IsTm a V × IsTm a′ V′) ⊎ (IsTm b V × IsTm b′ V′)
relRen (Either a a′ b b′) πL πR (inj₁ (i , i′)) =
  inj₁ (isTm-ren πL i , isTm-ren πR i′)
relRen (Either a a′ b b′) πL πR (inj₂ (i , i′)) =
  inj₂ (isTm-ren πL i , isTm-ren πR i′)
relDown (Either a a′ b b′) r = r

Nothing : PRel
rel Nothing k V V′ = ⊥
relRen Nothing πL πR ()
relDown Nothing r = r

module _ {M : G.GTerm zero} where

  -- ∀X. X ⇒ X: the instance returns its argument, and the instance at
  -- any other type and argument returns that argument
  ident : ∀ {T T′ : Ty 0} {a a′ : Term 0} {m : ℕ}
      {χs : StoreChanges 0 m} {W : Term m}
    → (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (X ⇒ X))
    → Value a → Value a′ → ∅⊢ a′ ⦂ T′
    → tyApp (compileᴱ M⊢) (X ⇒ X) T · a —↠[ χs ] W → Value W
    → IsTm a W
      × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
          ((tyApp (compileᴱ M⊢) (X ⇒ X) T′ · a′ —↠[ χs′ ] W′)
            × Value W′ × IsTm a′ W′)
  ident {a = a} {a′} M⊢ va va′ ta′ r v
      with observe≺ (Exactly a a′)
             (Params.ident𝒪 (Exactly a a′) va va′ ta′ exactly (reflℰ M⊢) ≺)
             r v 0
  ident M⊢ va va′ ta′ r v | n , χs′ , W′ , r′ , v′ , i , i′ =
    i , n , χs′ , W′ , r′ , v′ , i′

  -- ∀X. X ⇒ X: if one instance blames, so does every other
  ident-blames : ∀ {T T′ : Ty 0} {a a′ : Term 0} {m : ℕ}
      {χs : StoreChanges 0 m}
    → (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (X ⇒ X))
    → Value a → Value a′ → ∅⊢ a′ ⦂ T′
    → tyApp (compileᴱ M⊢) (X ⇒ X) T′ · a′ —↠[ χs ] blame
    → Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ]
        (tyApp (compileᴱ M⊢) (X ⇒ X) T · a —↠[ χs′ ] blame)
  ident-blames {a = a} {a′} M⊢ va va′ ta′ =
    blames≻ (Exactly a a′)
      (Params.ident𝒪 (Exactly a a′) va va′ ta′ exactly (reflℰ M⊢) ≻)

  -- ∀X. X ⇒ ι: every two instances return the same constant
  const : ∀ {ι} {T T′ : Ty 0} {a a′ : Term 0} {m : ℕ}
      {χs : StoreChanges 0 m} {W : Term m}
    → (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (X ⇒ ‵ ι))
    → Value a → Value a′ → ∅⊢ a′ ⦂ T′
    → tyApp (compileᴱ M⊢) (X ⇒ ‵ ι) T · a —↠[ χs ] W → Value W
    → Σ[ κ ∈ Const ] (W ≡ $ κ)
      × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ]
          (tyApp (compileᴱ M⊢) (X ⇒ ‵ ι) T′ · a′ —↠[ χs′ ] $ κ)
  const {a = a} {a′} M⊢ va va′ ta′ r v
      with observe≺ SameConst
             (Params.const𝒪 (Exactly a a′) va va′ ta′ exactly (reflℰ M⊢) ≺)
             r v 0
  const M⊢ va va′ ta′ r v | n , χs′ , W′ , r′ , v′ , κ , refl , refl =
    κ , refl , n , χs′ , r′

  -- ∀X. X ⇒ X ⇒ X: every two instances choose the same argument
  choice : ∀ {T T′ : Ty 0} {a a′ b b′ : Term 0} {m : ℕ}
      {χs : StoreChanges 0 m} {W : Term m}
    → (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (X ⇒ X ⇒ X))
    → Value a → Value b
    → Value a′ → Value b′ → ∅⊢ a′ ⦂ T′ → ∅⊢ b′ ⦂ T′
    → tyApp (compileᴱ M⊢) (X ⇒ X ⇒ X) T · a · b —↠[ χs ] W → Value W
    → Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
        ((tyApp (compileᴱ M⊢) (X ⇒ X ⇒ X) T′ · a′ · b′ —↠[ χs′ ] W′)
          × Value W′ × ((IsTm a W × IsTm a′ W′) ⊎ (IsTm b W × IsTm b′ W′)))
  choice {a = a} {a′} {b} {b′} M⊢ va vb va′ vb′ ta′ tb′ r v =
    observe≺ (Either a a′ b b′)
      (Params.choice𝒪 (Either a a′ b b′) va va′ ta′
        (λ k → inj₁ (isTm₀ , isTm₀)) vb vb′ tb′
        (λ k → inj₂ (isTm₀ , isTm₀)) (reflℰ M⊢) ≺) r v 0

  -- ∀X. X: no instance returns a value
  empty-∀ : ∀ {T : Ty 0} {m : ℕ} {χs : StoreChanges 0 m} {W : Term m}
    → (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ X)
    → tyApp (compileᴱ M⊢) X T —↠[ χs ] W → Value W → ⊥
  empty-∀ {T} M⊢ r v
      with observe≺ Nothing (empty𝒪 Nothing T T (reflℰ M⊢) ≺) r v 0
  empty-∀ M⊢ r v | _ , _ , _ , _ , _ , ()

-- ∀X. X ⇒ X against a less precise program of type ★ ⇒ ★: if an instance
-- of the more precise one returns, then the less precise one returns
-- every value it is given, unchanged
ident-⊑ : ∀ {μ : I.ImpEnv 0} {M M′ : G.GTerm zero}
    {i : μ I.⊢ `∀ (X ⇒ X) ⊑ ★ ⇒ ★}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ `∀ (X ⇒ X) ⊑ ★ ⇒ ★ ∶ i
  → (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (X ⇒ X)) (M′⊢ : zero ∣ᴳ [] ⊢ M′ ⦂ ★ ⇒ ★)
  → ∀ {T : Ty 0} {a v : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m} {W : Term m}
  → Value a → Value v → ∅⊢ v ⦂ ★
  → tyApp (compileᴱ M⊢) (X ⇒ X) T · a —↠[ χs ] W → Value W
  → IsTm a W
    × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
        ((compileᴱ M′⊢ · v —↠[ χs′ ] W′) × Value W′ × IsTm v W′)
ident-⊑ M⊑ M⊢ M′⊢ {a = a} {v} va vv tv r w
    with elaboration-preserves-precision M⊑ M⊢ M′⊢
ident-⊑ M⊑ M⊢ M′⊢ {a = a} {v} va vv tv r w | q , C⊑
    with ⊑-unique q (∀⊑ nonvar-fun (∈-fun-left var-∈)
           (⇒⊑⇒ (X⊑★ only-here) (X⊑★ only-here)))
ident-⊑ M⊑ M⊢ M′⊢ {a = a} {v} va vv tv r w | q , C⊑ | refl
    with observe≺ (Exactly a v)
           (IdentOnly.identOnly𝒪 (Exactly a v) va vv tv exactly
             (closedℰ C⊑ ≺)) r w 0
ident-⊑ M⊑ M⊢ M′⊢ va vv tv r w | q , C⊑ | refl
    | n , χs′ , W′ , r′ , v′ , i , i′ = i , n , χs′ , W′ , r′ , v′ , i′
