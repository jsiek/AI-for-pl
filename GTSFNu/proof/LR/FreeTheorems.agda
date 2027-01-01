module proof.LR.FreeTheorems where

-- File Charter:
--   * Free theorems of compiled programs at one type variable, from the
--     relation that proves the dynamic gradual guarantee
--     (notes/one-relation.md).
--   * A new name's entry holds a chosen relation (`atom`).  `At` and `AtO`
--     say so of an interpretation's variable, for a new pair of names and
--     for a new left name alone; both are kept by extension.
--   * `atPair`: a type application is related once its reveal is, at every
--     relation between the two type arguments' values.
--   * `ident` (`∀X. X ⇒ X`), `const` (`∀X. X ⇒ ι`), `choice`
--     (`∀X. X ⇒ X ⇒ X`) and `empty-∀` (`∀X. X`) are parametricity: one
--     program at two types.
--   * `ident-⊑` is parametricity and graduality at once: a program of
--     type `∀X. X ⇒ X` against a less precise one of type `★ ⇒ ★`.

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤′_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans;
  cong; subst; subst₂)
open import Types
open import Primitives using (Const)
open import TyStore using (_∋_⦂_; Z∋; TyStore; store-empty)
open import Consistency using (Env∼; X♯; _‼_; _↪ᵗ_; toRenameᵗ; id↪ᵗ;
  wk↪ᵗ; ε↪ᵗ; _∘↪_)
  renaming (keep to keepᵗ)
open import Coercion using (_⊢_⇝_; id; _♯_; _♭_; renameᵐ⇝; 〖_,_↑_〗♯; ♯-seal)
open import CastTerms hiding (subst)
open import Reduction
open import Elaborate using (tyApp; compileᴱ)
import GradualTerms as G
import Imprecision as I
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import proof.TermRename using (renameᵗᵐ-id; renameᵗᵐ-∘)
open import proof.TypeInTermSubst using (toRename-wk-eq; typing-renameᵗ;
  renameᵗᵐ-preserves-Value)
open import Data.Nat.Properties using (≤-refl; n≤1+n)
open import TypeRenaming using (renameᵗ-id)
open import proof.LR.Precision
open import proof.LR.Steps
open import proof.LR.Frame
open import proof.LR.Meta using (elaboration-preserves-precision)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.Relation
open import proof.LR.Iff using (to; from)
open import proof.LR.InterpProps
open import proof.LR.Observe
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.StoreSteps using (more; step1)
open import proof.LR.Clauses using (fun⇔; pair⇔; only⇔)
open import proof.LR.Expression using (ℰ-down; ℰ-value)
open import proof.LR.TyAppReveal using (sealᴿ-inv)
open import proof.LR.ConvBase using (ℰ-≡)
open import proof.LR.Guarantee using (w₀; closedℰ; reflℰ)

private
  variable
    Δ Δ′ m n : TyCtx

open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)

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

under : ∀ {V : Term m} {μ : Env∼ m} {A B} {c : μ ⊢ A ⇝ B}
  → Value (V ⟨ c ⟩) → Value V
under (v 《 i 》) = v

------------------------------------------------------------------------
-- A type application at a chosen relation, on both sides
------------------------------------------------------------------------

-- the frames of a type application in a store, after its allocation
νFs : 0 ↪ᵗ m → Frames 0 → Frames (suc m)
νFs ρ Fs = renFs (id↪ᵗ ∘↪ wk↪ᵗ) (renFs ρ Fs)

------------------------------------------------------------------------
-- The identity: ∀X. X ⇒ X
------------------------------------------------------------------------

X : Ty 1
X = ＇ zero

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

open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)

------------------------------------------------------------------------
-- A variable whose entry holds a chosen relation
------------------------------------------------------------------------

-- X and Y are read at the new pair α, α′, whose payloads R relates
record At (T T′ : Ty 0) (R : PRel) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (X : TyVar Δ) (Y : TyVar Δ′)
    (α : TyVar (ΔL w)) (α′ : TyVar (storeR w)) : Set₁ where
  field
    {ρl} : 0 ↪ᵗ ΔL w
    {ρr} : 0 ↪ᵗ ΔR w
    {tyL} : Ty (ΔL w)
    {tyR} : Ty (ΔR w)
    leafA : leaf δ X ≡ sealᴸ α tyL
      (sealᴿ (atom T T′ (atomOf R) ρl ρr) (toRenameᵗ (ιʷ w) α′) tyR)
    isL : IsTy T tyL
    isR : IsTy T′ tyR
    rightA : δr δ Y ≡ ＇ toRenameᵗ (ιʷ w) α′
    {bound} : Ty (storeR w)
    storeA : ΣR w ∋ α′ ⦂ bound
    boundA : IsTy T′ bound

open At public

At-↑ : ∀ {T T′ R} {w w′ : World} (e : w′ ⊒ w)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {X Y α α′}
  → At T T′ R w δ X Y α α′
  → At T T′ R w′ (δ ↑ᴵ e) X Y (toRenameᵗ (ρL e) α) (toRenameᵗ (ρS e) α′)
ρl (At-↑ e h) = ρL e ∘↪ ρl h
ρr (At-↑ e h) = ρR e ∘↪ ρr h
tyL (At-↑ e h) = renameᵗ (toRenameᵗ (ρL e)) (tyL h)
tyR (At-↑ e h) = renameᵗ (toRenameᵗ (ρR e)) (tyR h)
leafA (At-↑ e {δ} {X} {α′ = α′} h) =
  trans (leaf-ren (ρL e) (ρR e) δ X)
    (trans (cong (renE (ρL e) (ρR e)) (leafA h))
      (cong (λ β → sealᴸ _ _ (sealᴿ _ β _)) (coh e α′)))
isL (At-↑ e h) = isTy-ren _ (isL h)
isR (At-↑ e h) = isTy-ren _ (isR h)
rightA (At-↑ e {δ} {Y = Y} {α′ = α′} h) =
  trans (δr-ren (ρL e) (ρR e) δ Y)
    (trans (cong (renameᵗ (toRenameᵗ (ρR e))) (rightA h))
      (cong ＇_ (coh e α′)))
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
sealed-in d k {w = w} {δ} {α = α} {α′} x {V} {V′} {S} {S′} {μ} {ν} h tS tS′ r =
  to (𝒱-XY d k x w {δ} {V ⟨ _♯_ {μ = μ} α S ⟩} {V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩})
    (entry-≡ d k w {Vl = V ⟨ _♯_ {μ = μ} α S ⟩} {V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩}
      (sym (leafA h))
      ((refl , isTy-≡ tS (isL h)) ,
        (refl , isTy-≡ (isTy-ren _ tS′) (isR h)) , lift r))

-- and so are the sealed payloads, as expressions
ℰ-sealed : ∀ d k {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X Y α α′} {Φ : Corr Δ Δ′} (x : Φ ∋ X ↔ Y) {V V′ S S′}
    {μ : Env∼ (ΔL w)} {ν : Env∼ (storeR w)}
    ⦃ a : μ ‼ α ≡ X♯ ⦄ ⦃ b : ν ‼ α′ ≡ X♯ ⦄
  → At T T′ R w δ X Y α α′ → IsTy T S → IsTy T′ S′
  → Value V → Value V′ → rel R k V V′
  → ℰ d k (X⊑Y x) w δ (V ⟨ _♯_ {μ = μ} α S ⟩) (V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩)
ℰ-sealed d k {w = w} {δ} x {V} {V′} {S} {S′} {μ} {ν} h tS tS′ v v′ r =
  ℰ-value d k (X⊑Y x) w {δ} (v 《 seal ⦃ _ ⦄ 》) (v′ 《 seal ⦃ _ ⦄ 》)
    (sealed-in d k x {V} {V′} {S} {S′} {μ} {ν} h tS tS′ r)

-- revealing the variable gives the payloads
unseal : ∀ d k {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X Y α α′} {Φ : Corr Δ Δ′} (x : Φ ∋ X ↔ Y) {V V′ S S′}
    {μ : Env∼ (ΔL w)} {ν : Env∼ (storeR w)}
    ⦃ a : μ ‼ α ≡ X♯ ⦄ ⦃ b : ν ‼ α′ ≡ X♯ ⦄
  → At T T′ R w δ X Y α α′ → IsTy T S → IsTy T′ S′
  → Value V → Value V′ → 𝒱 d k (X⊑Y x) w δ V V′
  → 𝒪 d k w R (V ⟨ _♭_ {μ = μ} α S ⟩) (V′ ⟨ _♭_ {μ = ν} α′ S′ ⟩)
unseal d zero {R = R} {w} x h tS tS′ v v′ r = 𝒪-zero d w R
unseal d (suc k) {w = w} {δ} x {V} {V′} h tS tS′ v v′ r
    with sealedL-inv (entry-≡ d (suc k) w {Vl = V} {V′} (leafA h)
      (from (𝒱-XY d (suc k) x w {δ} {V} {V′}) r))
unseal d (suc k) {T} {T′} {R} {w} {α′ = α′} x h tS tS′ v v′ r
    | W , (_ , m₁ , refl) , s
    with sealᴿ-inv d (suc k) w {atom T T′ (atomOf R) (ρl h) (ρr h)}
      {α = α′} {bound h} {W} refl
      (isTy-≡ (isTy-ren _ (boundA h)) (isR h)) v′ s
unseal d (suc k) {R = R} {w} x h tS tS′ v v′ r
    | W , (_ , m₁ , refl) , s | W′ , (_ , n₁ , refl) , lift q
    with isTy-≡ tS (isL h) | isTy-≡ tS′ (boundA h)
unseal d (suc k) {R = R} {w} x h tS tS′ v v′ r
    | W , (_ , m₁ , refl) , s | W′ , (_ , n₁ , refl) , lift q | refl | refl =
  𝒪-pure d k w R (seal-unseal ⦃ m₁ ⦄ (under v)) (seal-unseal ⦃ n₁ ⦄ (under v′))
    (𝒪-value d k w R (under v) (under v′) (relDown R q))

-- a sealed value is typed at the variable
seal-typed : ∀ {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {X Y α α′} {V′ S′} {ν : Env∼ (storeR w)} ⦃ b : ν ‼ α′ ≡ X♯ ⦄
  → At T T′ R w δ X Y α α′ → IsTy T′ S′
  → ⟨ storeR w , ΣR w , [] ⟩ ⊢ V′ ⦂ S′
  → Typedᴿ w (δr δ Y) (V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩)
seal-typed {α′ = α′} h tS′ t with isTy-≡ tS′ (boundA h)
seal-typed {α′ = α′} h tS′ t | refl =
  typedᴿ (＇ α′) (rightA h) (⊢⟨⟩ t (_♯_ α′ _) (♯-seal (storeA h)))

------------------------------------------------------------------------
-- Applying a related function in the same world
------------------------------------------------------------------------

apply : ∀ d k {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′)
    (q : Φ ⊢ B ⊑ B′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {U U′ V V′}
  → 𝒱 d (suc k) (⇒⊑⇒ p q) w δ U U′ → Value V → Value V′
  → 𝒱 d k p w δ V V′ → Typedᴿ w (substᵗ (δr δ) A′) V′
  → ℰ d k q w δ (U · V) (U′ · V′)
apply d k {A′ = A′} p q w {δ} {U} {U′} r v v′ a t =
  ℰ-down d (n≤1+n k) q w
    (ℰ-resp d (suc k) q w (↑ᴵ-refl {w = w} δ)
      (ℰᵍ-≡ (cong (_· _) (renameᵗᵐ-id U)) (cong (_· _) (renameᵗᵐ-id U′))
        (to (fun⇔ d (suc k) p q w) r (⊒-refl w) ≤-refl _ _ v v′
          (𝒱-resp d k p w (sym (↑ᴵ-refl {w = w} δ)) a)
          (Typedᴿ-resp A′ (sym (↑ᴵ-refl {w = w} δ)) t))))

-- to related payloads, sealed at a variable
apply-sealed : ∀ d k {w T T′ R} {Φ : Corr Δ Δ′} {X Y α α′} (x : Φ ∋ X ↔ Y)
    {B B′} (q : Φ ⊢ B ⊑ B′) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {U U′ V V′ S S′} {μ : Env∼ (ΔL w)} {ν : Env∼ (storeR w)}
    ⦃ a : μ ‼ α ≡ X♯ ⦄ ⦃ b : ν ‼ α′ ≡ X♯ ⦄
  → 𝒱 d (suc k) (⇒⊑⇒ (X⊑Y x) q) w δ U U′ → At T T′ R w δ X Y α α′
  → IsTy T S → IsTy T′ S′ → Value V → Value V′ → rel R k V V′
  → ⟨ storeR w , ΣR w , [] ⟩ ⊢ V′ ⦂ S′
  → ℰ d k q w δ (U · (V ⟨ _♯_ {μ = μ} α S ⟩)) (U′ · (V′ ⟨ _♯_ {μ = ν} α′ S′ ⟩))
apply-sealed d k {w} x q {δ} {U} {U′} {V} {V′} {S} {S′} {μ} {ν} r h tS tS′ v v′
    a t =
  apply d k (X⊑Y x) q w {δ} {U} {U′} r (v 《 seal ⦃ _ ⦄ 》) (v′ 《 seal ⦃ _ ⦄ 》)
    (sealed-in d k x {V} {V′} {S} {S′} {μ} {ν} h tS tS′ a)
    (seal-typed {ν = ν} h tS′ t)

------------------------------------------------------------------------
-- A new pair of names whose entry holds a chosen relation
------------------------------------------------------------------------

module Fresh (T T′ : Ty 0) (R : PRel) (w : World) {Tr : Ty (storeR w)}
    (tr : IsTy T′ Tr) where

  private
    s1 = step1 (pre w) (bind Tr)

  np : NewPair w
  np = newPair Tr (proj₁ (proj₂ s1)) (proj₁ (proj₂ (proj₂ s1)))
    (proj₂ (proj₂ (proj₂ s1))) _ (atom T T′ (atomOf R) ε↪ᵗ ε↪ᵗ)
    (subst (atom T T′ (atomOf R) ε↪ᵗ ε↪ᵗ ⦂ _ ⊑ᴿ_)
      (isTy-≡ (isTy-ren _ isTy₀) (isTy-ren _ (isTy-ren suc tr))) ⊢atom)

  -- the bound variable is read at the new pair
  at-new : ∀ t (δ : Interp Δ Δ′ (suc (ΔL w)) (ΔRᴺ np))
    → At T T′ R (pairW w np t) (extPairI (entryᴺ np) (＇ βᴺ np) δ)
        zero zero zero zero
  ρl (at-new t δ) = ε↪ᵗ
  ρr (at-new t δ) = ε↪ᵗ
  tyL (at-new t δ) = _
  tyR (at-new t δ) = _
  leafA (at-new t δ) = refl
  isL (at-new t δ) = isTy-ren _ isTy₀
  isR (at-new t δ) = isTy-ren _ (isTy-ren suc tr)
  rightA (at-new t δ) = refl
  bound (at-new t δ) = ⇑ᵗ Tr
  storeA (at-new t δ) = Z∋ refl
  boundA (at-new t δ) = isTy-ren suc tr

-- the older variables, in the world with the new pair and under its binder
At-old : ∀ {T T′ R} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {X Y α α′}
    (np : NewPair w) t
  → At T T′ R w δ X Y α α′
  → At T T′ R (pairW w np t)
      (extPairI (entryᴺ np) (＇ βᴺ np) ((δ ↑ᴵ ⊒-refl w) ↑ᴾ np))
      (suc X) (suc Y) (suc α) (suc α′)
At-old {T = T} {T′} {R} {w} {δ} {X} {Y} {α} {α′} np t h =
  subst₂ (At T T′ R (pairW w np t) _ (suc X) (suc Y)) (toRename-wk-eq α)
    (toRename-wk-eq α′) (under-binder h₀)
  where
  h₀ : At T T′ R (pairW w np t) ((δ ↑ᴵ ⊒-refl w) ↑ᴾ np) X Y
    (toRenameᵗ wk↪ᵗ α) (toRenameᵗ wk↪ᵗ α′)
  h₀ = At-↑ (pairW⊒ w np t)
    (subst (λ δ₁ → At T T′ R w δ₁ X Y α α′) (sym (↑ᴵ-refl {w = w} δ)) h)

  under-binder : ∀ {δ₁ : Interp _ _ _ _} {β β′}
    → At T T′ R (pairW w np t) δ₁ X Y β β′
    → At T T′ R (pairW w np t) (extPairI (entryᴺ np) (＇ βᴺ np) δ₁)
        (suc X) (suc Y) β β′
  ρl (under-binder a) = ρl a
  ρr (under-binder a) = ρr a
  tyL (under-binder a) = tyL a
  tyR (under-binder a) = tyR a
  bound (under-binder a) = bound a
  leafA (under-binder a) = leafA a
  isL (under-binder a) = isL a
  isR (under-binder a) = isR a
  rightA (under-binder a) = rightA a
  storeA (under-binder a) = storeA a
  boundA (under-binder a) = boundA a

------------------------------------------------------------------------
-- A type application at a chosen relation, on both sides
------------------------------------------------------------------------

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
      → Value V → Value V′ → 𝒱 d k (∀⊑∀ p) w (closedI ↑ᴵ e) V V′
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
              s))
      where
      open Fresh T T′ R w {renameᵗ (toRenameᵗ (ρS e)) T′} (isTy-ren _ isTy₀)

      body = to (pair⇔ d (suc k) p w) r (⊒-refl w) (n≤1+n k) np
      t = proj₁ body

------------------------------------------------------------------------
-- The identity: ∀X. X ⇒ X
------------------------------------------------------------------------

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
    (apply-sealed d k x (X⊑Y x) ⦃ _ ⦄ ⦃ _ ⦄ r h tS tS′ (isTm-value i va)
      (isTm-value i′ va′) (rel-ren R ra i i′ k) (isTm-typed i′ tS′ ta′))
    (λ e {n′} le v v′ s →
      unseal d n′ x ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e h) (isTy-ren _ t₂) (isTy-ren _ t₂′)
        v v′ s)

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
    last (suc n) w (lift (κ , refl , refl)) =
      𝒪-pure d n w SameConst (β-id ($ κ)) (β-id ($ κ))
        (𝒪-value d n w SameConst ($ κ) ($ κ) (κ , refl , refl))

    K : Reveals T T′ R SameConst p (app₁ a ∷ []) (app₁ a′ ∷ [])
      〖 zero , ⇑ᵗ T ↑ X ⇒ ‵ ι 〗♯ 〖 zero , ⇑ᵗ T′ ↑ X ⇒ ‵ ι 〗♯ d
    K {w = w} {zero} ρ ρ′ π π′ h u u′ r = 𝒪-zero d w SameConst
    K {w = w} {suc k} ρ ρ′ π π′ {δ} h u u′ r =
      𝒪-pure d k w SameConst (β-⇒ u v) (β-⇒ u′ v′)
        (𝒪-bind d k w SameConst (cast _ ∷ []) (cast _ ∷ [])
          (apply-sealed d k ↔-here ι⊑ι ⦃ _ ⦄ ⦃ _ ⦄ r h (tyArg ρ π)
            (tyArg ρ′ π′) v v′ (rel-ren R ra (tmArg ρ π) (tmArg ρ′ π′) k)
            (isTm-typed (tmArg ρ′ π′) (tyArg ρ′ π′) ta′))
          (λ {w′} e {n′} le _ _ s → last n′ w′ {δ ↑ᴵ e} s))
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
    K {w = w} {suc k} ρ ρ′ π π′ {δ} h u u′ r =
      𝒪-keep d k w R (ξ-·₁ (pure-step (β-⇒ u v)) refl)
        (ξ-·₁ (pure-step (β-⇒ u′ v′)) refl)
        (𝒪-bind d k w R (cast _ ∷ app₁ _ ∷ []) (cast _ ∷ app₁ _ ∷ [])
          (apply-sealed d k ↔-here (⇒⊑⇒ Xᵖ Xᵖ) ⦃ _ ⦄ ⦃ _ ⦄ r h (tyArg ρ π)
            (tyArg ρ′ π′) v v′ (rel-ren R ra (tmArg ρ π) (tmArg ρ′ π′) k)
            (isTm-typed (tmArg ρ′ π′) (tyArg ρ′ π′) ta′))
          second)
      where
      v = isTm-value (tmArg ρ π) va
      v′ = isTm-value (tmArg ρ′ π′) va′

      second : ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ k) → ∀ {V V′}
        → Value V → Value V′
        → 𝒱 d n′ (⇒⊑⇒ Xᵖ Xᵖ) w′ (δ ↑ᴵ e) V V′ → _
      second {w′} e {zero} le g g′ s = 𝒪-zero d w′ R
      second {w′} e {suc n′} le g g′ s =
        𝒪-pure d n′ w′ R (β-⇒ g (isTm-value ib vb))
          (β-⇒ g′ (isTm-value ib′ vb′))
          (revealId d n′ ↔-here ⦃ _ ⦄ ⦃ _ ⦄ ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e h)
            (isTy-ren _ (tyArg ρ π)) (isTy-ren _ (tyArg ρ′ π′))
            (isTy-ren _ (tyArg ρ π)) (isTy-ren _ (tyArg ρ′ π′))
            g g′ s ib ib′ vb vb′ tb′ rb)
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
  Σ[ ρl ∈ 0 ↪ᵗ ΔL w ] Σ[ ρr ∈ 0 ↪ᵗ ΔR w ] Σ[ S ∈ Ty (ΔL w) ]
    (IsTy T S × leaf δ X ≡ sealᴸ α S (atom T ★ (atomOf R) ρl ρr))

AtO-↑ : ∀ {T R} {w w′ : World} (e : w′ ⊒ w)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {X α}
  → AtO T R w δ X α → AtO T R w′ (δ ↑ᴵ e) X (toRenameᵗ (ρL e) α)
AtO-↑ e {δ} {X} (ρl , ρr , S , t , eq) =
  _ , _ , _ , isTy-ren _ t ,
  trans (leaf-ren (ρL e) (ρR e) δ X) (cong (renE (ρL e) (ρR e)) eq)

module IdentOnly (R : PRel) {F G : Term 0} {T : Ty 0} {a v : Term 0}
    (va : Value a) (vv : Value v) (tv : ∅⊢ v ⦂ ★) (ra : Rel∞ R a v) where

  Xᴼ : only [] ⊢ X ⊑ ★
  Xᴼ = X⊑★ only-here

  concealO : ∀ k {w} {δ : Interp 1 0 (ΔL w) (ΔR w)} {α V V′ S}
      {μ : Env∼ (ΔL w)} ⦃ m : μ ‼ α ≡ X♯ ⦄
    → AtO T R w δ zero α → IsTy T S → rel R k V V′
    → 𝒱 ≺ k Xᴼ w δ (V ⟨ _♯_ {μ = μ} α S ⟩) V′
  concealO k {w} {δ} {α} {V} {V′} {S} {μ} (ρl , ρr , S₀ , t₀ , eq) t r =
    to (𝒱-X★ ≺ k {Ψ = only []} only-here w {δ} {V ⟨ _♯_ {μ = μ} α S ⟩} {V′})
      (entry-≡ ≺ k w {Vl = V ⟨ _♯_ {μ = μ} α S ⟩} {V′} (sym eq)
        ((refl , isTy-≡ t t₀) , lift r))

  applyO : ∀ k {w} {δ : Interp 1 0 (ΔL w) (ΔR w)} {α U U′ V V′ S}
      {μ : Env∼ (ΔL w)} ⦃ m : μ ‼ α ≡ X♯ ⦄
    → 𝒱 ≺ (suc k) (⇒⊑⇒ Xᴼ Xᴼ) w δ U U′ → AtO T R w δ zero α → IsTy T S
    → Value V → Value V′ → rel R k V V′ → ⟨ storeR w , ΣR w , [] ⟩ ⊢ V′ ⦂ ★
    → ℰ ≺ k Xᴼ w δ (U · (V ⟨ _♯_ {μ = μ} α S ⟩)) (U′ · V′)
  applyO k {w} {δ} {α} {U} {U′} {V} {V′} {S} {μ} r h tS v v′ q t =
    apply ≺ k Xᴼ Xᴼ w {δ} {U} {U′} {V ⟨ _♯_ {μ = μ} α S ⟩} {V′} r
      (v 《 seal ⦃ _ ⦄ 》) v′ (concealO k {w} {δ} {α} {V} {V′} {S} {μ} h tS q)
      (typedᴿ ★ refl t)

  revealO : ∀ k {w} {δ : Interp 1 0 (ΔL w) (ΔR w)} {α V V′ S}
      {μ : Env∼ (ΔL w)} ⦃ m : μ ‼ α ≡ X♯ ⦄
    → AtO T R w δ zero α → IsTy T S → Value V → Value V′
    → 𝒱 ≺ k Xᴼ w δ V V′ → 𝒪 ≺ k w R (V ⟨ _♭_ {μ = μ} α S ⟩) V′
  revealO zero {w} h t g g′ r = 𝒪-zero ≺ w R
  revealO (suc k) {w} {δ} {α} {V} {V′} (ρl , ρr , S₀ , t₀ , eq) t g g′ r
      with sealedL-inv (entry-≡ ≺ (suc k) w {Vl = V} {V′} eq
             (from (𝒱-X★ ≺ (suc k) {Ψ = only []} only-here w {δ} {V} {V′}) r))
         | isTy-≡ t t₀
  revealO (suc k) {w} {δ} {α} {V} {V′} (ρl , ρr , S₀ , t₀ , eq) t g g′ r
      | W , (_ , m₁ , refl) , lift q | refl =
    𝒪-pureL k w R (seal-unseal ⦃ m₁ ⦄ (under g))
      (𝒪-value ≺ k w R (under g) g′ (relDown R q))

  identOnly𝒪 : ∀ {Anv z}
    → (∀ n → ℰ ≺ n (∀⊑ Anv z (⇒⊑⇒ Xᴼ Xᴼ)) w₀ closedI F G)
    → ∀ n → 𝒪 ≺ n w₀ R (tyApp F (X ⇒ X) T · a) (G · v)
  identOnly𝒪 {Anv} {z} hF n =
    𝒪-bind ≺ n w₀ R (bodyν T c ∷ app₁ a ∷ []) (app₁ v ∷ []) (hF n) atF
    where
    p = ⇒⊑⇒ Xᴼ Xᴼ
    c = 〖 zero , ⇑ᵗ T ↑ X ⇒ X 〗♯

    atF : ∀ {w} (e : w ⊒ w₀) {k} (le : k ≤′ n) → ∀ {V V′}
      → Value V → Value V′ → 𝒱 ≺ k (∀⊑ Anv z p) w (closedI ↑ᴵ e) V V′
      → 𝒪 ≺ k w R (plugs (renFs (ρL e) (bodyν T c ∷ app₁ a ∷ [])) V)
          (V′ · renameᵗᵐ (ρS e) v)
    atF {w} e {zero} le g g′ r = 𝒪-zero ≺ w R
    atF {w} e {suc k} le {V} {V′} g g′ r =
      𝒪-only k w R t
        (plugs-steps (app₁ (renameᵗᵐ (ρL e) a) ∷ []) (more (ν-step g) none))
        (𝒪-bind ≺ k (leftW w t) R
          (cast _ ∷ νFs (ρL e) (app₁ a ∷ [])) (app₁ _ ∷ [])
          start inner)
      where
      no : NewOnly w
      no = newOnly _ (atom T ★ (atomOf R) ε↪ᵗ ε↪ᵗ) ⊢atom

      body = to (only⇔ ≺ (suc k) Anv z p w) r (⊒-refl w) (n≤1+n k) no
      t = proj₁ body

      δ₁ : Interp 1 0 (suc (ΔL w)) (ΔR w)
      δ₁ = extOnlyI (entryᴼ no)
        (renI wk↪ᵗ id↪ᵗ ((closedI ↑ᴵ e) ↑ᴵ ⊒-refl w))

      start : ℰ ≺ k p (leftW w t) δ₁ (V •) V′
      start = ℰ-≡ ≺ k p (leftW w t) δ₁ (cong _• (renameᵗᵐ-id V))
        (renameᵗᵐ-id V′) (proj₂ body)

      inner : ∀ {w′} (e′ : w′ ⊒ leftW w t) {n′} (le′ : n′ ≤′ k)
        → ∀ {U U′} → Value U → Value U′ → 𝒱 ≺ n′ p w′ (δ₁ ↑ᴵ e′) U U′
        → 𝒪 ≺ n′ w′ R
            (plugs (renFs (ρL e′) (cast (renameᵐ⇝ (keepᵗ (ρL e)) c)
              ∷ νFs (ρL e) (app₁ a ∷ []))) U)
            (U′ · renameᵗᵐ (ρS e′) (renameᵗᵐ (ρS e) v))
      inner {w′} e′ {zero} le′ u u′ s = 𝒪-zero ≺ w′ R
      inner {w′} e′ {suc j} le′ u u′ s =
        𝒪-pureL j w′ R (β-⇒ u (isTm-value i va))
          (𝒪-bind ≺ j w′ R (cast _ ∷ []) []
            (applyO j {w′} {δ₁ ↑ᴵ e′} ⦃ _ ⦄ s at (tyArg (ρL e) (ρL e′))
              (isTm-value i va) (isTm-value i′ vv) (rel-ren R ra i i′ j)
              (isTm-typed i′ refl tv))
            (λ {w″} e″ {m} le″ x x′ q →
              revealO m {w″} {(δ₁ ↑ᴵ e′) ↑ᴵ e″} ⦃ _ ⦄
                (AtO-↑ e″ {δ₁ ↑ᴵ e′} {zero} at)
                (isTy-ren _ (tyArg (ρL e) (ρL e′))) x x′ q))
        where
        i = tmArg (ρL e) (ρL e′)
        i′ = isTm-ren (ρS e′) (isTm-ren (ρS e) isTm₀)
        at = AtO-↑ e′ {δ₁} {zero} {zero}
          (ε↪ᵗ , ε↪ᵗ , _ , isTy-ren _ isTy₀ , refl)

------------------------------------------------------------------------
-- The exact theorems, for compiled programs
------------------------------------------------------------------------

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
ident-⊑ M⊑ M⊢ M′⊢ {T} {a} {v} va vv tv r w
    with elaboration-preserves-precision M⊑ M⊢ M′⊢
ident-⊑ M⊑ M⊢ M′⊢ {T} {a} {v} va vv tv r w | q , C⊑
    with ⊑-unique q (∀⊑ nonvar-fun (∈-fun-left var-∈)
           (⇒⊑⇒ (X⊑★ only-here) (X⊑★ only-here)))
ident-⊑ M⊑ M⊢ M′⊢ {T} {a} {v} va vv tv r w | q , C⊑ | refl
    with observe≺ (Exactly a v)
           (IdentOnly.identOnly𝒪 (Exactly a v) {compileᴱ M⊢} {compileᴱ M′⊢} {T}
             va vv tv exactly {nonvar-fun} {∈-fun-left var-∈}
             (closedℰ C⊑ ≺)) r w 0
ident-⊑ M⊑ M⊢ M′⊢ va vv tv r w | q , C⊑ | refl
    | n , χs′ , W′ , r′ , v′ , i , i′ = i , n , χs′ , W′ , r′ , v′ , i′
