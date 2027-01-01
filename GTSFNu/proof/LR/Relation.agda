module proof.LR.Relation where

-- File Charter:
--   * The step-indexed Kripke logical relation of the dynamic gradual
--     guarantee and of parametricity, in two directions: `≺` counts the
--     left program's steps, `≻` the right program's.
--   * `𝒱 d n p w δ Vl Vr`: the value relation at stage n, indexed by a
--     two-context precision derivation p, in world w, under an
--     interpretation δ of p's type variables.  `ℰ d n p w δ Ml Mr` is
--     its expression closure.  Only `ℰᵍ` depends on the direction.
--   * A value at a variable is sealed at the variable's name, and its
--     contents are related by `𝒱ᴿ`, the value relation at runtime
--     imprecision (`proof.LR.RuntimeImprecision`).
--   * A stage is spent where both sides eliminate a value: applying a
--     function, or instantiating a `∀` on both sides, takes a counted
--     step in either direction.  Seals, tags and closures cost nothing,
--     and neither does a left-only instantiation, where the right takes
--     no step.
--   * The `∀` clauses quantify over futures with new names, the newest of
--     each store: a new pair of names (`NewPair`), a new left name
--     (`NewOnly`), or a new left name linked to an existing right name
--     (`NewLink`, rule `∀⊑ᴸ`; notes/step2-q-check.md, option Q).  The
--     bound variable is read at the new left name's entry, and the
--     clause's producer chooses the entry that is the name's tag (fix A+
--     of notes/step2-f2-options.md).
--   * Into `★`, the clause of a left-only `∀` also says that the right
--     value is injected at the ground its body predicts (`injOf`).
--   * Typing the right (notes/logrel-dgg.md, Section 7, "Typing the
--     right"): `Typedᴿ w T M` types M in the world's right store at a
--     store preimage of T.  A function clause takes typed right
--     arguments only.  Results of runs are typed by preservation
--     (`proof.LR.Expression`, `ℰᵍ-typed`).
--   * Right terms are in the world's right store; tags, entries and
--     interpretations are in its right scope (`proof.LR.World`).
--   * A dead variable's `∀` instantiates both sides at a new pair of
--     names, as a paired one does.  `★`'s `∀★` payload is that clause at
--     `★ ⊑ ★`, as its `★ → ★` payload is the function clause.

open import Data.Nat using (ℕ; suc; _+_; _≤′_; ≤′-refl; ≤′-step; _<_; _<′_;
  zero)
open import Data.Nat.Properties using (s≤′s)
import Data.Fin as Fin
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Level using (Lift)
open import Data.List using ([])
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; Env∼)
open import Coercion using (_!; _⊢_⇝_; _♯_)
open import CastTerms using (Term; $; _·_; _•; _⟨_⟩; blame; Value; renameᵗᵐ;
  ⟨_,_,_⟩; _⊢_⦂_)
open import Primitives using (Const)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import proof.LR.Precision
open import proof.LR.RuntimeImprecision
open import proof.LR.Steps
open import proof.LR.World
open import proof.LR.StoreSteps using (Prefix; Steps)

------------------------------------------------------------------------
-- Directions and interpretations
------------------------------------------------------------------------

-- which program's steps are counted
data Dir : Set where
  ≺ ≻ : Dir

infixr 5 _•ˢ_

_•ˢ_ : ∀ {Δ Δ′} → Ty Δ′ → Δ ⇒ˢ Δ′ → suc Δ ⇒ˢ Δ′
(T •ˢ σ) Fin.zero = T
(T •ˢ σ) (Fin.suc X) = σ X

------------------------------------------------------------------------
-- Shapes of values
------------------------------------------------------------------------

-- the coercion seals with X, at the representation type R
IsSeal : ∀ {Δ} {μ : Env∼ Δ} {A B} → TyVar Δ → Ty Δ → μ ⊢ A ⇝ B → Set
IsSeal X R (_♯_ X′ R′) = X′ ≡ X × R′ ≡ R
IsSeal X R c = ⊥

-- a right store coercion seals with the scope variable Y, at R
IsSealᴿ : ∀ {Θ Δ} {μ : Env∼ Θ} {A B}
  → Θ ↪ᵗ Δ → TyVar Δ → Ty Δ → μ ⊢ A ⇝ B → Set
IsSealᴿ ι Y R (_♯_ Y′ R′) =
  toRenameᵗ ι Y′ ≡ Y × renameᵗ (toRenameᵗ ι) R′ ≡ R
IsSealᴿ ι Y R c = ⊥

-- a right store cast injects at the scope variable Y
IsInjVarᴿ : ∀ {Θ Δ} {μ} {A B : Ty Θ} → Θ ↪ᵗ Δ → TyVar Δ → μ ⊢ A ⇝ B → Set
IsInjVarᴿ ι Y (_! ⦃ Gᵍ = ＇ Y′ ⦄ c) = toRenameᵗ ι Y′ ≡ Y
IsInjVarᴿ ι Y c = ⊥

IsInjBase : ∀ {Δ} {μ} {A B : Ty Δ} → Base → μ ⊢ A ⇝ B → Set
IsInjBase ι (_! ⦃ Gᵍ = ‵ ι′ ⦄ c) = ι′ ≡ ι
IsInjBase ι c = ⊥

IsInj⇒ : ∀ {Δ} {μ} {A B : Ty Δ} → μ ⊢ A ⇝ B → Set
IsInj⇒ (_! ⦃ Gᵍ = ★⇒★ ⦄ c) = ⊤
IsInj⇒ c = ⊥

IsInj∀ : ∀ {Δ} {μ} {A B : Ty Δ} → μ ⊢ A ⇝ B → Set
IsInj∀ (_! ⦃ Gᵍ = ∀★ ⦄ c) = ⊤
IsInj∀ c = ⊥

-- a constant against its injection at a base type
baseInj : ∀ {ΔL ΔR} → Base → Term ΔL → Term ΔR → Set
baseInj ι ($ κ) (W ⟨ c ⟩) = IsInjBase ι c × W ≡ $ κ
baseInj ι Vl Vr = ⊥

-- a value injected at `★ → ★`, or at `∀★`
injFun injAll : ∀ {Θ} → Term Θ → Set
injFun (W ⟨ c ⟩) = IsInj⇒ c
injFun V = ⊥
injAll (W ⟨ c ⟩) = IsInj∀ c
injAll V = ⊥

-- the ground at which a left-only `∀`'s body into `★` says the right
-- value is injected (notes/logrel-dgg.md, F1): `★ → ★` for a function,
-- `∀★` for a `∀` over a dead variable, and the inner body's ground for
-- a `∀` over a left-only one.  The other derivations are not bodies.
injOf : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ B → ∀ {Θ} → Term Θ → Set
injOf (⇒⊑★ p q) V = injFun V
injOf (∀⊑ Anv z p) V = injOf p V
injOf (∀⊑★ p) V = injAll V
injOf p V = ⊤

------------------------------------------------------------------------
-- Stage arithmetic
------------------------------------------------------------------------

≤′-trans : ∀ {a b c} → a ≤′ b → b ≤′ c → a ≤′ c
≤′-trans ab ≤′-refl = ab
≤′-trans ab (≤′-step bc) = ≤′-step (≤′-trans ab bc)

-- a relation at every world, under an interpretation in it
IRel : TyCtx → TyCtx → Set₂
IRel Δ Δ′ = (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Rel w

-- a right term is typed in the world's right store, at a store
-- preimage of the scope type T
record Typedᴿ (w : World) (T : Ty (ΔR w)) (M : Term (storeR w)) : Set where
  constructor typedᴿ
  field
    preTy : Ty (storeR w)
    preTy≡ : T ≡ renameᵗ (toRenameᵗ (ιʷ w)) preTy
    typed : ⟨ storeR w , ΣR w , [] ⟩ ⊢ M ⦂ preTy

------------------------------------------------------------------------
-- The generic expression closure
------------------------------------------------------------------------

-- a value relation at the futures of w, at every stage up to n
VRel : ℕ → World → Set₂
VRel n w = ∀ {n′} → n′ ≤′ n → (w′ : World) → w′ ⊒ w → Rel w′

-- the world after two reductions, with chosen tags for the new left
-- store variables; the right ran in its store, taking reserved scope
-- variables first
Arrive : ∀ {ΔL′ ΘR′} (n n′ : ℕ) (w : World)
  → StoreChanges (ΔL w) ΔL′ → StoreChanges (storeR w) ΘR′
  → VRel n w → n′ ≤′ n → Term ΔL′ → Term ΘR′ → Set₁
Arrive {ΔL′} {ΘR′} n n′ w χsL χsR VR le Vl Vr =
  Σ[ Δ′ ∈ TyCtx ] Σ[ p′ ∈ Prefix ΘR′ Δ′ ] Σ[ ρ ∈ ΔR w ↪ᵗ Δ′ ]
  Σ[ st ∈ Steps (pre w) χsR p′ ρ ]
  Σ[ tags ∈ (TyVar ΔL′ → Entry ΔL′ Δ′) ]
  Σ[ ok ∈ (∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
                   ≡ renE (embedᶜˢ χsL) ρ (tag w X)) ]
    VR le _ (stepExt {w = w} χsL χsR st tags ok) Vl Vr

ℰᵍ : Dir → (n : ℕ) (w : World) → VRel n w → Rel w
-- the left runs out, blames within the steps, or reaches a value in k
-- steps while the right reaches a related value
ℰᵍ ≺ n w VR Ml Mr =
  Runs Ml n
  ⊎ (Σ[ k ∈ ℕ ] Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (ΔL w) Δ′ ]
       (k < n × (Ml —→^ k [ χs ] blame)))
  ⊎ (Σ[ k ∈ ℕ ] Σ[ n′ ∈ ℕ ] Σ[ le ∈ n′ ≤′ n ]
     Σ[ ΔL′ ∈ TyCtx ] Σ[ χsL ∈ StoreChanges (ΔL w) ΔL′ ] Σ[ Vl ∈ Term ΔL′ ]
     Σ[ ΘR′ ∈ TyCtx ] Σ[ χsR ∈ StoreChanges (storeR w) ΘR′ ]
     Σ[ Vr ∈ Term ΘR′ ]
       (k + n′ ≡ n × (Ml —→^ k [ χsL ] Vl) × (Mr —↠[ χsR ] Vr)
        × Value Vl × Value Vr × Arrive n n′ w χsL χsR VR le Vl Vr))
-- the right runs out, the left blames, or the right reaches a value in k
-- steps while the left reaches a related value
ℰᵍ ≻ n w VR Ml Mr =
  Runs Mr n
  ⊎ (Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (ΔL w) Δ′ ]
       (Ml —↠[ χs ] blame))
  ⊎ (Σ[ k ∈ ℕ ] Σ[ n′ ∈ ℕ ] Σ[ le ∈ n′ ≤′ n ]
     Σ[ ΔL′ ∈ TyCtx ] Σ[ χsL ∈ StoreChanges (ΔL w) ΔL′ ] Σ[ Vl ∈ Term ΔL′ ]
     Σ[ ΘR′ ∈ TyCtx ] Σ[ χsR ∈ StoreChanges (storeR w) ΘR′ ]
     Σ[ Vr ∈ Term ΘR′ ]
       (k + n′ ≡ n × (Ml —↠[ χsL ] Vl) × (Mr —→^ k [ χsR ] Vr)
        × Value Vl × Value Vr × Arrive n n′ w χsL χsR VR le Vl Vr))

------------------------------------------------------------------------
-- The value relation
------------------------------------------------------------------------

mutual
  𝒱 : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  𝒱 d n ι⊑ι w δ Vl Vr = Lift _ (Σ[ κ ∈ Const ] (Vl ≡ $ κ × Vr ≡ $ κ))
  𝒱 d n (ι⊑★ {ι = ι}) w δ Vl Vr = Lift _ (baseInj ι Vl Vr)
  𝒱 d n (X⊑Y {X = X} x) w δ (V ⟨ s ⟩) Vr =
    let e = leaf δ X in
    IsSeal (name e) (conTy e) s × 𝒱ᴿ d n w (content e) V Vr
  𝒱 d n (X⊑Y x) w δ Vl Vr = ⊥₁
  𝒱 d n (X⊑★ {X = X} x) w δ (V ⟨ s ⟩) Vr =
    let e = leaf δ X in
    IsSeal (name e) (conTy e) s × 𝒱ᴿ d n w (content e) V Vr
  𝒱 d n (X⊑★ x) w δ Vl Vr = ⊥₁
  𝒱 d n ★⊑★ w δ Vl Vr = star d n w Vl Vr
  𝒱 d n p w δ Vl Vr = 𝒮 d n p w δ Vl Vr

  -- functions and `∀`s: the derivations that can be under a left-only
  -- `∀`.  They read their parts at a lower stage or a smaller derivation;
  -- a variable reads its entry at the same stage.  So `𝒮` is apart from
  -- `𝒱` for the termination checker, which does not know that the body of
  -- a left-only `∀` is not a variable (`𝒮⇔𝒱`, `Clauses`).
  𝒮 : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  𝒮 d n (⇒⊑⇒ p q) w δ Vl Vr = funRel d n p q w δ Vl Vr
  𝒮 d n (⇒⊑★ p q) w δ Vl Vr = funStar d n p q w δ Vl Vr
  𝒮 d n (∀⊑∀ p) w δ Vl Vr = allPair d n p w δ Vl Vr
  𝒮 d n (∀⊑★ p) w δ Vl Vr = allDeadStar d n p w δ Vl Vr
  𝒮 d n {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnly d n p w δ Vl Vr
  𝒮 d n (∀⊑ Anv z p) w δ Vl Vr = allOnly d n p w δ Vl Vr
  𝒮 d n (∀⊑ᴸ {Y = Y} y Anv z p) w δ Vl Vr = allLink d n Y p w δ Vl Vr
  𝒮 d n p w δ Vl Vr = ⊥₁

  -- `𝒮` at a lower or equal stage, and `𝒱` at a lower one
  𝒮≤ : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  𝒮≤ d {n′} ≤′-refl p = 𝒮 d n′ p
  𝒮≤ d (≤′-step le) p = 𝒮≤ d le p

  𝒱< : Dir → ∀ {k n} → k <′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  𝒱< d {k} ≤′-refl p = 𝒱 d k p
  𝒱< d (≤′-step lt) p = 𝒱< d lt p

  -- an elimination on both sides, related at stage k + 1: it takes a
  -- counted step, so a value has a stage of at most k
  ℰ< : Dir → ∀ {k n} → k <′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  ℰ< d {k} lt p w δ = ℰᵍ d (suc k) w (λ le w′ e → after d le lt p w′ (δ ↑ᴵ e))

  after : Dir → ∀ {m k n} → m ≤′ suc k → k <′ n
    → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  after d ≤′-refl lt p w δ Vl Vr = ⊥₁
  after d (≤′-step le) lt p = 𝒱< d (≤′-trans (s≤′s le) lt) p

  -- the value relation at runtime imprecision: one clause for each form
  𝒱ᴿ : Dir → ℕ → (w : World) → RImp (ΔL w) (ΔR w) → Rel w
  𝒱ᴿ d n w (clo p δ) V V′ = 𝒱 d n p w δ V V′
  𝒱ᴿ d n w (atom A A′ R ρl ρr) V V′ =
    Lift _ (atomRel R ρl ρr (ιʷ w) n V V′)
  𝒱ᴿ d n w (sealᴿ D β B) V (V′ ⟨ s ⟩) =
    IsSealᴿ (ιʷ w) β B s × 𝒱ᴿ d n w D V V′
  𝒱ᴿ d n w (sealᴿ D β B) V V′ = ⊥₁
  𝒱ᴿ d n w (tagᴿ D β) V (V′ ⟨ c ⟩) = IsInjVarᴿ (ιʷ w) β c × 𝒱ᴿ d n w D V V′
  𝒱ᴿ d n w (tagᴿ D β) V V′ = ⊥₁

  -- `★`: both are injections, compared by the left ground
  star : Dir → ℕ → (w : World) → Rel w
  star d n w (W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩) Vr = starGround d n w g W Vr
  star d n w Vl Vr = ⊥₁

  starGround : Dir → ℕ → (w : World) → ∀ {G} → Ground G → Rel w
  starGround d n w (＇ X) (V ⟨ s ⟩) Vr =
    let e = tag w X in
    IsSeal (name e) (conTy e) s × 𝒱ᴿ d n w (content e) V Vr
  starGround d n w (＇ X) W Vr = ⊥₁
  starGround d n w (‵ ι) W Vr = Lift _ (baseInj ι W Vr)
  starGround d n w ★⇒★ W Vr = funStar d n (★⊑★ {Φ = []}) ★⊑★ w closedI W Vr
  starGround d n w ∀★ W Vr = allDeadStar d n (★⊑★ {Φ = dead []}) w closedI W Vr

  -- functions: related argument values at a lower stage in any future,
  -- the right one typed, give related results
  funRel : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′}
    → Φ ⊢ A ⊑ A′ → Φ ⊢ B ⊑ B′ → IRel Δ Δ′
  funRel d n {A′ = A′} p q w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {k} (lt : k <′ n) Wl Wr → Value Wl → Value Wr
    → 𝒱< d lt p w′ (δ ↑ᴵ e) Wl Wr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Wr
    → ℰ< d lt q w′ (δ ↑ᴵ e)
        (renameᵗᵐ (ρL e) Vl · Wl) (renameᵗᵐ (ρS e) Vr · Wr)

  funStar : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → Φ ⊢ A ⊑ ★ → Φ ⊢ B ⊑ ★ → IRel Δ Δ′
  funStar d n p q w δ Vl (Wr ⟨ c ⟩) = IsInj⇒ c × funRel d n p q w δ Vl Wr
  funStar d n p q w δ Vl Vr = ⊥₁

  -- both instantiate, at a new pair of names; the producer chooses the
  -- new left name's tag (notes/step2-f2-options.md, A+)
  allPair : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → pair Φ ⊢ A ⊑ B → IRel Δ Δ′
  allPair d n p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {k} (lt : k <′ n) (np : NewPair w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) ] ℰ< d lt p (pairW w′ np t)
        (extPairI (entryᴺ np) (＇ βᴺ np) ((δ ↑ᴵ e) ↑ᴾ np))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr •)

  -- the body of a left-only `∀`: the right takes no step, so it is read
  -- at the same stage
  leftBody : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → Φ ⊢ A ⊑ B → IRel Δ Δ′
  leftBody d {n′} le p w δ =
    ℰᵍ d n′ w (λ le′ w′ e → 𝒮≤ d (≤′-trans le′ le) p w′ (δ ↑ᴵ e))

  -- only the left instantiates, at a new left name, tagged as the
  -- producer chooses
  allOnly : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → only Φ ⊢ A ⊑ B → IRel Δ Δ′
  allOnly d n p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (no : NewOnly w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) ] leftBody d le p (leftW w′ t)
        (extOnlyI (entryᴼ no) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- only the left instantiates, at a new left name linked to the
  -- existing right name that Y stands for (notes/step2-q-check.md):
  -- `allOnly` with a link entry in place of a left-only one
  allLink : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → (Y : TyVar Δ′) → link Y Φ ⊢ A ⊑ B → IRel Δ Δ′
  allLink d n Y p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (nl : NewLink w′ (δr (δ ↑ᴵ e) Y))
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) ] leftBody d le p (leftW w′ t)
        (extOnlyI (entryᴸ nl) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- left `∀`, right `∀★` payload, with a dead variable: both
  -- instantiate, at a new pair of names, as in the pair clause, and the
  -- bodies are related at p.  The dead variable's leaf, the new left
  -- name's entry, is never read.  At `★⊑★` this is `∀★` against an
  -- injection at `∀★` (Section 6.5), and `★`'s `∀★` payload.
  allDead : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} → dead Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  allDead d n p w δ Vl Wr =
    ∀ {w′} (e : w′ ⊒ w) {k} (lt : k <′ n) (np : NewPair w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) ] ℰ< d lt p (pairW w′ np t)
        (extOnlyI (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Wr •)

  allDeadStar : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → dead Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  allDeadStar d n p w δ Vl (Wr ⟨ c ⟩) = IsInj∀ c × allDead d n p w δ Vl Wr
  allDeadStar d n p w δ Vl Vr = ⊥₁

------------------------------------------------------------------------
-- The expression relation
------------------------------------------------------------------------

ℰ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
ℰ d n p w δ = ℰᵍ d n w (λ {n′} _ w′ e → 𝒱 d n′ p w′ (δ ↑ᴵ e))

------------------------------------------------------------------------
-- Typed values
------------------------------------------------------------------------

-- related values whose right value is typed at its right type: the
-- hypothesis of the cast lemma and the fundamental lemma's
-- environments (notes/logrel-dgg.md, Section 7, "Typing the right")
𝒱ᵀ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
𝒱ᵀ d n {A′ = A′} p w δ Vl Vr =
  Typedᴿ w (substᵗ (δr δ) A′) Vr × 𝒱 d n p w δ Vl Vr
