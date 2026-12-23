module proof.LR.Relation where

-- File Charter:
--   * The step-indexed Kripke logical relation for the dynamic gradual
--     guarantee (notes/logrel-dgg.md, Sections 6 and 6.11), in two
--     directions: `≺` counts the left program's steps, `≻` the right
--     program's.
--   * `𝒱 d n p w δ Vl Vr`: the value relation at stage n, indexed by a
--     two-context precision derivation p, in world w, under an
--     interpretation δ of p's type variables.  `ℰ d n p w δ Ml Mr` is
--     its expression closure.
--   * An interpretation gives each left variable a left type and a
--     leaf, a syntactic entry (`proof.LR.Desc`), read on demand.
--   * The `∀` clauses (notes/overview.md, "The value relation") quantify
--     over futures with new names, the newest of
--     each store: the pair clause over a new pair of names (`NewPair`),
--     the left-only clause over a new left name (`NewOnly`).  The bound
--     variable's leaf is the new left name's entry, and both sides
--     apply the value to their new name (`V •`).  The link clause
--     (`∀⊑ᴸ`, `allLink`; notes/step2-q-check.md, option Q) adds a new
--     left name whose entry is sealed outermost by the existing right
--     name its right variable stands for (`NewLink`).  The clause's producer
--     chooses the new left name's tag (`Σ[ t ∈ Tag … ]`; fix A+ of
--     notes/step2-f2-options.md): it copies a hypothesis clause's tag,
--     or sets the tag the leaf gives.
--   * Well-foundedness:
--       - the value relation recurses on p at one stage;
--       - every leaf entry has a left seal, so it is read one stage down
--         (`≺`, or `≻` with a right wrapper), or by the guarded relation
--         `G` at the same stage after peeling a seal (`≻`, no wrapper);
--       - `G` reads the same stage only through tags and entries, each
--         of which peels the left term, or through the guarded left-only
--         clause (`allOnlyG`), whose body `Gᵇ` reads the same stage only
--         at a smaller body; every other call drops the stage.
--   * The guard convention for `≻` (Section 6.6): a relation whose
--     right type is `★` is `G`, whose stage-n content reads stage n − 1
--     (or the same stage on a smaller left term).  The `∀⊑`-into-`★`
--     clause is read at the same stage (notes/logrel-dgg.md, F2): the
--     left's instantiation is not counted, so reading it one stage down
--     paid the guard twice.  Its new name's entry is read as entries are
--     (notes/overview.md, Section 15, R4).
--   * The `∀⊑`-into-`★` clause also says, at every stage in `≺` and at
--     positive stages in `≻`, that the right value is injected at the
--     ground its body predicts (`injOf`; F1).
--   * Typing the right (notes/logrel-dgg.md, Section 7, "Typing the
--     right"): `Typedᴿ w T M` types M in the world's right store at a
--     store preimage of T.  A function clause takes typed right
--     arguments only; `𝒱ᵀ` is the value relation with the right value
--     typed, the hypothesis of the cast lemma.  Results of runs are
--     typed by preservation (`proof.LR.Expression`, `ℰᵍ-typed`).
--   * Right terms are in the world's right store; tags, descriptors and
--     interpretations are in its right scope (`proof.LR.World`, Design
--     (W)).
--   * Right wrappers (`Wrap`: seals and tags at store variables) are
--     peeled by `peelW`.
--   * The dead-variable clause (`allDeadStar`, at `∀⊑★ p`) instantiates
--     both sides, at a new pair of names, as the pair clause does:
--     instantiations at unrelated types (ℕ against 𝔹) are not given by
--     the fundamental lemma's `Λ⊑Λ` (notes/logrel-dgg.md, "`？` at
--     ground `∀★`").  `★`'s `∀★` payload is that clause at `★ ⊑ ★`, one
--     stage down, as its `★ → ★` payload is the function clause.

open import Data.Empty using (⊥)
import Data.Fin as Fin
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤′_; ≤′-refl; ≤′-step;
  _<_)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Level using (Lift)
open import Data.Vec using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import Consistency using (Env∼; _↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ)
open import Coercion using (_⊢_⇝_; _!; _♯_)
open import CastTerms using (Term; $; _·_; _•; _⟨_⟩; blame;
  Value; renameᵗᵐ; ⟨_,_,_⟩; _⊢_⦂_)
open import Primitives using (Const)
open import Reduction using (StoreChanges; _—↠[_]_; applyStores)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.WorldProps using (stepExt)
open import proof.LR.Steps

------------------------------------------------------------------------
-- Directions and interpretations
------------------------------------------------------------------------

-- which program's steps are counted
data Dir : Set where
  ≺ ≻ : Dir

record Interp (Δ Δ′ ΔL ΔR : TyCtx) : Set₁ where
  constructor interp
  field
    δl : Δ ⇒ˢ ΔL
    δr : Δ′ ⇒ˢ ΔR
    leaf : TyVar Δ → Entry ΔL ΔR

open Interp public

-- a relation at every world, under an interpretation in it
IRel : TyCtx → TyCtx → Set₂
IRel Δ Δ′ = (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Rel w

infixr 5 _•ˢ_ _•ˡ_

_•ˢ_ : ∀ {Δ Δ′} → Ty Δ′ → Δ ⇒ˢ Δ′ → suc Δ ⇒ˢ Δ′
(T •ˢ σ) Fin.zero = T
(T •ˢ σ) (Fin.suc X) = σ X

_•ˡ_ : ∀ {Δ ΔL ΔR}
  → Entry ΔL ΔR → (TyVar Δ → Entry ΔL ΔR) → TyVar (suc Δ) → Entry ΔL ΔR
(l •ˡ ls) Fin.zero = l
(l •ˡ ls) (Fin.suc X) = ls X

transportI : ∀ {Δ Δ′ ΔL ΔR ΔL′ ΔR′}
  → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Interp Δ Δ′ ΔL ΔR → Interp Δ Δ′ ΔL′ ΔR′
transportI σL σR (interp δl δr leaf) =
  interp (λ X → renameᵗ (toRenameᵗ σL) (δl X))
    (λ Y → renameᵗ (toRenameᵗ σR) (δr Y))
    (λ X → renameEntry σL σR (leaf X))

-- along an extension
_↑ᴵ_ : ∀ {Δ Δ′} {w w′ : World}
  → Interp Δ Δ′ (ΔL w) (ΔR w) → w′ ⊒ w → Interp Δ Δ′ (ΔL w′) (ΔR w′)
δ ↑ᴵ e = transportI (ρL e) (ρR e) δ

-- to the world with new names
_↑ᴾ_ : ∀ {Δ Δ′} {w : World}
  → Interp Δ Δ′ (ΔL w) (ΔR w) → (np : NewPair w)
  → Interp Δ Δ′ (suc (ΔL w)) (ΔRᴺ np)
δ ↑ᴾ np = transportI wk↪ᵗ (ρᴺ np) δ

_↑ᴼ_ : ∀ {Δ Δ′} {w : World}
  → Interp Δ Δ′ (ΔL w) (ΔR w) → NewOnly w
  → Interp Δ Δ′ (suc (ΔL w)) (ΔR w)
δ ↑ᴼ no = transportI wk↪ᵗ id↪ᵗ δ

extPairI : ∀ {Δ Δ′ ΔL ΔR} → Ty ΔL → Ty ΔR → Entry ΔL ΔR
  → Interp Δ Δ′ ΔL ΔR → Interp (suc Δ) (suc Δ′) ΔL ΔR
extPairI T T′ l (interp δl δr leaf) =
  interp (T •ˢ δl) (T′ •ˢ δr) (l •ˡ leaf)

extOnlyI : ∀ {Δ Δ′ ΔL ΔR} → Ty ΔL → Entry ΔL ΔR
  → Interp Δ Δ′ ΔL ΔR → Interp (suc Δ) Δ′ ΔL ΔR
extOnlyI T l (interp δl δr leaf) = interp (T •ˢ δl) δr (l •ˡ leaf)

-- the interpretation of a descriptor's own variables
envI : ∀ {Δ Δ′ ΔL ΔR}
  → Vec (Entry ΔL ΔR) Δ → Vec (Ty ΔR) Δ′ → Interp Δ Δ′ ΔL ΔR
envI env envR =
  interp (λ X → entryTy (lookup env X)) (lookup envR)
    (λ X → lookup env X)

-- the empty interpretation, for closed precision derivations
closedI : ∀ {ΔL ΔR} → Interp zero zero ΔL ΔR
closedI = interp (λ ()) (λ ()) (λ ())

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

-- a right term is typed in the world's right store, at a store
-- preimage of the scope type T
record Typedᴿ (w : World) (T : Ty (ΔR w)) (M : Term (storeR w)) : Set where
  constructor typedᴿ
  field
    preTy : Ty (storeR w)
    preTy≡ : T ≡ renameᵗ (toRenameᵗ (ιʷ w)) preTy
    typed : ⟨ storeR w , ΣR w , [] ⟩ ⊢ M ⦂ preTy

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

-- peel one right wrapper, whose contents have type R, then P
peelW : ∀ {ΘR Θ} → Θ ↪ᵗ ΘR → Wrap ΘR → Ty ΘR → (Term Θ → Set₁)
  → Term Θ → Set₁
peelW ι (rseal Y) R P (V ⟨ s ⟩) = IsSealᴿ ι Y R s × P V
peelW ι (rseal Y) R P V = ⊥₁
peelW ι (rtag Y) R P (V ⟨ c ⟩) = IsInjVarᴿ ι Y c × P V
peelW ι (rtag Y) R P V = ⊥₁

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
  Σ[ tags ∈ (TyVar ΔL′ → Tag ΔL′ Δ′) ]
  Σ[ ok ∈ (∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
                   ≡ renameTag (embedᶜˢ χsL) ρ (tag w X)) ]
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
-- Stage arithmetic
------------------------------------------------------------------------

≤′-trans : ∀ {a b c} → a ≤′ b → b ≤′ c → a ≤′ c
≤′-trans ab ≤′-refl = ab
≤′-trans ab (≤′-step bc) = ≤′-step (≤′-trans ab bc)

------------------------------------------------------------------------
-- The value relation
------------------------------------------------------------------------

-- how an entry's contents are read: one stage down, or by `G` at the
-- same stage (`≻`, no right wrapper)
data Mode : Set where
  later guarded : Mode

modeOf : ∀ {ΔR} → Dir → List (Wrap ΔR) → Mode
modeOf ≻ [] = guarded
modeOf ≻ (W ∷ Ys) = later
modeOf ≺ Ys = later

mutual
  𝒱 : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  -- `≺`, into `★` (the first clause makes `𝒱` wait for its direction)
  𝒱 ≺ n ★⊑★ w δ Vl Vr = star ≺ n w Vl Vr
  𝒱 ≺ n (ι⊑★ {ι = ι}) w δ Vl Vr = Lift _ (baseInj ι Vl Vr)
  𝒱 ≺ n (⇒⊑★ p q) w δ Vl Vr = funStar ≺ n p q w δ Vl Vr
  𝒱 ≺ n {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnly ≺ n p w δ Vl Vr
  𝒱 ≺ n (∀⊑★ p) w δ Vl Vr = allDeadStar ≺ n p w δ Vl Vr
  -- both directions
  𝒱 d n ι⊑ι w δ Vl Vr =
    Lift _ (Σ[ κ ∈ Const ] (Vl ≡ $ κ × Vr ≡ $ κ))
  𝒱 d n (X⊑Y {X = X} x) w δ Vl Vr = entry d n w (leaf δ X) Vl Vr
  𝒱 d n (X⊑★ {X = X} x) w δ Vl Vr = entry d n w (leaf δ X) Vl Vr
  𝒱 d n (⇒⊑⇒ p q) w δ Vl Vr = funRel d n p q w δ Vl Vr
  𝒱 d n (∀⊑∀ p) w δ Vl Vr = allPair d n p w δ Vl Vr
  𝒱 d n (∀⊑ᴸ {Y = Y} y Anv z p) w δ Vl Vr = allLink d n Y p w δ Vl Vr
  𝒱 d n bot-elim w δ Vl Vr = ⊥₁
  𝒱 d n bot⊑★ w δ Vl Vr = ⊥₁
  -- `≻`, into `★`: guarded
  𝒱 ≻ n {A′ = ★} p w δ Vl Vr = G n p w δ Vl Vr
  -- a left-only `∀` whose right type is not `★`
  𝒱 d n (∀⊑ Anv z p) w δ Vl Vr = allOnly d n p w δ Vl Vr

  -- the value relation at a lower stage
  𝒱≤ : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  𝒱≤ d {n′} ≤′-refl p = 𝒱 d n′ p
  𝒱≤ d (≤′-step le) p = 𝒱≤ d le p

  -- `≻` at a precision whose right type is `★`: nothing at stage 0, and
  -- otherwise the content read from stage n − 1, or from stage n on a
  -- smaller left term
  G : ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  G zero p w δ Vl Vr = ⊤₁
  G (suc k) ★⊑★ w δ Vl Vr = star ≻ (suc k) w Vl Vr
  G (suc k) (ι⊑★ {ι = ι}) w δ Vl Vr = Lift _ (baseInj ι Vl Vr)
  G (suc k) (⇒⊑★ p q) w δ Vl Vr = funStar ≻ k p q w δ Vl Vr
  G (suc k) (X⊑★ {X = X} x) w δ Vl Vr = entry ≻ (suc k) w (leaf δ X) Vl Vr
  G (suc k) {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnlyG ≻ (suc k) p w δ Vl Vr
  G (suc k) (∀⊑★ p) w δ Vl Vr = allDeadStar ≻ k p w δ Vl Vr
  G (suc k) bot⊑★ w δ Vl Vr = ⊥₁
  G (suc k) p w δ Vl Vr = 𝒱 ≻ k p w δ Vl Vr

  -- `G` at the body of a left-only `∀` into `★` (notes/logrel-dgg.md,
  -- F2), used at `≻` only (the direction is a parameter so that `ℰᵍ`
  -- does not compute in the lemmas).  A body is not a variable and its
  -- bound variable occurs in it, so `★`, a base type and a variable are
  -- not bodies, and `Gᵇ` is empty there.  It reads the same stage only
  -- at a smaller body.
  Gᵇ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} → Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  Gᵇ d zero p w δ Vl Vr = ⊤₁
  Gᵇ d (suc k) (⇒⊑★ p q) w δ Vl Vr = funStar d k p q w δ Vl Vr
  Gᵇ d (suc k) (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnlyG d (suc k) p w δ Vl Vr
  Gᵇ d (suc k) (∀⊑★ p) w δ Vl Vr = allDeadStar d k p w δ Vl Vr
  Gᵇ d (suc k) ★⊑★ w δ Vl Vr = ⊥₁
  Gᵇ d (suc k) ι⊑★ w δ Vl Vr = ⊥₁
  Gᵇ d (suc k) (X⊑★ x) w δ Vl Vr = ⊥₁
  Gᵇ d (suc k) bot⊑★ w δ Vl Vr = ⊥₁
  Gᵇ d (suc k) (∀⊑ᴸ y Anv z p) w δ Vl Vr = ⊥₁

  Gᵇ≤ : Dir → ∀ {m n} → m ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  Gᵇ≤ d {m} ≤′-refl p = Gᵇ d m p
  Gᵇ≤ d (≤′-step le) p = Gᵇ≤ d le p

  G≤ : ∀ {m n} → m ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  G≤ {m} ≤′-refl p = G m p
  G≤ (≤′-step le) p = G≤ le p

  -- an entry: peel the seals, then read the contents
  entry : Dir → ℕ → (w : World) → Entry (ΔL w) (ΔR w) → Rel w
  entry d n w (seals X Xs Ys c) (V ⟨ s ⟩) Vr =
    IsSeal X (repL Xs c) s × peelL d n w (modeOf d Ys) Xs Ys c V Vr
  entry d n w (seals X Xs Ys c) Vl Vr = ⊥₁

  peelL : Dir → ℕ → (w : World) → Mode → List (TyVar (ΔL w))
    → List (Wrap (ΔR w)) → Desc (ΔL w) (ΔR w) → Rel w
  peelL d n w g [] Ys c V Vr = peelR d n w g Ys c V Vr
  peelL d n w g (X ∷ Xs) Ys c (V ⟨ s ⟩) Vr =
    IsSeal X (repL Xs c) s × peelL d n w g Xs Ys c V Vr
  peelL d n w g (X ∷ Xs) Ys c V Vr = ⊥₁

  peelR : Dir → ℕ → (w : World) → Mode
    → List (Wrap (ΔR w)) → Desc (ΔL w) (ΔR w) → Rel w
  peelR d n w g [] c V V′ = contents d n w g c V V′
  peelR d n w g (W ∷ Ys) c V V′ =
    peelW (ιʷ w) W (repR Ys c) (peelR d n w g Ys c V) V′

  contents : Dir → ℕ → (w : World) → Mode → Desc (ΔL w) (ΔR w) → Rel w
  contents d zero w later c V V′ = ⊤₁
  contents d zero w guarded (atom A A′ R ρl ρr) V V′ = ⊤₁
  contents d (suc k) w m (atom A A′ R ρl ρr) V V′ =
    Lift _ (atomRel R ρl ρr (ιʷ w) k V V′)
  contents d (suc k) w later (desc p env envR) V V′ =
    𝒱 d k p w (envI env envR) V V′
  contents d n w guarded (desc p env envR) V V′ =
    G n p w (envI env envR) V V′

  -- `★`: both are injections, compared by the left ground
  star : Dir → ℕ → (w : World) → Rel w
  star d n w (W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩) Vr = starGround d n w g W Vr
  star d n w Vl Vr = ⊥₁

  starGround : Dir → ℕ → (w : World) → ∀ {G} → Ground G → Rel w
  starGround d n w (＇ X) W Vr = tagRel d n w (tag w X) W Vr
  starGround d n w (‵ ι) W Vr = Lift _ (baseInj ι W Vr)
  starGround d zero w ★⇒★ W Vr = ⊤₁
  starGround d (suc k) w ★⇒★ W Vr =
    funStar d k (★⊑★ {Φ = []}) ★⊑★ w closedI W Vr
  starGround d zero w ∀★ W Vr = ⊤₁
  starGround d (suc k) w ∀★ W Vr =
    allDeadStar d k (★⊑★ {Φ = dead []}) w closedI W Vr

  tagRel : Dir → ℕ → (w : World) → Tag (ΔL w) (ΔR w) → Rel w
  tagRel d n w (just Y , e) W (Wr ⟨ c ⟩) =
    IsInjVarᴿ (ιʷ w) Y c × entry d n w e W Wr
  tagRel d n w (just Y , e) W Vr = ⊥₁
  tagRel d n w (nothing , e) W Vr = entry d n w e W Vr

  -- functions: related argument values in any future, the right one
  -- typed, give related results
  funRel : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′}
    → Φ ⊢ A ⊑ A′ → Φ ⊢ B ⊑ B′ → IRel Δ Δ′
  funRel d n {A′ = A′} p q w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) Wl Wr → Value Wl → Value Wr
    → 𝒱≤ d le p w′ (δ ↑ᴵ e) Wl Wr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Wr
    → ℰᵍ d n′ w′
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) q w″ ((δ ↑ᴵ e) ↑ᴵ e′))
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
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (np : NewPair w′)
    → Σ[ t ∈ Tag (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extPairI (＇ Fin.zero) (＇ βᴺ np) (entryᴺ np)
            ((δ ↑ᴵ e) ↑ᴾ np) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr •)

  -- only the left instantiates, at a new left name, tagged as the
  -- producer chooses
  allOnly : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → only Φ ⊢ A ⊑ B → IRel Δ Δ′
  allOnly d n p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (no : NewOnly w′)
    → Σ[ t ∈ Tag (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (onlyW w′ no t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extOnlyI (＇ Fin.zero) (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- only the left instantiates, at a new left name linked to the
  -- existing right name that Y stands for (notes/step2-q-check.md):
  -- `allOnly` with a link entry in place of a left-only one
  allLink : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → (Y : TyVar Δ′) → link Y Φ ⊢ A ⊑ B → IRel Δ Δ′
  allLink d n Y p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (nl : NewLink w′ (δr (δ ↑ᴵ e) Y))
    → Σ[ t ∈ Tag (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extOnlyI (＇ Fin.zero) (entryᴸ nl)
            (transportI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- the same in `≻` into `★`, guarded (notes/logrel-dgg.md, F2), read
  -- at positive stages only: at stage k + 1 the body is read at every
  -- stage n′ ≤ k + 1, by `Gᵇ` (which is `𝒱` there at positive stages)
  allOnlyG : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → only Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  allOnlyG d zero p w δ Vl Vr = ⊤₁
  allOnlyG d (suc k) p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ suc k) (no : NewOnly w′)
    → Σ[ t ∈ Tag (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (onlyW w′ no t)
        (λ le′ w″ e′ → Gᵇ≤ d (≤′-trans le′ le) p w″
          (extOnlyI (＇ Fin.zero) (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- left `∀`, right `∀★` payload, with a dead variable: both
  -- instantiate, at a new pair of names, as in the pair clause, and the
  -- bodies are related at p.  The dead variable's leaf, the new left
  -- name's entry, is never read.  At `★⊑★` this is `∀★` against an
  -- injection at `∀★` (Section 6.5), and `★`'s `∀★` payload.
  allDead : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} → dead Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  allDead d n p w δ Vl Wr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (np : NewPair w′)
    → Σ[ t ∈ Tag (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extOnlyI (＇ Fin.zero) (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Wr •)

  allDeadStar : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → dead Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  allDeadStar d n p w δ Vl (Wr ⟨ c ⟩) = IsInj∀ c × allDead d n p w δ Vl Wr
  allDeadStar d n p w δ Vl Vr = ⊥₁

------------------------------------------------------------------------
-- The expression relation
------------------------------------------------------------------------

ℰ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
ℰ d n p w δ = ℰᵍ d n w (λ le w′ e → 𝒱≤ d le p w′ (δ ↑ᴵ e))

------------------------------------------------------------------------
-- Typed values
------------------------------------------------------------------------

-- related values whose right value is typed at its right type: the
-- hypothesis of the cast lemma and the fundamental lemma's
-- environments (notes/logrel-dgg.md, Section 7, "Typing the right")
𝒱ᵀ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
𝒱ᵀ d n {A′ = A′} p w δ Vl Vr =
  Typedᴿ w (substᵗ (δr δ) A′) Vr × 𝒱 d n p w δ Vl Vr
