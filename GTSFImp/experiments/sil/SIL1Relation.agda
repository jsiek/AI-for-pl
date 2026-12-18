module experiments.sil.SIL1Relation where

-- File Charter:
--   * An experiment (notes/sil-experiment.md): the DGG logical relation
--     of `proof.LR.Relation` written in Step-Indexed Logic, version 1
--     (`sil1/StepIndexedLogic.agda`).  Same worlds, codes, directions
--     and clauses; what changes is how the stage is handled.
--   * There is no stage argument.  Every formula is a SIL formula, and
--     the places where the original reads a lower stage are `▷ˢ` in
--     front of a reference to the recursive predicate (`ask`).  The
--     quantification over lower stages (`n′ ≤ n`) in the function and
--     `∀` clauses is SIL's implication and is not written.
--   * One recursive predicate (`μᵒ body`) over the queries `Query`:
--     the value relation, `★`'s function payload, `★`'s `∀` payload and
--     the expression relation.  Everything else is ordinary structural
--     recursion that builds a formula (`pre𝒱` and the rest), on the
--     derivation, on the left value (an entry peels a seal), and on a
--     fuel argument that bounds how often a code leaf is read at the
--     same stage (at most twice; `fuel`).
--   * Leaves are codes, not semantic relations, because SIL's recursive
--     predicates range over a type in `Set` (`Query`).  The four kinds
--     of code leaf record how the original's leaf read its code:
--     `below` at the read stage after a counted instantiation
--     (`leafBelowS`), `guardS` by `G` at the read stage (`leafG`),
--     `laterS` one stage down (`laterΩ`), and `none` (dead).
--   * A `below` leaf is only created under a counted step: the pair
--     clause and the `≺` left-only clause read their body through the
--     recursive predicate, at least one `▷ˢ` down (`ℰ⁺`).

open import Data.Empty using (⊥)
import Data.Fin as Fin
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Product using (Σ; Σ-syntax; _×_; _,_; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Vec using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import StepIndexedLogic
  using (Setᵒ; Setˢ; Later; Now; cons; ∅; μᵒ; ▷ˢ; _∈_; zeroˢ;
         ∀ˢ; ∃ˢ; _ˢ; _ⁱ; _×ˢ_; _⊎ˢ_; _→ˢ_; Inhabited)

open import Types
open import Consistency using (_⊢_∼_; _!; _↪ᵗ_; toRenameᵗ; keep)
open import Conversion using (Conv↓; seal; _↦↓_; `∀↓_; id↓)
open import CastTerms using (Term; $; _·_; _⦂∀_[_]; _⟨_⟩; _↓_; blame;
  Value; renameᵗᵐ; ⟨_,_,_⟩; _⊢_⦂_)
open import Primitives using (Const)
open import Reduction using (StoreChanges; _—↠[_]_; []; _∷_)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.WorldProps using (stepExt)
open import proof.LR.Steps using (_—→^_[_]_; Runs; none; more; embedᶜˢ)

------------------------------------------------------------------------
-- Directions, leaves and interpretations
------------------------------------------------------------------------

data Dir : Set where
  ≺ ≻ : Dir

-- a variable's values: a store variable's entry, or the code a `∀`
-- clause instantiated at, read as the original's semantic leaves were
data Leaf (ΔL ΔR : TyCtx) : Set where
  syn : Entry ΔL ΔR → Leaf ΔL ΔR
  below guardS laterS : SDesc ΔL ΔR → Leaf ΔL ΔR
  none : Leaf ΔL ΔR

record Interp (Δ Δ′ ΔL ΔR : TyCtx) : Set where
  constructor interp
  field
    δl : Δ ⇒ˢ ΔL
    δr : Δ′ ⇒ˢ ΔR
    leaf : TyVar Δ → Leaf ΔL ΔR

open Interp public

infixr 5 _•ˢ_ _•ˡ_

_•ˢ_ : ∀ {Δ Δ′} → Ty Δ′ → Δ ⇒ˢ Δ′ → suc Δ ⇒ˢ Δ′
(T •ˢ σ) Fin.zero = T
(T •ˢ σ) (Fin.suc X) = σ X

_•ˡ_ : ∀ {Δ ΔL ΔR}
  → Leaf ΔL ΔR → (TyVar Δ → Leaf ΔL ΔR) → TyVar (suc Δ) → Leaf ΔL ΔR
(l •ˡ ls) Fin.zero = l
(l •ˡ ls) (Fin.suc X) = ls X

transportLeaf : ∀ {ΔL ΔR ΔL′ ΔR′}
  → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Leaf ΔL ΔR → Leaf ΔL′ ΔR′
transportLeaf σL σR (syn e) = syn (renameEntry σL σR e)
transportLeaf σL σR (below c) = below (renameSDesc σL σR c)
transportLeaf σL σR (guardS c) = guardS (renameSDesc σL σR c)
transportLeaf σL σR (laterS c) = laterS (renameSDesc σL σR c)
transportLeaf σL σR none = none

infixl 6 _↑ᴵ_

_↑ᴵ_ : ∀ {Δ Δ′} {w w′ : World}
  → Interp Δ Δ′ (ΔL w) (ΔR w) → w′ ⊒ w → Interp Δ Δ′ (ΔL w′) (ΔR w′)
interp δl δr leaf ↑ᴵ e =
  interp (λ X → renameᵗ (toRenameᵗ (ρL e)) (δl X))
    (λ Y → renameᵗ (toRenameᵗ (ρR e)) (δr Y))
    (λ X → transportLeaf (ρL e) (ρR e) (leaf X))

extPairI : ∀ {Δ Δ′ ΔL ΔR} → Ty ΔL → Ty ΔR → Leaf ΔL ΔR
  → Interp Δ Δ′ ΔL ΔR → Interp (suc Δ) (suc Δ′) ΔL ΔR
extPairI T T′ l (interp δl δr leaf) =
  interp (T •ˢ δl) (T′ •ˢ δr) (l •ˡ leaf)

extOnlyI : ∀ {Δ Δ′ ΔL ΔR} → Ty ΔL → Leaf ΔL ΔR
  → Interp Δ Δ′ ΔL ΔR → Interp (suc Δ) Δ′ ΔL ΔR
extOnlyI T l (interp δl δr leaf) = interp (T •ˢ δl) δr (l •ˡ leaf)

envI : ∀ {Δ Δ′ ΔL ΔR}
  → Vec (Entry ΔL ΔR) Δ → Vec (Ty ΔR) Δ′ → Interp Δ Δ′ ΔL ΔR
envI env envR =
  interp (λ X → entryTy (lookup env X)) (lookup envR)
    (λ X → syn (lookup env X))

closedI : ∀ {ΔL ΔR} → Interp zero zero ΔL ΔR
closedI = interp (λ ()) (λ ()) (λ ())

-- the leaf of a left-only variable in `≻`: by `G` without a right
-- wrapper, one stage down behind one
onlyLeaf≻ : ∀ {ΔL ΔR} → SDesc ΔL ΔR → Leaf ΔL ΔR
onlyLeaf≻ c@(sdesc Xs [] d) = guardS c
onlyLeaf≻ c@(sdesc Xs (W ∷ Ys) d) = laterS c

------------------------------------------------------------------------
-- Shapes of values (as in proof.LR.Relation)
------------------------------------------------------------------------

IsSeal : ∀ {Δ A B} → TyVar Δ → Ty Δ → Conv↓ Δ A B → Set
IsSeal X R (seal X′ R′) = X′ ≡ X × R′ ≡ R
IsSeal X R (c ↦↓ d) = ⊥
IsSeal X R (`∀↓ c) = ⊥
IsSeal X R (id↓ A) = ⊥

IsSealᴿ : ∀ {Θ Δ A B} → Θ ↪ᵗ Δ → TyVar Δ → Ty Δ → Conv↓ Θ A B → Set
IsSealᴿ ι Y R (seal Y′ R′) =
  toRenameᵗ ι Y′ ≡ Y × renameᵗ (toRenameᵗ ι) R′ ≡ R
IsSealᴿ ι Y R (c ↦↓ d) = ⊥
IsSealᴿ ι Y R (`∀↓ c) = ⊥
IsSealᴿ ι Y R (id↓ A) = ⊥

IsInjVarᴿ : ∀ {Θ Δ} {μ} {A B : Ty Θ} → Θ ↪ᵗ Δ → TyVar Δ → μ ⊢ A ∼ B → Set
IsInjVarᴿ ι Y (_! ⦃ Gᵍ = ＇ Y′ ⦄ c) = toRenameᵗ ι Y′ ≡ Y
IsInjVarᴿ ι Y c = ⊥

record Typedᴿ (w : World) (T : Ty (ΔR w)) (M : Term (storeR w)) : Set where
  constructor typedᴿ
  field
    preTy : Ty (storeR w)
    preTy≡ : T ≡ renameᵗ (toRenameᵗ (ιʷ w)) preTy
    typed : ⟨ storeR w , ΣR w , [] ⟩ ⊢ M ⦂ preTy

IsInjBase : ∀ {Δ} {μ} {A B : Ty Δ} → Base → μ ⊢ A ∼ B → Set
IsInjBase ι (_! ⦃ Gᵍ = ‵ ι′ ⦄ c) = ι′ ≡ ι
IsInjBase ι c = ⊥

IsInj⇒ : ∀ {Δ} {μ} {A B : Ty Δ} → μ ⊢ A ∼ B → Set
IsInj⇒ (_! ⦃ Gᵍ = ★⇒★ ⦄ c) = ⊤
IsInj⇒ c = ⊥

IsInj∀ : ∀ {Δ} {μ} {A B : Ty Δ} → μ ⊢ A ∼ B → Set
IsInj∀ (_! ⦃ Gᵍ = ∀★ ⦄ c) = ⊤
IsInj∀ c = ⊥

baseInj : ∀ {ΔL ΔR} → Base → Term ΔL → Term ΔR → Set
baseInj ι ($ κ) (W ⟨ c ⟩) = IsInjBase ι c × W ≡ $ κ
baseInj ι Vl Vr = ⊥

injFun injAll : ∀ {Θ} → Term Θ → Set
injFun (W ⟨ c ⟩) = IsInj⇒ c
injFun V = ⊥
injAll (W ⟨ c ⟩) = IsInj∀ c
injAll V = ⊥

injOf : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ B → ∀ {Θ} → Term Θ → Set
injOf (⇒⊑★ p q) V = injFun V
injOf (∀⊑ Anv z p) V = injOf p V
injOf (∀⊑★ p) V = injAll V
injOf p V = ⊤

------------------------------------------------------------------------
-- The queries of the recursive predicate
------------------------------------------------------------------------

data Query : Set where
  -- the value relation
  q𝒱 : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Query
  -- a function against an injection at `★ → ★`
  qFun : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ ★ → Φ ⊢ B ⊑ ★
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Query
  -- a `∀` against an injection at `∀★`
  qAll : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} → dead Φ ⊢ A ⊑ ★
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Query
  -- the expression relation
  qℰ : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Query

-- a formula that uses the recursive predicate only later
Pre : Set₁
Pre = Setˢ (Query ∷ []) (cons Later ∅)

-- the recursive predicate one stage down
ask : Query → Pre
ask q = ▷ˢ (q ∈ zeroˢ)

Relˢ : World → Set₁
Relˢ w = Term (ΔL w) → Term (storeR w) → Pre

⊥ˢ ⊤ˢ : Pre
⊥ˢ = ⊥ ˢ
⊤ˢ = ⊤ ˢ

-- k stages down
▷ⁿ : ℕ → Pre → Pre
▷ⁿ zero P = P
▷ⁿ (suc k) P = ▷ˢ (▷ⁿ k P)

-- SIL's ∃ needs an inhabited domain; `Maybe A` always is
instance
  maybeInhabited : ∀ {A : Set} → Inhabited (Maybe A)
  maybeInhabited = record { elt = nothing }

∃ᴹ : ∀ {A : Set} → (A → Pre) → Pre
∃ᴹ {A} P = ∃ˢ {A = Maybe A} λ { nothing → ⊥ˢ ; (just a) → P a }

∀⊒ : (w : World) → (∀ {w′} → w′ ⊒ w → Pre) → Pre
∀⊒ w P = ∀ˢ λ (x : Σ World (_⊒ w)) → P (proj₂ x)

-- a property of the store preimages of a scope type
PreTy : ∀ {Θ Δ} → Θ ↪ᵗ Δ → Ty Δ → (Ty Θ → Pre) → Pre
PreTy ι T P = ∀ˢ λ T₀ → (T ≡ renameᵗ (toRenameᵗ ι) T₀) ˢ →ˢ P T₀

------------------------------------------------------------------------
-- The expression closure
------------------------------------------------------------------------

-- a left run may take n steps: the original's first disjunct, with the
-- stage n read off the index
runs-down : ∀ {Δ} {M : Term Δ} n → Runs M n → ∀ k → k ≤ n → Runs M k
runs-down n r zero z≤n = _ , [] , _ , none
runs-down (suc n) (_ , _ , _ , more {χ = χ} s ss) (suc k) (s≤s k≤n)
  with runs-down n (_ , _ , _ , ss) k k≤n
... | Δ′ , χs′ , N′ , ss′ = Δ′ , (χ ∷ χs′) , N′ , more s ss′

runsᵒ : ∀ {Δ} → Term Δ → Setᵒ
runsᵒ M = record { # = Runs M ; down = runs-down
                 ; tz = _ , [] , M , none }

-- two runs to values, with the number of counted steps
record Run (w : World) : Set where
  constructor run
  field
    k : ℕ
    {ΔL′ ΘR′} : TyCtx
    χsL : StoreChanges (ΔL w) ΔL′
    Vl : Term ΔL′
    χsR : StoreChanges (storeR w) ΘR′
    Vr : Term ΘR′

open Run

-- the world the two runs arrive in (as `Arrive` in proof.LR.Relation)
record Arrival {ΔL′ ΘR′} (w : World) (χsL : StoreChanges (ΔL w) ΔL′)
    (χsR : StoreChanges (storeR w) ΘR′) : Set where
  constructor arrival
  field
    {Δ′} : TyCtx
    {p′} : Prefix ΘR′ Δ′
    {ρ} : ΔR w ↪ᵗ Δ′
    st : Steps (World.pre w) χsR p′ ρ
    tags : TyVar ΔL′ → Tag ΔL′ Δ′
    ok : ∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
           ≡ renameTag (embedᶜˢ χsL) ρ (tag w X)

-- `𝒲 k e` is the value relation after k counted steps, at extension e
VRel : World → Set₁
VRel w = ℕ → ∀ {w′} → w′ ⊒ w → Relˢ w′

arrive : ∀ (w : World) (r : Run w) → VRel w → Pre
arrive w r 𝒲 = ∃ᴹ λ (a : Arrival w (χsL r) (χsR r)) →
  𝒲 (k r) (stepExt (χsL r) (χsR r) (Arrival.st a) (Arrival.tags a)
                     (Arrival.ok a)) (Vl r) (Vr r)

Done : Dir → ∀ {w} → Term (ΔL w) → Term (storeR w) → Run w → Set
Done ≺ Ml Mr r = (Ml —→^ k r [ χsL r ] Vl r) × (Mr —↠[ χsR r ] Vr r)
  × Value (Vl r) × Value (Vr r)
Done ≻ Ml Mr r = (Ml —↠[ χsL r ] Vl r) × (Mr —→^ k r [ χsR r ] Vr r)
  × Value (Vl r) × Value (Vr r)

ℰᵍ : Dir → (w : World) → VRel w → Relˢ w
ℰᵍ ≺ w 𝒲 Ml Mr =
  runsᵒ Ml ⁱ
  ⊎ˢ (Σ[ k ∈ ℕ ] Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (ΔL w) Δ′ ]
       (Ml —→^ k [ χs ] blame)) ˢ
  ⊎ˢ ∃ᴹ λ r → Done ≺ Ml Mr r ˢ ×ˢ arrive w r 𝒲
ℰᵍ ≻ w 𝒲 Ml Mr =
  runsᵒ Mr ⁱ
  ⊎ˢ (Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (ΔL w) Δ′ ]
       (Ml —↠[ χs ] blame)) ˢ
  ⊎ˢ ∃ᴹ λ r → Done ≻ Ml Mr r ˢ ×ˢ arrive w r 𝒲

------------------------------------------------------------------------
-- Peeling seals and wrappers
------------------------------------------------------------------------

peelSL : ∀ {ΘL ΘR Θ} → List (TyVar ΘL) → Desc ΘL ΘR
  → (Term ΘL → Term Θ → Pre) → Term ΘL → Term Θ → Pre
peelSL [] c P V V′ = P V V′
peelSL (X ∷ Xs) c P (V ↓ s) V′ = IsSeal X (repL Xs c) s ˢ ×ˢ peelSL Xs c P V V′
peelSL (X ∷ Xs) c P V V′ = ⊥ˢ

peelW : ∀ {ΘR Θ} → Θ ↪ᵗ ΘR → Wrap ΘR → Ty ΘR → (Term Θ → Pre)
  → Term Θ → Pre
peelW ι (rseal Y) R P (V ↓ s) = IsSealᴿ ι Y R s ˢ ×ˢ P V
peelW ι (rseal Y) R P V = ⊥ˢ
peelW ι (rtag Y) R P (V ⟨ c ⟩) = IsInjVarᴿ ι Y c ˢ ×ˢ P V
peelW ι (rtag Y) R P V = ⊥ˢ

peelSR : ∀ {ΘL ΘR Θ} → Θ ↪ᵗ ΘR → List (Wrap ΘR) → Desc ΘL ΘR
  → (Term ΘL → Term Θ → Pre) → Term ΘL → Term Θ → Pre
peelSR ι [] c P V V′ = P V V′
peelSR ι (W ∷ Ys) c P V V′ = peelW ι W (repR Ys c) (peelSR ι Ys c P V) V′

-- a code's layers, then its core by P
peelS : ∀ (w : World) → SDesc (ΔL w) (ΔR w)
  → (Desc (ΔL w) (ΔR w) → Relˢ w) → Relˢ w
peelS w (sdesc Xs Ys c) P = peelSL Xs c (peelSR (ιʷ w) Ys c (P c))

------------------------------------------------------------------------
-- The value relation, as formulas
------------------------------------------------------------------------

data Mode : Set where
  later guarded : Mode

modeOf : ∀ {ΔR} → Dir → List (Wrap ΔR) → Mode
modeOf ≻ [] = guarded
modeOf ≻ (W ∷ Ys) = later
modeOf ≺ Ys = later

-- the fuel bounds the code leaves read at one stage: a `below` leaf's
-- core is read under `envI`, whose leaves are entries, and only a
-- left-only clause adds a `guardS` leaf there, whose core `G` reads
-- entries only; so two reads suffice
Fuel : Set
Fuel = ℕ

fuel : Fuel
fuel = 2

mutual
  pre𝒱 : Fuel → Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  pre𝒱 f ≺ ★⊑★ w δ Vl Vr = star f ≺ w Vl Vr
  pre𝒱 f ≺ (ι⊑★ {ι = ι}) w δ Vl Vr = baseInj ι Vl Vr ˢ
  pre𝒱 f ≺ (⇒⊑★ p q) w δ Vl Vr = funStar f ≺ p q w δ Vl Vr
  pre𝒱 f ≺ {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr ˢ ×ˢ allOnly f ≺ p w δ Vl Vr
  pre𝒱 f ≺ (∀⊑★ p) w δ Vl Vr = allDeadStar f ≺ p w δ Vl Vr
  pre𝒱 f d ι⊑ι w δ Vl Vr = (Σ[ κ ∈ Const ] (Vl ≡ $ κ × Vr ≡ $ κ)) ˢ
  pre𝒱 f d (X⊑Y {X = X} x) w δ Vl Vr = leafRel f d w (leaf δ X) Vl Vr
  pre𝒱 f d (X⊑★ {X = X} x) w δ Vl Vr = leafRel f d w (leaf δ X) Vl Vr
  pre𝒱 f d (⇒⊑⇒ p q) w δ Vl Vr = funRel f d p q w δ Vl Vr
  pre𝒱 f d (∀⊑∀ p) w δ Vl Vr = allPair d p w δ Vl Vr
  pre𝒱 f d bot-elim w δ Vl Vr = ⊥ˢ
  pre𝒱 f d bot⊑★ w δ Vl Vr = ⊥ˢ
  pre𝒱 f ≻ {A′ = ★} p w δ Vl Vr = preG f p w δ Vl Vr
  pre𝒱 f d (∀⊑ Anv z p) w δ Vl Vr = allOnly f d p w δ Vl Vr

  -- `≻` into `★`: one stage down, or this stage on a smaller left term
  preG : Fuel → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  preG f ★⊑★ w δ Vl Vr = star f ≻ w Vl Vr
  preG f (ι⊑★ {ι = ι}) w δ Vl Vr = baseInj ι Vl Vr ˢ
  preG f (⇒⊑★ p q) w δ Vl Vr = ask (qFun ≻ p q w δ Vl Vr)
  preG f (X⊑★ {X = X} x) w δ Vl Vr = leafRel f ≻ w (leaf δ X) Vl Vr
  preG f {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr ˢ ×ˢ allOnlyG f p w δ Vl Vr
  preG f (∀⊑★ p) w δ Vl Vr = ask (qAll ≻ p w δ Vl Vr)
  preG f bot⊑★ w δ Vl Vr = ⊥ˢ
  preG f p w δ Vl Vr = ask (q𝒱 ≻ p w δ Vl Vr)

  -- `G` at the body of a left-only `∀` into `★`
  preGᵇ : Fuel → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} → Φ ⊢ A ⊑ ★
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  preGᵇ f (⇒⊑★ p q) w δ Vl Vr = ask (qFun ≻ p q w δ Vl Vr)
  preGᵇ f (∀⊑ Anv z p) w δ Vl Vr = injOf p Vr ˢ ×ˢ allOnlyG f p w δ Vl Vr
  preGᵇ f (∀⊑★ p) w δ Vl Vr = ask (qAll ≻ p w δ Vl Vr)
  preGᵇ f ★⊑★ w δ Vl Vr = ⊥ˢ
  preGᵇ f ι⊑★ w δ Vl Vr = ⊥ˢ
  preGᵇ f (X⊑★ x) w δ Vl Vr = ⊥ˢ
  preGᵇ f bot⊑★ w δ Vl Vr = ⊥ˢ

  leafRel : Fuel → Dir → (w : World) → Leaf (ΔL w) (ΔR w) → Relˢ w
  leafRel f d w (syn e) Vl Vr = entry f d w e Vl Vr
  leafRel (suc f) d w (below c) Vl Vr =
    peelS w c (λ { (desc p env envR) → pre𝒱 f d p w (envI env envR) })
      Vl Vr
  leafRel (suc f) d w (guardS c) Vl Vr =
    peelS w c (λ { (desc p env envR) → preG f p w (envI env envR) }) Vl Vr
  leafRel zero d w (below c) Vl Vr = ⊥ˢ
  leafRel zero d w (guardS c) Vl Vr = ⊥ˢ
  leafRel f d w (laterS c) Vl Vr =
    peelS w c (λ { (desc p env envR) V V′ →
                   ask (q𝒱 ≻ p w (envI env envR) V V′) }) Vl Vr
  leafRel f d w none Vl Vr = ⊤ˢ

  entry : Fuel → Dir → (w : World) → Entry (ΔL w) (ΔR w) → Relˢ w
  entry f d w (seals X Xs Ys c) (V ↓ s) Vr =
    IsSeal X (repL Xs c) s ˢ ×ˢ peelL f d w (modeOf d Ys) Xs Ys c V Vr
  entry f d w (seals X Xs Ys c) Vl Vr = ⊥ˢ

  peelL : Fuel → Dir → (w : World) → Mode → List (TyVar (ΔL w))
    → List (Wrap (ΔR w)) → Desc (ΔL w) (ΔR w) → Relˢ w
  peelL f d w g [] Ys c V Vr = peelR f d w g Ys c V Vr
  peelL f d w g (X ∷ Xs) Ys c (V ↓ s) Vr =
    IsSeal X (repL Xs c) s ˢ ×ˢ peelL f d w g Xs Ys c V Vr
  peelL f d w g (X ∷ Xs) Ys c V Vr = ⊥ˢ

  peelR : Fuel → Dir → (w : World) → Mode
    → List (Wrap (ΔR w)) → Desc (ΔL w) (ΔR w) → Relˢ w
  peelR f d w g [] c V V′ = contents f d w g c V V′
  peelR f d w g (W ∷ Ys) c V V′ =
    peelW (ιʷ w) W (repR Ys c) (peelR f d w g Ys c V) V′

  contents : Fuel → Dir → (w : World) → Mode → Desc (ΔL w) (ΔR w)
    → Relˢ w
  contents f d w later (desc p env envR) V V′ =
    ask (q𝒱 d p w (envI env envR) V V′)
  contents f d w guarded (desc p env envR) V V′ =
    preG f p w (envI env envR) V V′

  star : Fuel → Dir → (w : World) → Relˢ w
  star f d w (W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩) Vr = starGround f d w g W Vr
  star f d w Vl Vr = ⊥ˢ

  starGround : Fuel → Dir → (w : World) → ∀ {G} → Ground G → Relˢ w
  starGround f d w (＇ X) W Vr = tagRel f d w (tag w X) W Vr
  starGround f d w (‵ ι) W Vr = baseInj ι W Vr ˢ
  starGround f d w ★⇒★ W Vr =
    ask (qFun d (★⊑★ {Φ = []}) ★⊑★ w closedI W Vr)
  starGround f d w ∀★ W Vr =
    ask (qAll d (★⊑★ {Φ = dead []}) w closedI W Vr)

  tagRel : Fuel → Dir → (w : World) → Tag (ΔL w) (ΔR w) → Relˢ w
  tagRel f d w (just Y , e) W (Wr ⟨ c ⟩) =
    IsInjVarᴿ (ιʷ w) Y c ˢ ×ˢ entry f d w e W Wr
  tagRel f d w (just Y , e) W Vr = ⊥ˢ
  tagRel f d w (nothing , e) W Vr = entry f d w e W Vr

  funRel : Fuel → Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′}
    → Φ ⊢ A ⊑ A′ → Φ ⊢ B ⊑ B′
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  funRel f d {A′ = A′} p q w δ Vl Vr = ∀⊒ w λ {w′} e →
    ∀ˢ λ Wl → ∀ˢ λ Wr →
      (Value Wl × Value Wr) ˢ
      →ˢ pre𝒱 f d p w′ (δ ↑ᴵ e) Wl Wr
      →ˢ Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Wr ˢ
      →ˢ ℰᵍ d w′ (λ k {w″} e′ Ul Ur → ▷ⁿ k
                   (pre𝒱 f d q w″ ((δ ↑ᴵ e) ↑ᴵ e′) Ul Ur))
           (renameᵗᵐ (ρL e) Vl · Wl) (renameᵗᵐ (ρS e) Vr · Wr)

  funStar : Fuel → Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → Φ ⊢ A ⊑ ★ → Φ ⊢ B ⊑ ★
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  funStar f d p q w δ Vl (Wr ⟨ c ⟩) = IsInj⇒ c ˢ ×ˢ funRel f d p q w δ Vl Wr
  funStar f d p q w δ Vl Vr = ⊥ˢ

  -- both instantiate, at any well-formed code; the body is read through
  -- the recursive predicate after the counted instantiation (`ℰ⁺`)
  allPair : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → pair Φ ⊢ A ⊑ B
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  allPair d {A = A} {B = B} p w δ Vl Vr = ∀⊒ w λ {w′} e →
    ∀ˢ λ (c : SDesc (ΔL w′) (ΔR w′)) →
      WFS c ˢ
      →ˢ PreTy (ιʷ w′) (rightTyS c) λ T₀ →
         PreTy (keep (ιʷ w′)) (substᵗ (extsᵗ (δr (δ ↑ᴵ e))) B) λ B₀ →
         ℰᵍ d w′
           (ℰ⁺ λ {w″} e′ → q𝒱 d p w″
             (extPairI (leftTyS c) (rightTyS c) (below c) (δ ↑ᴵ e) ↑ᴵ e′))
           (renameᵗᵐ (ρL e) Vl
             ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS c ])
           (renameᵗᵐ (ρS e) Vr ⦂∀ B₀ [ T₀ ])

  -- only the left instantiates: counted in `≺` (`ℰ⁺`), not in `≻`,
  -- where the body is read at this stage
  allOnly : Fuel → Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → only Φ ⊢ A ⊑ B
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  allOnly f ≺ {A = A} p w δ Vl Vr = ∀⊒ w λ {w′} e →
    ∀ˢ λ (c : SDesc (ΔL w′) (ΔR w′)) →
      OnlyS c ˢ
      →ˢ ℰᵍ ≺ w′
           (ℰ⁺ λ {w″} e′ → q𝒱 ≺ p w″
             (extOnlyI (leftTyS c) (below c) (δ ↑ᴵ e) ↑ᴵ e′))
           (renameᵗᵐ (ρL e) Vl
             ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS c ])
           (renameᵗᵐ (ρS e) Vr)
  allOnly f ≻ {A = A} p w δ Vl Vr = ∀⊒ w λ {w′} e →
    ∀ˢ λ (c : SDesc (ΔL w′) (ΔR w′)) →
      OnlyS c ˢ
      →ˢ ℰᵍ ≻ w′
           (λ k {w″} e′ Ul Ur → ▷ⁿ k (pre𝒱 f ≻ p w″
             (extOnlyI (leftTyS c) (onlyLeaf≻ c) (δ ↑ᴵ e) ↑ᴵ e′) Ul Ur))
           (renameᵗᵐ (ρL e) Vl
             ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS c ])
           (renameᵗᵐ (ρS e) Vr)

  -- the same in `≻` into `★`, its body read by `G`
  allOnlyG : Fuel → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → only Φ ⊢ A ⊑ ★
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  allOnlyG f {A = A} p w δ Vl Vr = ∀⊒ w λ {w′} e →
    ∀ˢ λ (c : SDesc (ΔL w′) (ΔR w′)) →
      OnlyS c ˢ
      →ˢ ℰᵍ ≻ w′
           (λ k {w″} e′ Ul Ur → ▷ⁿ k (preGᵇ f p w″
             (extOnlyI (leftTyS c) (onlyLeaf≻ c) (δ ↑ᴵ e) ↑ᴵ e′) Ul Ur))
           (renameᵗᵐ (ρL e) Vl
             ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS c ])
           (renameᵗᵐ (ρS e) Vr)

  -- left `∀`, right `∀★` payload, dead variable: both instantiate
  allDead : Fuel → Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → dead Φ ⊢ A ⊑ ★
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  allDead f d {A = A} p w δ Vl Wr = ∀⊒ w λ {w′} e →
    ∀ˢ λ (c : SDesc (ΔL w′) (ΔR w′)) →
      WFS c ˢ
      →ˢ PreTy (ιʷ w′) (rightTyS c) λ T₀ →
         ℰᵍ d w′
           (λ k {w″} e′ Ul Ur → ▷ⁿ k (pre𝒱 f d p w″
             (extOnlyI (leftTyS c) none (δ ↑ᴵ e) ↑ᴵ e′) Ul Ur))
           (renameᵗᵐ (ρL e) Vl
             ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS c ])
           (renameᵗᵐ (ρS e) Wr ⦂∀ ★ [ T₀ ])

  allDeadStar : Fuel → Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → dead Φ ⊢ A ⊑ ★
    → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Relˢ w
  allDeadStar f d p w δ Vl (Wr ⟨ c ⟩) =
    IsInj∀ c ˢ ×ˢ allDead f d p w δ Vl Wr
  allDeadStar f d p w δ Vl Vr = ⊥ˢ

  -- the value relation of a body after a counted step: through the
  -- recursive predicate, at least one stage down
  ℰ⁺ : ∀ {w : World}
    → (∀ {w′} → w′ ⊒ w → Term (ΔL w′) → Term (storeR w′) → Query)
    → VRel w
  ℰ⁺ Q zero e Vl Vr = ⊥ˢ
  ℰ⁺ Q (suc k) e Vl Vr = ▷ⁿ k (ask (Q e Vl Vr))

------------------------------------------------------------------------
-- The relations
------------------------------------------------------------------------

body : Query → Pre
body (q𝒱 d p w δ Vl Vr) = pre𝒱 fuel d p w δ Vl Vr
body (qFun d p q w δ Vl Vr) = funStar fuel d p q w δ Vl Vr
body (qAll d p w δ Vl Vr) = allDeadStar fuel d p w δ Vl Vr
body (qℰ d p w δ Ml Mr) =
  ℰᵍ d w (λ k {w′} e Vl Vr → ▷ⁿ k (pre𝒱 fuel d p w′ (δ ↑ᴵ e) Vl Vr)) Ml Mr

𝒱 : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′
  → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Term (ΔL w) → Term (storeR w) → Setᵒ
𝒱 d p w δ Vl Vr = μᵒ body (q𝒱 d p w δ Vl Vr)

ℰ : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′
  → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Term (ΔL w) → Term (storeR w) → Setᵒ
ℰ d p w δ Ml Mr = μᵒ body (qℰ d p w δ Ml Mr)
