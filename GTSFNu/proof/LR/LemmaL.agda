module proof.LR.LemmaL where

-- File Charter:
--   * Lemma L of option Q (notes/step2-q-check.md, "How the cast lemma
--     produces the clause: lemma L"): after the right's `ν̅` has
--     allocated β₁ := ★ and run `Vr •` to a value P, the left value is
--     related to P at a derivation whose right variable Y, read as β₁,
--     is linked to the left binder that was paired with the right's
--     binder.
--   * `Path p`: where the right binder's partner sits in p, under
--     left-only and linked binders only; `linkAt π` is p with that
--     partner linked to the new `rvar` Y (rule `∀⊑ᴸ`).  At `here` the
--     body is the pair body read under `link zero (rvar Φ)`, the same
--     derivation up to the identity renaming (`pair≅link`).
--   * `Run w st st₂`: the right's allocation of β₁ from a world w (which
--     may reserve names) and its run, arriving at Gw; `Fut e`: for a
--     future G′ of Gw, the replay world R₀ of G′ over w's store and the
--     prefixes of β₁'s store (P₁) and the run's arrival store (room).
--   * L at `here` (`L-here`): at a clause of the link clause (a future
--     G′ of the run's arrival, a new left name linked to β₁) the
--     hypothesis's pair clause is read at the replay world over the
--     cast's store, the new pair being (the new left name, β₁ taken
--     from the reservation, `takeAny`) at the clause's link entry; its
--     tag is the goal's; the right re-runs `Vr •` to P and the arrival
--     releases into G′ (`ℰ-replay≺ᵛ`, `ℰ-replay≻ᵛ`); the worlds are
--     identified by `ℰ-world`; the bodies' interpretations by `𝒱-ren`.
--     The left never steps.  In `≻` the hypothesis is read K stages up
--     (`LStage`), K the length of the right's run.
--   * L below a left-only or linked binder (`Pre`): the goal's clause
--     at G′ is the hypothesis's clause (`allOnly`, `allLink`) at R₀ with
--     the same entry and tag; the left runs there while the right value
--     stays (`ℰ-swap≺`, `ℰ-swap≻`, `ℰ-swapL`); the left's arrival is
--     again a replay world over w's store, where L holds below by
--     induction (the right's run replayed from reserved names,
--     `replaySteps`), and that run's arrival releases into the goal's
--     arrival (`rel`, `𝒱-mono`).  The stages: as `L-here`'s, unchanged
--     by the left's run (≺ reads the left's stage, ≻ the right's).
--   * `L`: by induction on the path.
--   * Also here: `ℰ-world`, `takeAny`.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Nat using (_+_; _≤_; _≤′_; suc; zero; ℕ; ≤′-refl)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (inj₁; inj₂)
import Data.List as L
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; cong₂;
  refl; subst; sym; trans; subst₂)
open import Types
open import TyStore using (TyStore)
open import Consistency using (_↪ᵗ_; _∘↪_; id↪ᵗ; toRenameᵗ; toRenameᵗ-∘; wk↪ᵗ)
open import CastTerms using (Term; Value; _•; renameᵗᵐ)
open import Reduction using (StoreChanges; []; _∷_; bind; ↠-refl)
open import proof.Reduction.Determinism using (det-value-run; det-value-↠;
  value-run-stops)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗ-pointwise-id;
  renameᵗᵐ-preserves-Value; toRename-id-eq)
open import Data.Vec as Vec using (_∷_; lookup)
open import Data.Nat.Properties using (+-monoʳ-≤; 1+n≰n)
open import proof.LR.Precision
open import proof.LR.StoreSteps using (Prefix; Steps; done; more; ιᴾ; Grows-id;
  ∘↪-idʳ; map-renameTy-∘; pid; pres; consumeᴾ; Step1; take)
open import proof.LR.Steps using (_—→^_[_]_; embedᶜˢ; none)
open import proof.LR.Relation
open import proof.LR.InterpProps using (ℰᵍ-map; ℰᵍ-≡)
open import proof.LR.Monotone using (𝒱-mono)
open import proof.LR.Replay using (Prefix-unique; grows-unique; replaySteps;
  OkL; release-coh; releaseArr; releaseExt; replay-⊒; replayArr; replayExt;
  replayPre; replayW; ℰ-replay≺ᵛ; ℰ-replay≻ᵛ; Prefix-≤)
open import proof.LR.PrecisionSubst using (CRen; renᵖ; ρl; ρr; ren↔; renOnly;
  renRv)
open import proof.LR.Iff using (from; to)
open import proof.LR.SubstLemma using (RenI; RenI-↑; rleaf; rr≡; 𝒱-ren)
open import proof.LR.CastLemma using (𝒱→only; arrE; arrW; only→𝒱; 𝒱-at)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses

-- an allocation at a store with room: it takes the reserved variable
takeAny : ∀ {Θ Δ} {A : Ty Θ} (p : Prefix Θ Δ) (q : Prefix (suc Θ) Δ)
  → Step1 p (bind A) q id↪ᵗ
takeAny pid q = ⊥-elim (1+n≰n (Prefix-≤ q))
takeAny (pres p) q with Prefix-unique (consumeᴾ p) q
takeAny (pres p) .(consumeᴾ p) | refl = take

------------------------------------------------------------------------
-- Paths to the right binder's partner, and the linked derivation
------------------------------------------------------------------------

-- the right binder of p's right type `∀ B is paired with a left binder
-- below left-only and linked binders only
data Path : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ `∀ B → Set where
  here : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} {q : pair Φ ⊢ A ⊑ B}
    → NonVar A → zero ∈ᵗ A → Path (∀⊑∀ q)
  under-only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} {a : NonVar A}
      {z : zero ∈ᵗ A} {q : only Φ ⊢ A ⊑ `∀ B}
    → Path q → Path (∀⊑ a z q)
  under-link : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B Y} {y : Φ ∋ Y rv}
      {a : NonVar A} {z : zero ∈ᵗ A} {q : link Y Φ ⊢ A ⊑ `∀ B}
    → Path q → Path (∀⊑ᴸ y a z q)

-- the pair body read with its left variable linked to the new `rvar`
pair≅link : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → CRen (pair Φ) (link zero (rvar Φ))
ρl pair≅link X = X
ρr pair≅link Y = Y
ren↔ pair≅link ↔-here = ↔-link-here
ren↔ pair≅link (↔-pair x) = ↔-link (↔-rvar x)
renOnly pair≅link (only-pair o) = only-link (only-rvar o)
renRv pair≅link (rv-pair y) = rv-link (rv-rvar y)

-- the new `rvar` moved below a left-only binder
rvar≅only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → CRen (rvar (only Φ)) (only (rvar Φ))
ρl rvar≅only X = X
ρr rvar≅only Y = Y
ren↔ rvar≅only (↔-rvar (↔-only x)) = ↔-only (↔-rvar x)
renOnly rvar≅only (only-rvar only-here) = only-here
renOnly rvar≅only (only-rvar (only-only o)) = only-only (only-rvar o)
renRv rvar≅only rv-here = rv-only rv-here
renRv rvar≅only (rv-rvar (rv-only y)) = rv-only (rv-rvar y)

-- and below a linked binder, whose link moves up by one
rvar≅link : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
  → CRen (rvar (link Y Φ)) (link (suc Y) (rvar Φ))
ρl rvar≅link X = X
ρr rvar≅link Y = Y
ren↔ rvar≅link (↔-rvar ↔-link-here) = ↔-link-here
ren↔ rvar≅link (↔-rvar (↔-link x)) = ↔-link (↔-rvar x)
renOnly rvar≅link (only-rvar (only-link o)) = only-link (only-rvar o)
renRv rvar≅link rv-here = rv-link rv-here
renRv rvar≅link (rv-rvar (rv-link y)) = rv-link (rv-rvar y)

-- a derivation along an identity renaming
idᵖ : ∀ {Δ Δ′} {Ψ Ψ′ : Corr Δ Δ′} (R : CRen Ψ Ψ′)
  → (∀ X → ρl R X ≡ X) → (∀ Y → ρr R Y ≡ Y)
  → ∀ {A B} → Ψ ⊢ A ⊑ B → Ψ′ ⊢ A ⊑ B
idᵖ R hl hr {A} {B} p =
  subst₂ (λ A′ B′ → _ ⊢ A′ ⊑ B′) (renameᵗ-pointwise-id (ρl R) A hl)
    (renameᵗ-pointwise-id (ρr R) B hr) (renᵖ R p)

-- the pair body, linked
linkBody : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
  → pair Φ ⊢ A ⊑ B → link zero (rvar Φ) ⊢ A ⊑ B
linkBody = idᵖ pair≅link (λ X → refl) (λ Y → refl)

-- p with the right binder's partner linked to the new `rvar`
linkAt : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} {p : Φ ⊢ A ⊑ `∀ B}
  → Path p → rvar Φ ⊢ A ⊑ B
linkAt (here {q = q} a z) = ∀⊑ᴸ rv-here a z (linkBody q)
linkAt (under-only {a = a} {z} π) =
  ∀⊑ a z (idᵖ rvar≅only (λ X → refl) (λ Y → refl) (linkAt π))
linkAt (under-link {y = y} {a} {z} π) =
  ∀⊑ᴸ (rv-rvar y) a z (idᵖ rvar≅link (λ X → refl) (λ Y → refl) (linkAt π))

-- the stage at which L reads the hypothesis: in `≻` the right's K
-- steps are counted once more by the replay
LStage : Dir → ℕ → ℕ → ℕ
LStage ≺ n K = n
LStage ≻ n K = K + n

-- a variable type's variable
varInj : ∀ {Δ} {X Y : TyVar Δ} → _≡_ {A = Ty Δ} (＇ X) (＇ Y) → X ≡ Y
varInj refl = refl

------------------------------------------------------------------------
-- From case 6: worlds that differ in equal tags and in their prefixes,
-- the reserved name, the pair clause, pair entries from left-only ones
------------------------------------------------------------------------

-- the relation does not see how equal tags are computed, nor which
-- prefix (prefixes are unique)
ℰ-world : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    {ΘL ΘR Θ} {t₁ t₂ : TyVar ΘL → Entry ΘL ΘR} {p₁ p₂ : Prefix Θ ΘR}
    {Σ : TyStore Θ}
  → (∀ X → t₁ X ≡ t₂ X)
  → ∀ {δ : Interp Δ Δ′ ΘL ΘR} {Ml Mr}
  → ℰ d n q (mkWorld ΘL ΘR t₁ Θ p₁ Σ) δ Ml Mr
  → ℰ d n q (mkWorld ΘL ΘR t₂ Θ p₂ Σ) δ Ml Mr
ℰ-world d n q {p₁ = p₁} {p₂} teq r with Prefix-unique p₁ p₂
ℰ-world ≺ n q {p₁ = p₁} {.p₁} teq (inj₁ x) | refl = inj₁ x
ℰ-world ≺ n q {p₁ = p₁} {.p₁} teq (inj₂ (inj₁ x)) | refl = inj₂ (inj₁ x)
ℰ-world ≺ n q {p₁ = p₁} {.p₁} teq
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags , ok , a)))
    | refl =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags ,
    (λ X → trans (ok X) (cong (renE _ ρ) (teq X))) , a))
ℰ-world ≻ n q {p₁ = p₁} {.p₁} teq (inj₁ x) | refl = inj₁ x
ℰ-world ≻ n q {p₁ = p₁} {.p₁} teq (inj₂ (inj₁ x)) | refl = inj₂ (inj₁ x)
ℰ-world ≻ n q {p₁ = p₁} {.p₁} teq
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags , ok , a)))
    | refl =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags ,
    (λ X → trans (ok X) (cong (renE _ ρ) (teq X))) , a))

------------------------------------------------------------------------
-- The statement's parts
------------------------------------------------------------------------

-- the right reads one more variable, the newest, as T
extRI : ∀ {Δ Δ′ ΘL ΘR} → Ty ΘR → Interp Δ Δ′ ΘL ΘR
  → Interp Δ (suc Δ′) ΘL ΘR
extRI T (interp es Bs) = interp es (T ∷ Bs)

stage≤ : ∀ d {m n} K → m ≤ n → LStage d m K ≤ LStage d n K
stage≤ ≺ K le = le
stage≤ ≻ K le = +-monoʳ-≤ K le

------------------------------------------------------------------------
-- The right's run, and the replay worlds of its arrival's futures
------------------------------------------------------------------------

-- From a world w (any prefix), the right allocates β₁ := ★ (st), then
-- runs `Vr •` to P (st₂), arriving at Gw, where β₁ is the store name
-- `ρS e₂ zero`.
module Run (w : World)
    {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁ : ΔR w ↪ᵗ Δ₁}
    (st : Steps (pre w) (bind ★ ∷ []) p₁ ρ₁)
    {Θ₂} {χs : StoreChanges (suc (storeR w)) Θ₂}
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂ : Δ₁ ↪ᵗ Δ₂}
    (st₂ : Steps p₁ χs p₂ ρ₂)
  where

  w₁ : World
  w₁ = arrW w st

  e₁ : w₁ ⊒ w
  e₁ = arrE w st

  Gw : World
  Gw = arrW w₁ st₂

  e₂ : Gw ⊒ w₁
  e₂ = arrE w₁ st₂

  EG : Gw ⊒ w
  EG = ⊒-trans e₂ e₁

  -- β₁ in Gw's scope
  β₁ : TyVar (ΔR Gw)
  β₁ = toRenameᵗ (ιʷ Gw) (toRenameᵗ (ρS e₂) zero)

  -- an interpretation at w, moved to Gw, with the new `rvar` read as β₁
  δG : ∀ {Δ Δ′} → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Interp Δ (suc Δ′) (ΔL Gw) (ΔR Gw)
  δG δ = extRI (＇ β₁) (δ ↑ᴵ EG)

  -- a future G′ of Gw, and its replay world over w's store
  module Fut {G′} (e : G′ ⊒ Gw) where

    E : G′ ⊒ w
    E = ⊒-trans e EG

    P₀ : Prefix (storeR w) (ΔR G′)
    P₀ = replayPre E

    R₀ : World
    R₀ = replayW G′ P₀ (ΣR w)

    E₀ : R₀ ⊒ w
    E₀ = replay-⊒ E

    -- the allocation's store in G′'s scope; β₁ is its newest name
    P₁ : Prefix (suc (storeR w)) (ΔR G′)
    P₁ = replayPre (⊒-trans e e₂)

    -- the run's arrival store in G′'s scope
    room : Prefix Θ₂ (ΔR G′)
    room = replayPre e

    β : TyVar (ΔR G′)
    β = toRenameᵗ (ιᴾ P₁) zero

    β≡ : β ≡ toRenameᵗ (ρR e) β₁
    β≡ =
      trans (sym (grows-unique p₁ P₁ (grows (⊒-trans e e₂)) zero))
        (trans (coh (⊒-trans e e₂) zero)
          (trans (cong (toRenameᵗ (ιʷ G′)) (toRenameᵗ-∘ (ρS e) (ρS e₂) zero))
            (sym (coh e (toRenameᵗ (ρS e₂) zero)))))

    -- the replay world has G′'s tags
    tagsEq : ∀ t X → newTags R₀ id↪ᵗ t X ≡ newTags G′ id↪ᵗ t X
    tagsEq t zero = refl
    tagsEq t (suc X) = refl

    ρE : ρL E₀ ≡ ρL e
    ρE = trans (cong (ρL e ∘↪_) (∘↪-idʳ id↪ᵗ)) (∘↪-idʳ (ρL e))

------------------------------------------------------------------------
-- Lemma L at `here`
------------------------------------------------------------------------

module Here {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (q : pair Φ ⊢ A ⊑ B)
    (a : NonVar A) (z : zero ∈ᵗ A) (w : World)
    {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁ : ΔR w ↪ᵗ Δ₁}
    (st : Steps (pre w) (bind ★ ∷ []) p₁ ρ₁)
    {Θ₂} {χs : StoreChanges (suc (storeR w)) Θ₂}
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂ : Δ₁ ↪ᵗ Δ₂}
    (st₂ : Steps p₁ χs p₂ ρ₂)
  where

  open Run w st st₂

  -- a clause of the goal's link clause: a future G′ of Gw, the new left
  -- name linked to β₁ at the entry of nl
  module AtClause (d : Dir) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {G′} (e : G′ ⊒ Gw) (nl : NewLink G′ (δr (δG δ ↑ᴵ e) zero)) where

    open Fut e public

    β≡ᴸ : β ≡ βᴸ nl
    β≡ᴸ = trans β≡ (varInj (isName nl))

    -- the hypothesis's new pair: the new left name, and β₁ taken from
    -- the reservation, at the link entry
    np : NewPair R₀
    np = newPair ★ P₁ id↪ᵗ (takeAny P₀ P₁) (Aᴼ no) (Dᴼ no) (Dᴼ-ok no)
      where no = newᴸ nl

    δS : Interp (suc Δ) (suc Δ′) (suc (ΔL G′)) (ΔR G′)
    δS = extPairI (entryᴺ np) (＇ βᴺ np) ((δ ↑ᴵ E₀) ↑ᴾ np)

    δT : Interp (suc Δ) (suc Δ′) (suc (ΔL G′)) (ΔR G′)
    δT = extOnlyI (entryᴸ nl)
      (renI wk↪ᵗ id↪ᵗ (δG δ ↑ᴵ e))

    -- the bodies' interpretations agree along `pair≅link`
    ren : RenI (pair≅link {Φ = Φ}) δS δT
    rr≡ ren zero =
      cong ＇_ (trans β≡ (sym (toRename-id-eq (toRenameᵗ (ρR e) β₁))))
    rr≡ ren (suc Y) =
      cong (λ Bs → lookup (Vec.map (renameᵗ (toRenameᵗ id↪ᵗ)) Bs) Y)
        (sym (map-renameTy-∘ (ρR e) (ρR EG) (rights δ)))
    rleaf ren zero =
      cong (λ b → sealᴸ zero (Aᴺ np) (sealᴿ (Dᴺ np) b ★)) β≡ᴸ
    rleaf ren (suc X) =
      cong (λ δ₀ → leaf (renI wk↪ᵗ id↪ᵗ δ₀) X)
        (sym (renI-∘ (ρL e) (ρL EG) (ρR e) (ρR EG) δ))

  -- L at `here`
  L-here : ∀ d n {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl : Term (ΔL w)}
      {Vr : Term (storeR w)} {K} {P : Term Θ₂}
    → (Vr •) —→^ K [ χs ] P → Value P
    → 𝒱 d (LStage d n K) (∀⊑∀ q) w δ Vl Vr
    → 𝒱 d n (linkAt (here {q = q} a z)) Gw (δG δ) Vl P
  L-here d n {δ} {Vl} {Vr} {K} {P} run vP hyp =
    from (link⇔ d n a z (linkBody q) Gw) clause
    where
    clause : Link d n zero (linkBody q) Gw (δG δ) Vl P
    clause {G′} e {n′} le nl = t , goal
      where
      open AtClause d {δ} e nl

      s : ℕ
      s = LStage d n′ K

      hypC = to (pair⇔ d _ q w) hyp E₀ (stage≤ d K le) np

      t : Entry (suc (ΔL G′)) (ΔR G′)
      t = proj₁ hypC

      W₂ : World
      W₂ = pairW R₀ np t

      inner : ℰ d s q W₂ δS (renameᵗᵐ (ρL e) Vl •) (Vr •)
      inner =
        ℰᵍ-≡ {d = d} {n = s} {w = W₂}
          (cong (λ π → renameᵗᵐ π Vl •) ρE) (cong _• (renameᵗᵐ-id Vr))
          (proj₂ hypC)

      -- the replay world of the goal's clause world over w₁'s store
      atReplay : ℰ d s q (replayW (leftW G′ t) P₁ (ΣR w₁)) δS
        (renameᵗᵐ (ρL e) Vl •) (Vr •)
      atReplay = ℰ-world d s q (tagsEq t) inner

      replayed : ℰ d n′ q (leftW G′ t) δS (renameᵗᵐ (ρL e) Vl •)
        (renameᵗᵐ (ρS e) P)
      replayed = replay d atReplay
        where
        replay : ∀ d → ℰ d (LStage d n′ K) q
            (replayW (leftW G′ t) P₁ (ΣR w₁)) δS (renameᵗᵐ (ρL e) Vl •)
            (Vr •)
          → ℰ d n′ q (leftW G′ t) δS (renameᵗᵐ (ρL e) Vl •)
              (renameᵗᵐ (ρS e) P)
        replay ≺ r =
          ℰ-replay≺ᵛ P₁ (replayPre e) (ρS e) q (release-coh e (replayPre e))
            (ΣR⊒ e) run vP r
        replay ≻ r =
          ℰ-replay≻ᵛ P₁ (replayPre e) (ρS e) q (release-coh e (replayPre e))
            (ΣR⊒ e) run vP r

      conv : ∀ {m} w″ (e′ : w″ ⊒ leftW G′ t) {V V′}
        → 𝒱 d m q w″ (δS ↑ᴵ e′) V V′
        → 𝒱 d m (linkBody q) w″ (δT ↑ᴵ e′) V V′
      conv {m} w″ e′ r =
        𝒱-at d m (renameᵗ-pointwise-id (λ X → X) A (λ X → refl))
          (renameᵗ-pointwise-id (λ Y → Y) B (λ Y → refl))
          (renᵖ pair≅link q) (linkBody q) w″
          (to (𝒱-ren d m (pair≅link {Φ = Φ}) q w″ (RenI-↑ ren e′)) r)

      goal : ℰᵍ d n′ (leftW G′ t)
        (λ {m} le′ w″ e′ → 𝒱 d m (linkBody q) w″ (δT ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) P)
      goal =
        ℰᵍ-map d n′ (leftW G′ t)
          (λ le′ w″ e′ V V′ r →
            (conv w″ e′ r))
          replayed

------------------------------------------------------------------------
-- The left runs while the right stays a value
------------------------------------------------------------------------

-- Related at the replay world over Θ against the value Vr, then at the
-- later world w′ against the value Vr′, given that the arrival's values
-- move across (`mv`).  The right never steps; in `≻` the stage drops by
-- K (`ℰ-swap≻`).  Example: the left `(Λ N) •` steps to N against the
-- right `Vr`; the arrival relates N's value to Vr at the replay
-- arrival and, by mv, to Vr′ at w′'s.
private
  +suc≰0 : ∀ K {n} → K + suc n ≤ zero → ⊥
  +suc≰0 zero ()
  +suc≰0 (suc K) ()

ℰ-swap≺ : ∀ (w′ : World) {Θ} (p₀ : Prefix Θ (ΔR w′)) {Σ₀ : TyStore Θ} {n}
    {VR : VRel n (replayW w′ p₀ Σ₀)} {VR′ : VRel n w′}
    {Ml : Term (ΔL w′)} {Vr : Term Θ} {Vr′ : Term (storeR w′)}
  → Value Vr → Value Vr′
  → (∀ {ΔL′} {χsL : StoreChanges (ΔL w′) ΔL′} {tags}
       (ok : OkL w′ χsL tags) {m} (le : m ≤′ n) Vl
     → VR le (replayArr w′ p₀ tags Σ₀)
         (replayExt {w′ = w′} {p₀ = p₀} {room = p₀} {χsL = χsL} {[]}
           {Σ₀} (done refl) {tags} ok) Vl Vr
     → VR′ le (releaseArr w′ tags)
         (releaseExt {w′ = w′} {χsL = χsL} {tags = tags} ok) Vl Vr′)
  → ℰᵍ ≺ n (replayW w′ p₀ Σ₀) VR Ml Vr → ℰᵍ ≺ n w′ VR′ Ml Vr′
ℰ-swap≺ w′ p₀ v v′ mv (inj₁ ru) = inj₁ ru
ℰ-swap≺ w′ p₀ v v′ mv (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰ-swap≺ w′ p₀ v v′ mv
    (inj₂ (inj₂ (k , m , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr₁ ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , st , tags , ok , rel)))
  with det-value-↠ none v sr vr
ℰ-swap≺ w′ p₀ v v′ mv
    (inj₂ (inj₂ (k , m , le , ΔL′ , χsL , Vl , _ , _ , _ ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , done refl , tags , ok , rel)))
  | refl =
  inj₂ (inj₂ (k , m , le , ΔL′ , χsL , Vl , _ , [] , _ ,
    eq , sl , ↠-refl , vl , v′ , _ , _ , id↪ᵗ , done refl , tags , ok ,
    mv {χsL = χsL} {tags} ok le Vl rel))

ℰ-swap≻ : ∀ (w′ : World) {Θ} (p₀ : Prefix Θ (ΔR w′)) {Σ₀ : TyStore Θ} K
    {n} {VR : VRel (K + n) (replayW w′ p₀ Σ₀)} {VR′ : VRel n w′}
    {Ml : Term (ΔL w′)} {Vr : Term Θ} {Vr′ : Term (storeR w′)}
  → Value Vr → Value Vr′
  → (∀ {ΔL′} {χsL : StoreChanges (ΔL w′) ΔL′} {tags}
       (ok : OkL w′ χsL tags) (le : K + n ≤′ K + n) Vl
     → VR le (replayArr w′ p₀ tags Σ₀)
         (replayExt {w′ = w′} {p₀ = p₀} {room = p₀} {χsL = χsL} {[]}
           {Σ₀} (done refl) {tags} ok) Vl Vr
     → VR′ ≤′-refl (releaseArr w′ tags)
         (releaseExt {w′ = w′} {χsL = χsL} {tags = tags} ok) Vl Vr′)
  → ℰᵍ ≻ (K + n) (replayW w′ p₀ Σ₀) VR Ml Vr → ℰᵍ ≻ n w′ VR′ Ml Vr′
ℰ-swap≻ w′ p₀ K {zero} v v′ mv h = inj₁ (_ , [] , _ , none)
ℰ-swap≻ w′ p₀ K {suc n} v v′ mv (inj₁ (Δ″ , χs , N , ss)) =
  ⊥-elim (+suc≰0 K (value-run-stops none v ss))
ℰ-swap≻ w′ p₀ K {suc n} v v′ mv (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰ-swap≻ w′ p₀ K {suc n} v v′ mv
    (inj₂ (inj₂ (k , m , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr₁ ,
      eq , sl , sr , vl , vr , Δ′ , p′ , ρ , st , tags , ok , rel)))
  with det-value-run none v sr vr
ℰ-swap≻ w′ p₀ K {suc n} v v′ mv
    (inj₂ (inj₂ (.zero , .(K + suc n) , le , ΔL′ , χsL , Vl , _ , _ , _ ,
      refl , sl , sr , vl , vr , Δ′ , p′ , ρ , done refl , tags , ok ,
      rel)))
  | refl , refl =
  inj₂ (inj₂ (zero , suc n , ≤′-refl , ΔL′ , χsL , Vl , _ , [] , _ ,
    refl , sl , none , vl , v′ , _ , _ , id↪ᵗ , done refl , tags , ok ,
    mv {χsL = χsL} {tags} ok le Vl rel))

-- both, at L's stages
ℰ-swapL : ∀ d K (w′ : World) {Θ} (p₀ : Prefix Θ (ΔR w′))
    {Σ₀ : TyStore Θ} {n} {VR : VRel (LStage d n K) (replayW w′ p₀ Σ₀)}
    {VR′ : VRel n w′} {Ml : Term (ΔL w′)} {Vr : Term Θ}
    {Vr′ : Term (storeR w′)}
  → Value Vr → Value Vr′
  → (∀ {ΔL′} {χsL : StoreChanges (ΔL w′) ΔL′} {tags}
       (ok : OkL w′ χsL tags) {m} (le : m ≤′ n)
       (le₁ : LStage d m K ≤′ LStage d n K) Vl
     → VR le₁ (replayArr w′ p₀ tags Σ₀)
         (replayExt {w′ = w′} {p₀ = p₀} {room = p₀} {χsL = χsL} {[]}
           {Σ₀} (done refl) {tags} ok) Vl Vr
     → VR′ le (releaseArr w′ tags)
         (releaseExt {w′ = w′} {χsL = χsL} {tags = tags} ok) Vl Vr′)
  → ℰᵍ d (LStage d n K) (replayW w′ p₀ Σ₀) VR Ml Vr → ℰᵍ d n w′ VR′ Ml Vr′
ℰ-swapL ≺ K w′ p₀ {VR = VR} {VR′} v v′ mv =
  ℰ-swap≺ w′ p₀ {VR = VR} {VR′} v v′
    (λ {ΔL′} {χsL} {tags} ok le Vl r →
      mv {χsL = χsL} {tags} ok le le Vl r)
ℰ-swapL ≻ K w′ p₀ {VR = VR} {VR′} v v′ mv =
  ℰ-swap≻ w′ p₀ K {VR = VR} {VR′} v v′
    (λ {ΔL′} {χsL} {tags} ok le Vl r →
      mv {χsL = χsL} {tags} ok ≤′-refl le Vl r)

------------------------------------------------------------------------
-- Lemma L below a left-only or linked binder
------------------------------------------------------------------------

private
  idI : ∀ {Δ Δ′ ΘL ΘR} (δ : Interp Δ Δ′ ΘL ΘR)
    → renI id↪ᵗ id↪ᵗ (renI (id↪ᵗ ∘↪ id↪ᵗ) (id↪ᵗ ∘↪ id↪ᵗ) δ) ≡ δ
  idI δ =
    trans (renI-id _)
      (trans (cong₂ (λ a b → renI a b δ) (∘↪-idʳ id↪ᵗ) (∘↪-idʳ id↪ᵗ))
        (renI-id δ))

-- The step of L below a binder that is left-only or linked in p and
-- whose variable is left-only (`only`) or linked (`link`) in the body Ψ:
-- the goal's clause at G′ (a future of the run's arrival Gw) with the
-- new left name's entry l is the hypothesis's clause at the replay world
-- R₀ of G′ over w's store, with the same entry; its tag t is the goal's.
-- The left runs there, the right `Vr` stays; at the left's arrival
-- (still a replay world, Ra) L holds below (`ih`, the right re-running
-- `Vr •` from w's store), at its run's arrival, which releases into the
-- goal's arrival Aw (`rel`).  R : rvar Ψ ⇒ Ψ″ moves the new `rvar` below
-- the binder (`rvar≅only`, `rvar≅link`).
module Pre (d : Dir) {Δ Δ′} {Ψ : Corr (suc Δ) Δ′}
    {Ψ″ : Corr (suc Δ) (suc Δ′)} {A B} {q : Ψ ⊢ A ⊑ `∀ B} (π : Path q)
    (R : CRen (rvar Ψ) Ψ″) (hl : ∀ X → ρl R X ≡ X) (hr : ∀ Y → ρr R Y ≡ Y)
    (w : World) {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁}
    {ρ₁ : ΔR w ↪ᵗ Δ₁} (st : Steps (pre w) (bind ★ ∷ []) p₁ ρ₁)
    {Θ₂} {χs : StoreChanges (suc (storeR w)) Θ₂}
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂ : Δ₁ ↪ᵗ Δ₂}
    (st₂ : Steps p₁ χs p₂ ρ₂)
    {Vr : Term (storeR w)} {K} {P : Term Θ₂} (vr : Value Vr) (vP : Value P)
    (ih : ∀ m ΔL′ ΔR′ (tg : TyVar ΔL′ → Entry ΔL′ ΔR′)
        (pr : Prefix (storeR w) ΔR′) (Σ′ : TyStore (storeR w))
        {Δ₁′} {p₁′ : Prefix (suc (storeR w)) Δ₁′} {ρ₁′ : ΔR′ ↪ᵗ Δ₁′}
        (st′ : Steps pr (bind ★ ∷ []) p₁′ ρ₁′)
        {Δ₂′} {p₂′ : Prefix Θ₂ Δ₂′} {ρ₂′ : Δ₁′ ↪ᵗ Δ₂′}
        (st₂′ : Steps p₁′ χs p₂′ ρ₂′)
        {δ′ : Interp (suc Δ) Δ′ ΔL′ ΔR′} {Vl′ : Term ΔL′}
      → 𝒱 d (LStage d m K) q (mkWorld ΔL′ ΔR′ tg (storeR w) pr Σ′) δ′
          Vl′ Vr
      → 𝒱 d m (linkAt π)
          (Run.Gw (mkWorld ΔL′ ΔR′ tg (storeR w) pr Σ′) st′ st₂′)
          (Run.δG (mkWorld ΔL′ ΔR′ tg (storeR w) pr Σ′) st′ st₂′ δ′)
          Vl′ P)
  where

  open Run w st st₂

  p″ : Ψ″ ⊢ A ⊑ B
  p″ = idᵖ R hl hr (linkAt π)

  module At {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl : Term (ΔL w)}
      {G′} (e : G′ ⊒ Gw) {n′}
      (l : Entry (suc (ΔL G′)) (ΔR G′)) (t : Entry (suc (ΔL G′)) (ΔR G′))
    where

    open Fut e

    -- the hypothesis's body interpretation, and the goal's
    δH : Interp (suc Δ) Δ′ (suc (ΔL G′)) (ΔR G′)
    δH = extOnlyI l (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ E₀))

    δT : Interp (suc Δ) (suc Δ′) (suc (ΔL G′)) (ΔR G′)
    δT = extOnlyI l (renI wk↪ᵗ id↪ᵗ (δG δ ↑ᴵ e))

    -- the left's arrival: Ra in the replay, Aw in G′'s world
    module Arr {ΔL′} {χsL : StoreChanges (suc (ΔL G′)) ΔL′}
        {tags : TyVar ΔL′ → Entry ΔL′ (ΔR G′)} (ok : OkL (leftW G′ t) χsL tags)
      where

      Ra : World
      Ra = replayArr (leftW G′ t) P₀ tags (ΣR w)

      eA : Ra ⊒ replayW (leftW G′ t) P₀ (ΣR w)
      eA = replayExt {w′ = leftW G′ t} {p₀ = P₀} {room = P₀} {χsL = χsL}
        {[]} {ΣR w} (done refl) {tags} ok

      Aw : World
      Aw = releaseArr (leftW G′ t) tags

      eB : Aw ⊒ leftW G′ t
      eB = releaseExt {w′ = leftW G′ t} {χsL = χsL} {tags = tags} ok

      -- the right's run again from Ra: β₁ and its run's allocations are
      -- reserved there, so the scope does not change
      st′ : Steps P₀ (bind ★ ∷ []) P₁ id↪ᵗ
      st′ = more (takeAny P₀ P₁) (done refl) (sym (∘↪-idʳ id↪ᵗ))

      rp : Σ[ p′ ∈ Prefix Θ₂ (ΔR G′) ] Steps P₁ χs p′ id↪ᵗ
      rp = replaySteps P₁ χs room

      module RA = Run Ra st′ (proj₂ rp)

      -- that run's arrival releases into Aw
      rel : Aw ⊒ RA.Gw
      rel = ext id↪ᵗ id↪ᵗ (ρS e) (release-coh e (proj₁ rp)) Grows-id tg
        (ΣR⊒ e)
        where
        tg : ∀ X → tags (toRenameᵗ id↪ᵗ X)
          ≡ renE id↪ᵗ id↪ᵗ (tag RA.Gw X)
        tg X =
          trans (cong tags (toRename-id-eq X))
            (sym (trans (renE-id _)
              (trans (renE-id _) (renE-id _))))

      -- the interpretation L gives below, released, is the goal's
      eqv : RA.δG (δH ↑ᴵ eA) ↑ᴵ rel ≡ δT ↑ᴵ eB
      eqv =
        trans (cong₂ extRI
            (cong ＇_ (trans (release-coh e (proj₁ rp) X₁)
              (trans (sym (coh e X₁))
                (sym (trans (toRename-id-eq _) (toRename-id-eq _))))))
            (idI (δH ↑ᴵ eA)))
          (cong (λ δ₀ → extRI (δr (δT ↑ᴵ eB) zero)
                   (extOnlyI l (renI wk↪ᵗ id↪ᵗ δ₀) ↑ᴵ eB))
            (sym (renI-∘ (ρL e) (ρL EG) (ρR e) (ρR EG) δ)))
        where
        X₁ = toRenameᵗ (embedᶜˢ χs) zero

      ren : RenI R (RA.δG (δH ↑ᴵ eA) ↑ᴵ rel) (δT ↑ᴵ eB)
      rr≡ ren Y =
        trans (cong (λ δ₀ → δr δ₀ Y) eqv)
          (cong (δr (δT ↑ᴵ eB)) (sym (hr Y)))
      rleaf ren X =
        trans (cong (λ δ₀ → leaf δ₀ X) eqv)
          (cong (leaf (δT ↑ᴵ eB)) (sym (hl X)))

      -- L below, at the arrival
      core : ∀ m {Vl′ : Term ΔL′}
        → 𝒱 d (LStage d m K) q Ra (δH ↑ᴵ eA) Vl′ Vr
        → 𝒱 d m p″ Aw (δT ↑ᴵ eB) Vl′ (renameᵗᵐ (ρS e) P)
      core m {Vl′} h =
        𝒱-at d m (renameᵗ-pointwise-id (ρl R) A hl)
          (renameᵗ-pointwise-id (ρr R) B hr) (renᵖ R (linkAt π)) p″ Aw
          (to (𝒱-ren d m R (linkAt π) Aw ren)
            (subst (λ V → 𝒱 d m (linkAt π) Aw (RA.δG (δH ↑ᴵ eA) ↑ᴵ rel) V
                            (renameᵗᵐ (ρS e) P))
              (renameᵗᵐ-id Vl′)
              (𝒱-mono d m (linkAt π) rel
                (ih m ΔL′ (ΔR G′) tags P₀ (ΣR w) st′ (proj₂ rp) h))))

    -- the goal's clause, from the hypothesis's
    goal : ℰᵍ d (LStage d n′ K) (leftW R₀ t)
        (λ {m} le′ w″ e′ →
          𝒱 d m q w″ (δH ↑ᴵ e′))
        (renameᵗᵐ (ρL E₀) Vl •) (renameᵗᵐ (ρS E₀) Vr)
      → ℰᵍ d n′ (leftW G′ t)
          (λ {m} le′ w″ e′ → 𝒱 d m p″ w″ (δT ↑ᴵ e′))
          (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) P)
    goal hyp =
      ℰ-swapL d K (leftW G′ t) P₀
        {VR = λ {m} le′ w″ e′ → 𝒱 d m q w″ (δH ↑ᴵ e′)}
        {VR′ = λ {m} le′ w″ e′ → 𝒱 d m p″ w″ (δT ↑ᴵ e′)}
        vr (renameᵗᵐ-preserves-Value (ρS e) vP)
        (λ {ΔL′} {χsL} {tags} ok {m} le′ le₁ V r →
          let module X = Arr {χsL = χsL} {tags} ok in
          (X.core m r))
        (ℰ-world d _ q (tagsEq t)
          (ℰᵍ-≡ {d = d} {n = LStage d n′ K} {w = leftW R₀ t}
            (cong (λ π → renameᵗᵐ π Vl •) ρE) (renameᵗᵐ-id Vr) hyp))

------------------------------------------------------------------------
-- Lemma L
------------------------------------------------------------------------

-- L: the right's `Vr •` ran to P from w's store after allocating β₁
-- (st, st₂); the hypothesis at p, read K stages up in `≻`, gives the
-- left value against P at `linkAt π`, the new `rvar` read as β₁, at the
-- run's arrival.  By induction on the path; below a binder, `Pre`.
L : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B} {p : Φ ⊢ A ⊑ `∀ B} (π : Path p)
  → B ≢ ★ → ∀ (w : World) {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁}
    {ρ₁ : ΔR w ↪ᵗ Δ₁} (st : Steps (pre w) (bind ★ ∷ []) p₁ ρ₁)
    {Θ₂} {χs : StoreChanges (suc (storeR w)) Θ₂}
    {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂ : Δ₁ ↪ᵗ Δ₂} (st₂ : Steps p₁ χs p₂ ρ₂)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl : Term (ΔL w)}
    {Vr : Term (storeR w)} {K} {P : Term Θ₂}
  → Value Vr → (Vr •) —→^ K [ χs ] P → Value P
  → 𝒱 d (LStage d n K) p w δ Vl Vr
  → 𝒱 d n (linkAt π) (Run.Gw w st st₂) (Run.δG w st st₂ δ) Vl P
L d n (here {q = q} a z) ne w st st₂ vr run vP hyp =
  Here.L-here q a z w st st₂ d n run vP hyp
L d n (under-only {a = a} {z} {q} π) ne w st st₂ {δ} {Vl} {Vr} {K} {P}
    vr run vP hyp =
  only→𝒱 d n a z (idᵖ rvar≅only (λ X → refl) (λ Y → refl) (linkAt π)) ne
    Gw clause
  where
  open Run w st st₂
  module S = Pre d π rvar≅only (λ X → refl) (λ Y → refl) w st st₂ vr vP
    (λ m ΔL′ ΔR′ tg pr Σ′ st′ st₂′ h →
      L d m π ne (mkWorld ΔL′ ΔR′ tg (storeR w) pr Σ′) st′ st₂′ vr run
        vP h)

  clause : Only d n (idᵖ rvar≅only (λ X → refl) (λ Y → refl)
    (linkAt π)) Gw (δG δ) Vl P
  clause {G′} e {n′} le no = proj₁ hc , S.At.goal e (entryᴼ no)
    (proj₁ hc) (proj₂ hc)
    where
    open Fut e
    hc = 𝒱→only d _ a z q w hyp E₀ (stage≤ d K le) (newOnly _ _ (Dᴼ-ok no))
L d n (under-link {Y = Y} {y = y} {a} {z} {q} π) ne w st st₂ {δ} {Vl}
    {Vr} {K} {P} vr run vP hyp =
  from (link⇔ d n a z
    (idᵖ rvar≅link (λ X → refl) (λ Y → refl) (linkAt π)) Gw) clause
  where
  open Run w st st₂
  module S = Pre d π rvar≅link (λ X → refl) (λ Y → refl) w st st₂ vr vP
    (λ m ΔL′ ΔR′ tg pr Σ′ st′ st₂′ h →
      L d m π ne (mkWorld ΔL′ ΔR′ tg (storeR w) pr Σ′) st′ st₂′ vr run
        vP h)

  clause : Link d n (suc Y) (idᵖ rvar≅link (λ X → refl) (λ Y → refl)
    (linkAt π)) Gw (δG δ) Vl P
  clause {G′} e {n′} le nl = proj₁ hc , S.At.goal e (entryᴸ nl)
    (proj₁ hc) (proj₂ hc)
    where
    open Fut e
    -- the goal's link names a right name older than β₁: the hypothesis's
    nl₀ : NewLink R₀ (δr (δ ↑ᴵ E₀) Y)
    nl₀ = newLink (βᴸ nl)
      (trans (cong (λ Bs → lookup Bs Y)
        (sym (map-renameTy-∘ (ρR e) (ρR EG) (rights δ)))) (isName nl))
      (newOnly _ _ (Dᴼ-ok (newᴸ nl)))
    hc = to (link⇔ d _ a z q w) hyp E₀ (stage≤ d K le) nl₀
