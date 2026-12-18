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
--   * Also here (from case 6, which they outlive): `ℰ-world`, `takeAny`,
--     `allPair-of`, `rightStar`, `pairEntryOf`, `pairEntryOf-ok`.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (≤′⇒≤; ≤⇒≤′; +-monoʳ-≤; 1+n≰n)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
import Data.List as L
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Types
open import TyStore using (TyStore)
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_;
  toRenameᵗ-∘)
open import CastTerms using (Term; Value; _•; renameᵗᵐ)
open import Reduction using (StoreChanges; bind; []; _∷_)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗ-pointwise-id;
  toRename-id-eq)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_)
open import proof.LR.Relation
open import proof.LR.WorldProps using (⊒-trans; ∘↪-idʳ; renameTy-∘;
  renameEntry-∘)
open import proof.LR.InterpProps using (ℰᵍ-map; ℰᵍ-≡)
open import proof.LR.Monotone using (𝒱≤-cast)
open import proof.LR.Replay using (replayW; replayPre; replay-⊒;
  Prefix-≤; Prefix-unique; grows-unique; release-coh; ℰ-replay≺ᵛ;
  ℰ-replay≻ᵛ)
open import proof.LR.PrecisionSubst using (CRen; ρl; ρr; ren↔; renOnly;
  renRv; renᵖ)
open import proof.LR.SubstLemma using (to; 𝒱-ren; RenI; rl≡; rr≡; rleaf;
  RenI-↑)
open import proof.LR.CastLemma using (arrW; arrE; 𝒱-at)

------------------------------------------------------------------------
-- From case 6: worlds that differ in equal tags and in their prefixes,
-- the reserved name, the pair clause, pair entries from left-only ones
------------------------------------------------------------------------

-- the relation does not see how equal tags are computed, nor which
-- prefix (prefixes are unique)
ℰ-world : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    {ΘL ΘR Θ} {t₁ t₂ : TyVar ΘL → Tag ΘL ΘR} {p₁ p₂ : Prefix Θ ΘR}
    {Σ : TyStore Θ}
  → (∀ X → t₁ X ≡ t₂ X)
  → ∀ {δ : Interp Δ Δ′ ΘL ΘR} {Ml Mr}
  → ℰ d n q (mkWorld ΘL ΘR t₁ Θ p₁ Σ) δ Ml Mr
  → ℰ d n q (mkWorld ΘL ΘR t₂ Θ p₂ Σ) δ Ml Mr
ℰ-world d n q {p₁ = p₁} {p₂} tt r with Prefix-unique p₁ p₂
ℰ-world ≺ n q {p₁ = p₁} {.p₁} tt (inj₁ x) | refl = inj₁ x
ℰ-world ≺ n q {p₁ = p₁} {.p₁} tt (inj₂ (inj₁ x)) | refl = inj₂ (inj₁ x)
ℰ-world ≺ n q {p₁ = p₁} {.p₁} tt
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags , ok , a)))
    | refl =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags ,
    (λ X → trans (ok X) (cong (renameTag _ ρ) (tt X))) , a))
ℰ-world ≻ n q {p₁ = p₁} {.p₁} tt (inj₁ x) | refl = inj₁ x
ℰ-world ≻ n q {p₁ = p₁} {.p₁} tt (inj₂ (inj₁ x)) | refl = inj₂ (inj₁ x)
ℰ-world ≻ n q {p₁ = p₁} {.p₁} tt
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
      eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags , ok , a)))
    | refl =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p′ , ρ , st , tags ,
    (λ X → trans (ok X) (cong (renameTag _ ρ) (tt X))) , a))

-- an allocation at a store with room: it takes the reserved variable
takeAny : ∀ {Θ Δ} {A : Ty Θ} (p : Prefix Θ Δ) (q : Prefix (suc Θ) Δ)
  → Step1 p (bind A) q id↪ᵗ
takeAny pid q = ⊥-elim (1+n≰n (Prefix-≤ q))
takeAny (pres p) q with Prefix-unique (consumeᴾ p) q
takeAny (pres p) .(consumeᴾ p) | refl = take

-- the pair clause of `∀⊑∀`
allPair-of : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → 𝒱 d n (∀⊑∀ p) w δ Vl Vr → allPair d n p w δ Vl Vr
allPair-of ≺ n p w a = a
allPair-of ≻ n p w a = a

-- the right values of a left-only entry have type `★`
rightStar : ∀ {ΘL ΘR} (Ys : L.List (Wrap ΘR)) (c : Desc ΘL ΘR)
  → RightStar Ys c → repR Ys c ≡ ★
rightStar L.[] (desc p env envR) refl = refl
rightStar (rseal Y L.∷ Ys) c ()
rightStar (rtag Y L.∷ Ys) c r = refl

-- a left-only entry, sealed by β on the right: the entry of the new
-- pair (α, β), β bound to `★`
pairEntryOf : ∀ {ΘL ΘR} (β : TyVar ΘR) {E : Entry (suc ΘL) ΘR}
  → OnlyEntry E → Entry (suc ΘL) ΘR
pairEntryOf β (only-entry {Xs = Xs} {Ys} {c} wf rs) =
  seals zero Xs (rseal β L.∷ Ys) c

pairEntryOf-ok : ∀ {ΘL ΘR} (β : TyVar ΘR) {E : Entry (suc ΘL) ΘR}
  (o : OnlyEntry E) → PairEntry β ★ (pairEntryOf β o)
pairEntryOf-ok β (only-entry {Ys = Ys} {c} wf rs) =
  pair-entry wf (rightStar Ys c rs)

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

------------------------------------------------------------------------
-- The statement's parts
------------------------------------------------------------------------

-- the right reads one more variable, the newest, as T
extRI : ∀ {Δ Δ′ ΘL ΘR} → Ty ΘR → Interp Δ Δ′ ΘL ΘR
  → Interp Δ (suc Δ′) ΘL ΘR
extRI T (interp δl δr leaf) = interp δl (T •ˢ δr) leaf

-- the stage at which L reads the hypothesis: in `≻` the right's K
-- steps are counted once more by the replay
LStage : Dir → ℕ → ℕ → ℕ
LStage ≺ n K = n
LStage ≻ n K = K + n

LStage-mono : ∀ d {m n} K → m ≤′ n → LStage d m K ≤′ LStage d n K
LStage-mono ≺ K le = le
LStage-mono ≻ K le = ≤⇒≤′ (+-monoʳ-≤ K (≤′⇒≤ le))

-- the link clause, from its content
link→𝒱 : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B Y} (y : Φ ∋ Y rv)
    (a : NonVar A) (z : zero ∈ᵗ A) (p : link Y Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allLink d n Y p w δ Vl Vr → 𝒱 d n (∀⊑ᴸ y a z p) w δ Vl Vr
link→𝒱 ≺ n y a z p w r = r
link→𝒱 ≻ n y a z p w r = r

-- a variable type's variable
varInj : ∀ {Δ} {X Y : TyVar Δ} → _≡_ {A = Ty Δ} (＇ X) (＇ Y) → X ≡ Y
varInj refl = refl

------------------------------------------------------------------------
-- Lemma L at `here`
------------------------------------------------------------------------

-- The cast's world w (any prefix); the right allocates β₁ := ★ (st),
-- then runs `Vr •` to P (st₂), arriving at G, where β₁ is the store
-- name `ρS e₂ zero`.
module Here {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (q : pair Φ ⊢ A ⊑ B)
    (a : NonVar A) (z : zero ∈ᵗ A) (w : World)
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

  -- the hypothesis's interpretation at Gw, with Y read as β₁
  δG : Interp Δ Δ′ (ΔL w) (ΔR w) → Interp Δ (suc Δ′) (ΔL Gw) (ΔR Gw)
  δG δ = extRI (＇ β₁) (δ ↑ᴵ EG)

  -- a clause of the goal's link clause: a future G′ of Gw, the new left
  -- name linked to β₁ at the entry of nl
  module AtClause (d : Dir) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {G′} (e : G′ ⊒ Gw) (nl : NewLink G′ (δr (δG δ ↑ᴵ e) zero)) where

    E : G′ ⊒ w
    E = ⊒-trans e EG

    -- the replay world of G′ over the cast's store
    R₀ : World
    R₀ = replayW G′ (replayPre E) (ΣR w)

    E₀ : R₀ ⊒ w
    E₀ = replay-⊒ E

    -- the allocation's store in G′'s scope; β₁ is its newest name
    P₁ : Prefix (suc (storeR w)) (ΔR G′)
    P₁ = replayPre (⊒-trans e e₂)

    β : TyVar (ΔR G′)
    β = toRenameᵗ (ιᴾ P₁) zero

    β≡ : β ≡ toRenameᵗ (ρR e) β₁
    β≡ =
      trans (sym (grows-unique p₁ P₁ (grows (⊒-trans e e₂)) zero))
        (trans (coh (⊒-trans e e₂) zero)
          (trans (cong (toRenameᵗ (ιʷ G′)) (toRenameᵗ-∘ (ρS e) (ρS e₂) zero))
            (sym (coh e (toRenameᵗ (ρS e₂) zero)))))

    β≡ᴸ : β ≡ βᴸ nl
    β≡ᴸ = trans β≡ (varInj (isName nl))

    -- the hypothesis's new pair: the new left name, and β₁ taken from
    -- the reservation, at the link entry
    np : NewPair R₀
    np = newPair ★ P₁ id↪ᵗ (takeAny (replayPre E) P₁) (entryᴸ nl)
      (subst (λ b → PairEntry b ★ (entryᴸ nl)) (sym β≡ᴸ) (link-ok nl))

    δS : Interp (suc Δ) (suc Δ′) (suc (ΔL G′)) (ΔR G′)
    δS = extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) ((δ ↑ᴵ E₀) ↑ᴾ np)

    δT : Interp (suc Δ) (suc Δ′) (suc (ΔL G′)) (ΔR G′)
    δT = extOnlyI (＇ zero) (entryᴸ nl)
      (transportI wk↪ᵗ id↪ᵗ (δG δ ↑ᴵ e))

    -- the bodies' interpretations agree along `pair≅link`
    ren : RenI (pair≅link {Φ = Φ}) δS δT
    rl≡ ren zero = refl
    rl≡ ren (suc X) =
      cong (renameᵗ (toRenameᵗ wk↪ᵗ))
        (sym (renameTy-∘ (ρL e) (ρL EG) (δl δ X)))
    rr≡ ren zero =
      cong ＇_ (trans β≡ (sym (toRename-id-eq (toRenameᵗ (ρR e) β₁))))
    rr≡ ren (suc Y) =
      cong (renameᵗ (toRenameᵗ id↪ᵗ))
        (sym (renameTy-∘ (ρR e) (ρR EG) (δr δ Y)))
    rleaf ren zero = refl
    rleaf ren (suc X) =
      cong (renameEntry wk↪ᵗ id↪ᵗ)
        (sym (renameEntry-∘ (ρL e) (ρL EG) (ρR e) (ρR EG) (leaf δ X)))

    -- the replay world is the hypothesis's pair world
    tagsEq : ∀ t X → newTags R₀ id↪ᵗ t X ≡ newTags G′ id↪ᵗ t X
    tagsEq t zero = refl
    tagsEq t (suc X) = refl

    ρE : ρL E₀ ≡ ρL e
    ρE = trans (cong (ρL e ∘↪_) (∘↪-idʳ id↪ᵗ)) (∘↪-idʳ (ρL e))

  -- L at `here`
  L-here : ∀ d n {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl : Term (ΔL w)}
      {Vr : Term (storeR w)} {K} {P : Term Θ₂}
    → (Vr •) —→^ K [ χs ] P → Value P
    → 𝒱 d (LStage d n K) (∀⊑∀ q) w δ Vl Vr
    → 𝒱 d n (linkAt (here {q = q} a z)) Gw (δG δ) Vl P
  L-here d n {δ} {Vl} {Vr} {K} {P} run vP hyp =
    link→𝒱 d n rv-here a z (linkBody q) Gw clause
    where
    clause : allLink d n zero (linkBody q) Gw (δG δ) Vl P
    clause {G′} e {n′} le nl = t , goal
      where
      open AtClause d {δ} e nl

      s : ℕ
      s = LStage d n′ K

      hypC = allPair-of d _ q w hyp E₀ (LStage-mono d K le) np

      t : Tag (suc (ΔL G′)) (ΔR G′)
      t = proj₁ hypC

      W₂ : World
      W₂ = pairW R₀ np t

      inner : ℰ d s q W₂ δS (renameᵗᵐ (ρL e) Vl •) (Vr •)
      inner =
        ℰᵍ-map d s W₂
          (λ le′ w″ e′ V V′ r →
            𝒱≤-cast d (≤′-trans le′ (LStage-mono d K le)) le′ q w″ r)
          (ℰᵍ-≡ {d = d} {n = s} {w = W₂}
            (cong (λ π → renameᵗᵐ π Vl •) ρE) (cong _• (renameᵗᵐ-id Vr))
            (proj₂ hypC))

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
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) (linkBody q) w″ (δT ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) P)
      goal =
        ℰᵍ-map d n′ (leftW G′ t)
          (λ le′ w″ e′ V V′ r →
            𝒱≤-cast d ≤′-refl (≤′-trans le′ le) (linkBody q) w″
              (conv w″ e′ (𝒱≤-cast d le′ ≤′-refl q w″ r)))
          replayed
