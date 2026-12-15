module proof.LR.ConvLambda where

-- File Charter:
--   * The conversion lemma's instances for the fundamental lemma's `Λ`
--     cases (notes/logrel-dgg.md, Section 7).  A type application of
--     `Λ V` allocates a store variable (on both sides for `Λ⊑Λ`, on the
--     left for a left-only `Λ`) and reveals it at the spot `sealₛ 0`:
--     `V ⟨ rev (sealₛ 0) (⇑ T) A ⟩`.
--     The fundamental lemma relates the bodies with the bound variable
--     a store variable, whose leaf is its store entry; the instances
--     (`lamPair`, `lamOnly`) turn that into the `∀` clause's relation,
--     where the bound variable has the clause's leaf.
--   * The store entry is the clause's leaf with the new seals in front,
--     read one stage up when its contents are read later (`entryP⇔`,
--     `entryO⇔`).  So the entry's seal hypotheses need no downward step
--     (`SealEntryP`, `SealEntryO`).  A left-only entry keeps the
--     clause's right wrappers; behind them both read the descriptor one
--     stage down in `≻` (`contentsO⇔`).
--   * The fundamental lemma's interpretations, whose types are store
--     variables, are closed under conversions (`FreshI-store`).
--   * `LamOnly` (also for the cast lemma's left `gen`): the clause's leaf
--     at any bound (`le₀`), the new store variable's tag chosen
--     (`worldLE`: its entry, so that `★` reads an injection `β!` at the
--     leaf), and a slack g (`RevL`): g = 1 for the guarded clause into
--     `★` in `≻`, whose body is read one stage above the leaf's bound
--     (`revL₁`, by `rev★G`).

open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; pred; _+_; _≤_; _<_; s≤s; z≤n;
  _≤′_; ≤′-refl)
open import Data.Nat.Properties using (n≤1+n; ≤-refl; ≤-trans; <⇒≤)
open import Data.Vec using (Vec)
import Data.Vec as Vec
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_)
open import CastTerms using (Term; `_; ƛ_; _·_; Λ_; _⦂∀_[_]; $; _⊕[_]_;
  _⟨_⟩; blame; Value)
open import Reduction using (bind; []; _∷_; applyStores)
open import proof.LR.Steps using (embedᶜˢ)
open import proof.LR.Frame using (cast)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone
open import proof.LR.Expression
open import proof.LR.SubstLemma using (_⇔_; iff; to; from; leafBelow-⇔;
  leafG-⇔)
open import proof.LR.ConvSyntax
open import proof.LR.ConvBase
open import proof.LR.ConvLemma
open import proof.LR.ConvMain using (revC; rev★G)
open import proof.LR.ConvClose using (oracle-all)

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- The fundamental lemma's interpretations
------------------------------------------------------------------------

-- every type is a store variable; the right ones are in the store
record StoreI {Δ Δ′} (w : World) (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) : Set where
  field
    varL : ∀ X → Σ[ γ ∈ TyVar (ΔL w) ] δl δ X ≡ ＇ γ
    varR : ∀ Y → Σ[ γ′ ∈ TyVar (storeR w) ] δr δ Y ≡ ιT w (＇ γ′)

open StoreI public

-- the store types of the right ones
σI : ∀ {Δ Δ′} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} → StoreI w δ
  → Δ′ ⇒ˢ storeR w
σI sv Y = ＇ proj₁ (varR sv Y)

-- the store types are the preimages of every right type
preI : ∀ {Δ Δ′} {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → (sv : StoreI w δ) → ∀ B → PreB w (δr δ) (σI sv) B
pre≡ (preI {w = w} {δ} sv B) =
  trans (substᵗ-cong B (λ Y → proj₂ (varR sv Y)))
    (sym (renameᵗ-subst (toRenameᵗ (ιʷ w)) (σI sv) B))

-- store-variable leaves are closed under later conversions
FreshI-store : ∀ {Φ : Corr Δ Δ′} d N rk {w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → GoodI δ → (sv : StoreI w δ) → FreshI Φ d N rk w δ (σI sv)
fgood (FreshI-store d N rk g sv) = g
fP (FreshI-store d N rk {w} {δ} g sv) {Z} {Y′} z =
  subst (λ T → FreshP d rk w (leaf δ Z) T (＇ proj₁ (varR sv Y′)))
    (sym (proj₂ (varL sv Z)))
    (storeFreshP {d = d} {N = N} {w = w} (g Z) {γ = proj₁ (varL sv Z)}
      {γ′ = proj₁ (varR sv Y′)} {rk = rk})
fO (FreshI-store d N rk {w} {δ} g sv) {Z} z =
  subst (FreshO d w (leaf δ Z)) (sym (proj₂ (varL sv Z)))
    (storeFreshO {d = d} {w = w} (g Z) {γ = proj₁ (varL sv Z)})
forc (FreshI-store d N rk g sv) = oracle-all d N

------------------------------------------------------------------------
-- An entry is a sealed descriptor's leaf
------------------------------------------------------------------------

peelR⇔ : ∀ d n w g (Ys : List (Wrap (ΔR w))) (c : Desc (ΔL w) (ΔR w))
    {V V′}
  → peelR d n w g Ys c V V′ ⇔ peelSR (ιʷ w) Ys c (contents d n w g c) V V′
peelR⇔ d n w g [] c = iff (λ r → r) (λ r → r)
peelR⇔ d n w g (W ∷ Ys) c {V} {V′} =
  iff (peelW-map (ιʷ w) W (repR Ys c)
        (λ {U} → to (peelR⇔ d n w g Ys c {V} {U})))
      (peelW-map (ιʷ w) W (repR Ys c)
        (λ {U} → from (peelR⇔ d n w g Ys c {V} {U})))

peelL⇔ : ∀ d n w g (Xs : List (TyVar (ΔL w))) (Ys : List (Wrap (ΔR w)))
    (c : Desc (ΔL w) (ΔR w)) {V V′}
  → peelL d n w g Xs Ys c V V′
    ⇔ peelSL Xs c (peelSR (ιʷ w) Ys c (contents d n w g c)) V V′
peelL⇔ d n w g [] Ys c = peelR⇔ d n w g Ys c
peelL⇔ d n w g (X ∷ Xs) Ys c {V = V ⟨ s ⟩} =
  iff (λ (is , r) → is , to (peelL⇔ d n w g Xs Ys c) r)
      (λ (is , r) → is , from (peelL⇔ d n w g Xs Ys c) r)
peelL⇔ d n w g (X ∷ Xs) Ys c {V = ` x₀} = iff (λ ()) (λ ())
peelL⇔ d n w g (X ∷ Xs) Ys c {V = ƛ M₀} = iff (λ ()) (λ ())
peelL⇔ d n w g (X ∷ Xs) Ys c {V = L₀ · M₀} = iff (λ ()) (λ ())
peelL⇔ d n w g (X ∷ Xs) Ys c {V = Λ M₀} = iff (λ ()) (λ ())
peelL⇔ d n w g (X ∷ Xs) Ys c {V = L₀ ⦂∀ C₀ [ T₀ ]} = iff (λ ()) (λ ())
peelL⇔ d n w g (X ∷ Xs) Ys c {V = $ κ₀} = iff (λ ()) (λ ())
peelL⇔ d n w g (X ∷ Xs) Ys c {V = L₀ ⊕[ op₀ ] M₀} = iff (λ ()) (λ ())
peelL⇔ d n w g (X ∷ Xs) Ys c {V = blame} = iff (λ ()) (λ ())

-- an entry with a right wrapper is read later, in both directions
later-∷ : ∀ d {Θ} (W : Wrap Θ) (Ys : List (Wrap Θ))
  → modeOf d (W ∷ Ys) ≡ later
later-∷ ≺ W Ys = refl
later-∷ ≻ W Ys = refl

-- guarded contents are `G` at the same stage
contentsG⇔ : ∀ k {w} {Φ : Corr Δ Δ′} {T T′} (q : Φ ⊢ T ⊑ T′)
    (env : Vec (Entry (ΔL w) (ΔR w)) Δ) (envR : Vec (Ty (ΔR w)) Δ′)
    {V V′}
  → contents ≻ k w guarded (desc q env envR) V V′
    ⇔ G k q w (envI env envR) V V′
contentsG⇔ zero q env envR = iff (λ r → r) (λ r → r)
contentsG⇔ (suc k) q env envR = iff (λ r → r) (λ r → r)

-- a paired entry: one stage up from the leaf of its sealed descriptor
entryP⇔ : ∀ d {n′ n} (le : n′ ≤′ n) (X : TyVar ΘL) Xs (Y : TyVar ΘR) Ys
    (c : Desc ΘL ΘR) {k} → suc k ≤ n′ → ∀ w τL τR {V V′}
  → entry d (suc k) w (renameEntry τL τR (seals X Xs (rseal Y ∷ Ys) c)) V V′
    ⇔ leafBelowS d le (sdesc (X ∷ Xs) (rseal Y ∷ Ys) c) k w τL τR V V′
entryP⇔ d le X Xs Y Ys (desc q env envR) {k} lt w τL τR {V ⟨ s ⟩} {V′} =
  iff
    (λ (is , r) → is ,
      peelSL-map Xs′ c′ {P = peelSR (ιʷ w) Ys′ c′ Vk}
        {P′ = peelSR (ιʷ w) Ys′ c′ Lb}
        (λ {W} {W′} → peelSR-map (ιʷ w) Ys′ c′ {P = Vk} {P′ = Lb}
          (λ {U} {U′} → from (leafBelow-⇔ d le q env envR lt w τL τR
                                {U} {U′}))
          {W} {W′})
        (to (peelL⇔ d (suc k) w later Xs′ Ys′ c′ {V} {V′})
          (subst (λ g → peelL d (suc k) w g Xs′ Ys′ c′ V V′)
            (later-∷ d (rseal (renameVar τR Y)) (map (renameWrap τR) Ys))
            r)))
    (λ (is , r) → is ,
      subst (λ g → peelL d (suc k) w g Xs′ Ys′ c′ V V′)
        (sym (later-∷ d (rseal (renameVar τR Y))
               (map (renameWrap τR) Ys)))
        (from (peelL⇔ d (suc k) w later Xs′ Ys′ c′ {V} {V′})
          (peelSL-map Xs′ c′ {P = peelSR (ιʷ w) Ys′ c′ Lb}
            {P′ = peelSR (ιʷ w) Ys′ c′ Vk}
            (λ {W} {W′} → peelSR-map (ιʷ w) Ys′ c′ {P = Lb} {P′ = Vk}
              (λ {U} {U′} → to (leafBelow-⇔ d le q env envR lt w τL τR
                                  {U} {U′}))
              {W} {W′})
            r)))
  where
  c′ = renameDesc τL τR (desc q env envR)
  Xs′ = map (renameVar τL) Xs
  Ys′ = map (renameWrap τR) (rseal Y ∷ Ys)
  Lb = leafBelow d le (desc q env envR) k w τL τR
  Vk : Term (ΔL w) → Term (storeR w) → Set
  Vk = 𝒱 d k q w (envI (renameEntries τL τR env)
         (Vec.map (renameᵗ (toRenameᵗ τR)) envR))
entryP⇔ d le X Xs Y Ys c lt w τL τR {` x₀} = iff (λ ()) (λ ())
entryP⇔ d le X Xs Y Ys c lt w τL τR {ƛ M₀} = iff (λ ()) (λ ())
entryP⇔ d le X Xs Y Ys c lt w τL τR {L₀ · M₀} = iff (λ ()) (λ ())
entryP⇔ d le X Xs Y Ys c lt w τL τR {Λ M₀} = iff (λ ()) (λ ())
entryP⇔ d le X Xs Y Ys c lt w τL τR {L₀ ⦂∀ C₀ [ T₀ ]} =
  iff (λ ()) (λ ())
entryP⇔ d le X Xs Y Ys c lt w τL τR {$ κ₀} = iff (λ ()) (λ ())
entryP⇔ d le X Xs Y Ys c lt w τL τR {L₀ ⊕[ op₀ ] M₀} = iff (λ ()) (λ ())
entryP⇔ d le X Xs Y Ys c lt w τL τR {blame} = iff (λ ()) (λ ())

-- a left-only entry's contents are its leaf's core, at the stage the
-- reveal reads: in `≺` one stage up; in `≻` the same stage, by `G` with
-- no right wrapper and one stage down with one (R1)
contentsO⇔ : ∀ d {n′ n} (le : n′ ≤′ n) (Ys : List (Wrap ΘR))
    (c : Desc ΘL ΘR) {k} → 0 < k → k ≤ n′ → ∀ w τL τR {V V′}
  → contents d k w (modeOf d (map (renameWrap τR) Ys)) (renameDesc τL τR c)
      V V′
    ⇔ onlyLeaf d le Ys c (onlyStage d k) w τL τR V V′
contentsO⇔ ≺ le Ys c {zero} () lt w τL τR
contentsO⇔ ≺ le Ys (desc q env envR) {suc j} pos lt w τL τR =
  iff (from (leafBelow-⇔ ≺ le q env envR lt w τL τR))
      (to (leafBelow-⇔ ≺ le q env envR lt w τL τR))
contentsO⇔ ≻ le [] (desc q env envR) {k} pos lt w τL τR =
  iff (λ r → from (leafG-⇔ le q env envR lt w τL τR)
               (to (contentsG⇔ k q env′ envR′) r))
      (λ r → from (contentsG⇔ k q env′ envR′)
               (to (leafG-⇔ le q env envR lt w τL τR) r))
  where
  env′ = renameEntries τL τR env
  envR′ = Vec.map (renameᵗ (toRenameᵗ τR)) envR
contentsO⇔ ≻ le (W ∷ Ys) c {zero} () lt w τL τR
contentsO⇔ ≻ le (W ∷ Ys) (desc q env envR) {suc j} pos lt w τL τR =
  iff (from (leafBelow-⇔ ≻ le q env envR lt w τL τR))
      (to (leafBelow-⇔ ≻ le q env envR lt w τL τR))

-- a left-only entry at a positive stage k: the left-only leaf of the
-- clause's sealed descriptor, with the entry's seal in front, at the
-- stage the reveal reads
entryO⇔ : ∀ d {n′ n} (le : n′ ≤′ n) (X : TyVar ΘL) Xs
    (Ys : List (Wrap ΘR)) (c : Desc ΘL ΘR) {k} → 0 < k → k ≤ n′
  → ∀ w τL τR {V V′}
  → entry d k w (renameEntry τL τR (seals X Xs Ys c)) V V′
    ⇔ onlyLeafS d le (sdesc (X ∷ Xs) Ys c) (onlyStage d k) w τL τR V V′
entryO⇔ d le X Xs Ys c {k} pos lt w τL τR {V ⟨ s ⟩} {V′} =
  iff
    (λ (is , r) → is ,
      peelSL-map Xs′ c′ {P = peelSR (ιʷ w) Ys′ c′ Ct}
        {P′ = peelSR (ιʷ w) Ys′ c′ Lo}
        (λ {W} {W′} → peelSR-map (ιʷ w) Ys′ c′ {P = Ct} {P′ = Lo}
          (λ {U} {U′} → to (contentsO⇔ d le Ys c pos lt w τL τR {U} {U′}))
          {W} {W′})
        (to (peelL⇔ d k w g Xs′ Ys′ c′ {V} {V′}) r))
    (λ (is , r) → is ,
      from (peelL⇔ d k w g Xs′ Ys′ c′ {V} {V′})
        (peelSL-map Xs′ c′ {P = peelSR (ιʷ w) Ys′ c′ Lo}
          {P′ = peelSR (ιʷ w) Ys′ c′ Ct}
          (λ {W} {W′} → peelSR-map (ιʷ w) Ys′ c′ {P = Lo} {P′ = Ct}
            (λ {U} {U′} → from (contentsO⇔ d le Ys c pos lt w τL τR {U} {U′}))
            {W} {W′})
          r))
  where
  c′ = renameDesc τL τR c
  Xs′ = map (renameVar τL) Xs
  Ys′ = map (renameWrap τR) Ys
  g = modeOf d Ys′
  Ct = contents d k w g c′
  Lo = onlyLeaf d le Ys c (onlyStage d k) w τL τR
entryO⇔ d le X Xs Ys c pos lt w τL τR {` x₀} = iff (λ ()) (λ ())
entryO⇔ d le X Xs Ys c pos lt w τL τR {ƛ M₀} = iff (λ ()) (λ ())
entryO⇔ d le X Xs Ys c pos lt w τL τR {L₀ · M₀} = iff (λ ()) (λ ())
entryO⇔ d le X Xs Ys c pos lt w τL τR {Λ M₀} = iff (λ ()) (λ ())
entryO⇔ d le X Xs Ys c pos lt w τL τR {L₀ ⦂∀ C₀ [ T₀ ]} = iff (λ ()) (λ ())
entryO⇔ d le X Xs Ys c pos lt w τL τR {$ κ₀} = iff (λ ()) (λ ())
entryO⇔ d le X Xs Ys c pos lt w τL τR {L₀ ⊕[ op₀ ] M₀} = iff (λ ()) (λ ())
entryO⇔ d le X Xs Ys c pos lt w τL τR {blame} = iff (λ ()) (λ ())

onlyBelow-≤ : ∀ d {k N} → onlyBelow d k N → k ≤ N
onlyBelow-≤ ≺ lt = <⇒≤ lt
onlyBelow-≤ ≻ le = le

------------------------------------------------------------------------
-- The seal hypotheses for a store entry
------------------------------------------------------------------------

-- the bound variable of `Λ⊑Λ`: its entry against the `∀⊑∀` clause's
-- leaf, at the clause's stage suc s
module SealEntryP (d : Dir) (s : ℕ) {w w₁ : World} (e₁ : w₁ ⊒ w)
    (Xs : List (TyVar (ΔL w))) (Ys : List (Wrap (ΔR w)))
    (c : Desc (ΔL w) (ΔR w)) (β : TyVar (ΔL w₁)) (β′ : TyVar (storeR w₁))
    where

  private
    le₀ = ≤′-refl {suc s}
    β″ = toRenameᵗ (ιʷ w₁) β′
    Xs₁ = map (renameVar (ρL e₁)) Xs
    Ys₁ = map (renameWrap (ρR e₁)) Ys
    c₁ = renameDesc (ρL e₁) (ρR e₁) c
    Lt = sem (leafBelowS d le₀ (sdesc Xs Ys c))
    Ls = syn (seals β Xs₁ (rseal β″ ∷ Ys₁) c₁)

  open SealNew d le₀ le₀ ≤-refl e₁ Xs Ys c β

  -- the entry in a future of w₁, at the embeddings the clause leaf uses
  readE : ∀ {w′} (e : w′ ⊒ w₁) k → suc k ≤ suc s → ∀ {V V′}
    → leafRel d (suc k) w′ (transportLeaf (ρL e) (ρR e) Ls) V V′
    → leafBelowS d le₀ (sdesc (β ∷ Xs₁) (rseal β″ ∷ Ys₁) c₁) k w′
        (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) V V′
  readE {w′} e k lt {V} {V′} r =
    to (entryP⇔ d le₀ β Xs₁ β″ Ys₁ c₁ lt w′ (id↪ᵗ ∘↪ ρL e)
         (id↪ᵗ ∘↪ ρR e))
      (subst₂ (λ σL σR → leafRel d (suc k) w′ (transportLeaf σL σR Ls) V V′)
        (sym (∘↪-idˡ (ρL e))) (sym (∘↪-idˡ (ρR e))) r)

  writeE : ∀ {w′} (e : w′ ⊒ w₁) k → suc k ≤ suc s → ∀ {V V′}
    → leafBelowS d le₀ (sdesc (β ∷ Xs₁) (rseal β″ ∷ Ys₁) c₁) k w′
        (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) V V′
    → leafRel d (suc k) w′ (transportLeaf (ρL e) (ρR e) Ls) V V′
  writeE {w′} e k lt {V} {V′} r =
    subst₂ (λ σL σR → leafRel d (suc k) w′ (transportLeaf σL σR Ls) V V′)
      (∘↪-idˡ (ρL e)) (∘↪-idˡ (ρR e))
      (from (entryP⇔ d le₀ β Xs₁ β″ Ys₁ c₁ lt w′ (id↪ᵗ ∘↪ ρL e)
              (id↪ᵗ ∘↪ ρR e)) r)

  -- the descriptor's right type Ys, c has the store preimage Tr
  sealEntryP : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {σt : Δ′ ⇒ˢ storeR w} {Tr : Ty (storeR w)}
    → repR Ys c ≡ ιT w Tr
    → SealI d s w₁ (m-pair {Φ = pair Φ} {X = zero} ↔-here β′) β
        (extPairI (＇ β) (ιT w₁ (＇ β′)) Ls (δt ↑ᴵ e₁))
        (extPairI (repL Xs c) (ιT w Tr) Lt δt ↑ᴵ e₁) ((Tr •ˢ σt) ↑ˢ e₁)
  sealEntryP {Tr = Tr} hTr = sRev , sCon
    where
    eY : ∀ {w′} (e : w′ ⊒ w₁)
      → renameVar (id↪ᵗ ∘↪ ρR e) β″
        ≡ toRenameᵗ (ιʷ w′) (toRenameᵗ (ρS e) β′)
    eY e = trans (varβR e β″) (coh e β′)

    TrS : ∀ {w′} (e : w′ ⊒ w₁) → Ty (storeR w′)
    TrS e = renameᵗ (toRenameᵗ (ρS e)) (renameᵗ (toRenameᵗ (ρS e₁)) Tr)

    eR : ∀ {w′} (e : w′ ⊒ w₁)
      → repR (map (renameWrap (id↪ᵗ ∘↪ ρR e)) Ys₁)
          (renameDesc (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) c₁)
        ≡ renameᵗ (toRenameᵗ (ιʷ w′)) (TrS e)
    eR e =
      trans (repβ′ e)
        (trans (cong (λ T → renameᵗ (toRenameᵗ (ρR e))
                              (renameᵗ (toRenameᵗ (ρR e₁)) T)) hTr)
          (trans (cong (renameᵗ (toRenameᵗ (ρR e))) (coh-ty e₁ Tr))
            (coh-ty e (renameᵗ (toRenameᵗ (ρS e₁)) Tr))))

    sRev : ∀ {w′} (e : w′ ⊒ w₁) {k} → 0 < k → k ≤ s → ∀ {Vl Vr}
      → leafRel d k w′ (transportLeaf (ρL e) (ρR e) Ls) Vl Vr
      → sealedL (toRenameᵗ (ρL e) β)
          (renameᵗ (toRenameᵗ (ρL e))
            (renameᵗ (toRenameᵗ (ρL e₁)) (repL Xs c)))
          (sealedR (toRenameᵗ (ρS e) β′) (TrS e)
            (leafRel d (pred k) w′ (transportLeaf (ρL e) (ρR e)
              (transportLeaf (ρL e₁) (ρR e₁) Lt)))) Vl Vr
    sRev {w′} e {zero} () le r
    sRev {w′} e {suc k} pos le r =
      sealedL-map (varβ e β) (repβ e)
        (λ q → sealedRᴿ→ (ιʷ w′)
          (sealedRᴿ-map (eY e) (eR e) (λ q′ → readT e k q′) q))
        (sealS→ d le₀ Xs₁ Ys₁ c₁ β β″ k w′ (id↪ᵗ ∘↪ ρL e)
          (id↪ᵗ ∘↪ ρR e) (readE e k (≤-trans le (n≤1+n s)) r))

    sCon : ∀ {w′} (e : w′ ⊒ w₁) {k} → 0 < k → k < s
      → (sp : Spot (toRenameᵗ (ρL e) β)) (sp′ : Spot (toRenameᵗ (ρS e) β′))
      → ∀ {Wl Wr}
      → leafRel d k w′ (transportLeaf (ρL e) (ρR e)
          (transportLeaf (ρL e₁) (ρR e₁) Lt)) Wl Wr
      → leafRel d k w′ (transportLeaf (ρL e) (ρR e) Ls)
          (Wl ⟨ sealᶜ sp (renameᵗ (toRenameᵗ (ρL e))
                  (renameᵗ (toRenameᵗ (ρL e₁)) (repL Xs c))) ⟩)
          (Wr ⟨ sealᶜ sp′ (TrS e) ⟩)
    sCon {w′} e {zero} () lt sp sp′ r
    sCon {w′} e {suc k} pos lt sp sp′ {Wl} {Wr} r =
      writeE e k lt′ {V = Sl} {V′ = Sr}
        (sealS← d le₀ Xs₁ Ys₁ c₁ β β″ k w′ (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e)
          {V = Sl} {V′ = Sr}
          ((sym (varβ e β) , sym (repβ e)) ,
            (sym (eY e) , sym (eR e)) ,
            writeS e k lt′
              (leafBelowS-down d le₀ (sdesc Xs Ys c) (n≤1+n k) w′ _ _ r)))
      where
      lt′ : suc k ≤ suc s
      lt′ = ≤-trans (n≤1+n (suc k)) (≤-trans lt (n≤1+n s))

      Sl = Wl ⟨ sealᶜ sp (renameᵗ (toRenameᵗ (ρL e))
                  (renameᵗ (toRenameᵗ (ρL e₁)) (repL Xs c))) ⟩
      Sr = Wr ⟨ sealᶜ sp′ (TrS e) ⟩

-- the bound variable of a left-only `Λ`: its entry against the `∀⊑`
-- clause's leaf, whose bound is n (by le₀), at the seal bound s ≤ n
module SealEntryO (d : Dir) {s n M : ℕ} (s≤n : s ≤ n) (le₀ : n ≤′ M)
    {w w₁ : World} (e₁ : w₁ ⊒ w) (Xs : List (TyVar (ΔL w)))
    (Ys : List (Wrap (ΔR w))) (c : Desc (ΔL w) (ΔR w)) (β : TyVar (ΔL w₁))
    where

  private
    Xs₁ = map (renameVar (ρL e₁)) Xs
    Ys₁ = map (renameWrap (ρR e₁)) Ys
    c₁ = renameDesc (ρL e₁) (ρR e₁) c
    c₀ = sdesc Xs Ys c
    Lt = sem (onlyLeafS d le₀ c₀)
    Ls = syn (seals β Xs₁ Ys₁ c₁)

  open SealNew d le₀ le₀ ≤-refl e₁ Xs Ys c β using (varβ; repβ)

  readE : ∀ {w′} (e : w′ ⊒ w₁) k → 0 < k → k ≤ n → ∀ {V V′}
    → leafRel d k w′ (transportLeaf (ρL e) (ρR e) Ls) V V′
    → onlyLeafS d le₀ (sdesc (β ∷ Xs₁) Ys₁ c₁) (onlyStage d k) w′
        (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) V V′
  readE {w′} e k pos lt {V} {V′} r =
    to (entryO⇔ d le₀ β Xs₁ Ys₁ c₁ pos lt w′ (id↪ᵗ ∘↪ ρL e)
         (id↪ᵗ ∘↪ ρR e))
      (subst₂ (λ σL σR → leafRel d k w′ (transportLeaf σL σR Ls) V V′)
        (sym (∘↪-idˡ (ρL e))) (sym (∘↪-idˡ (ρR e))) r)

  writeE : ∀ {w′} (e : w′ ⊒ w₁) k → 0 < k → k ≤ n → ∀ {V V′}
    → onlyLeafS d le₀ (sdesc (β ∷ Xs₁) Ys₁ c₁) (onlyStage d k) w′
        (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) V V′
    → leafRel d k w′ (transportLeaf (ρL e) (ρR e) Ls) V V′
  writeE {w′} e k pos lt {V} {V′} r =
    subst₂ (λ σL σR → leafRel d k w′ (transportLeaf σL σR Ls) V V′)
      (∘↪-idˡ (ρL e)) (∘↪-idˡ (ρR e))
      (from (entryO⇔ d le₀ β Xs₁ Ys₁ c₁ pos lt w′ (id↪ᵗ ∘↪ ρL e)
              (id↪ᵗ ∘↪ ρR e)) r)

  -- the target leaf and the clause leaf of the renamed descriptor
  readT : ∀ {w′} (e : w′ ⊒ w₁) k {V V′}
    → onlyLeafS d le₀ (sdesc Xs₁ Ys₁ c₁) k w′
        (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) V V′
    → leafRel d k w′ (transportLeaf (ρL e) (ρR e)
        (transportLeaf (ρL e₁) (ρR e₁) Lt)) V V′
  readT e k r = to (onlyLeafS-ren d le₀ (ρL e₁) (ρR e₁) c₀ k _ _ _) r

  writeT : ∀ {w′} (e : w′ ⊒ w₁) k {V V′}
    → leafRel d k w′ (transportLeaf (ρL e) (ρR e)
        (transportLeaf (ρL e₁) (ρR e₁) Lt)) V V′
    → onlyLeafS d le₀ (sdesc Xs₁ Ys₁ c₁) k w′
        (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) V V′
  writeT e k r = from (onlyLeafS-ren d le₀ (ρL e₁) (ρR e₁) c₀ k _ _ _) r

  sealEntryO : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {σt : Δ′ ⇒ˢ storeR w}
    → SealI d s w₁ (m-left {Φ = only Φ} {X = zero}) β
        (extOnlyI (＇ β) Ls (δt ↑ᴵ e₁))
        (extOnlyI (repL Xs c) Lt δt ↑ᴵ e₁) (σt ↑ˢ e₁)
  sealEntryO = sRev , sCon
    where
    sRev : ∀ {w′} (e : w′ ⊒ w₁) {k} → 0 < k → k ≤ s → ∀ {Vl Vr}
      → leafRel d k w′ (transportLeaf (ρL e) (ρR e) Ls) Vl Vr
      → sealedL (toRenameᵗ (ρL e) β)
          (renameᵗ (toRenameᵗ (ρL e))
            (renameᵗ (toRenameᵗ (ρL e₁)) (repL Xs c)))
          (leafRel d (onlyStage d k) w′ (transportLeaf (ρL e) (ρR e)
            (transportLeaf (ρL e₁) (ρR e₁) Lt))) Vl Vr
    sRev {w′} e {k} pos le r =
      sealedL-map (varβ e β) (repβ e) (readT e (onlyStage d k))
        (onlyS→ d le₀ Xs₁ Ys₁ c₁ β (onlyStage d k) w′ (id↪ᵗ ∘↪ ρL e)
          (id↪ᵗ ∘↪ ρR e) (readE e k pos (≤-trans le s≤n) r))

    sCon : ∀ {w′} (e : w′ ⊒ w₁) {k} → 0 < k → onlyBelow d k s
      → (sp : Spot (toRenameᵗ (ρL e) β)) → ∀ {Wl Vr}
      → leafRel d k w′ (transportLeaf (ρL e) (ρR e)
          (transportLeaf (ρL e₁) (ρR e₁) Lt)) Wl Vr
      → leafRel d k w′ (transportLeaf (ρL e) (ρR e) Ls)
          (Wl ⟨ sealᶜ sp (renameᵗ (toRenameᵗ (ρL e))
                  (renameᵗ (toRenameᵗ (ρL e₁)) (repL Xs c))) ⟩) Vr
    sCon {w′} e {k} pos lt sp {Wl} {Vr} r =
      writeE e k pos (≤-trans (onlyBelow-≤ d lt) s≤n) {V = Sl} {V′ = Vr}
        (onlyS← d le₀ Xs₁ Ys₁ c₁ β (onlyStage d k) w′ (id↪ᵗ ∘↪ ρL e)
          (id↪ᵗ ∘↪ ρR e) {V = Sl} {V′ = Vr}
          ((sym (varβ e β) , sym (repβ e)) ,
            writeT e (onlyStage d k)
              (onlyLeafS-down d le₀ c₀ (onlyStage-≤ d k) w′ _ _ r)))
      where
      Sl = Wl ⟨ sealᶜ sp (renameᵗ (toRenameᵗ (ρL e))
                  (renameᵗ (toRenameᵗ (ρL e₁)) (repL Xs c))) ⟩

------------------------------------------------------------------------
-- The instances
------------------------------------------------------------------------

-- both sides allocate, and the left's new store variable has the tag t
tagsLRT : (w : World) (A : Ty (storeR w)) → Tag (suc (ΔL w)) (ΔRᴬ w A)
  → TyVar (suc (ΔL w)) → Tag (suc (ΔL w)) (ΔRᴬ w A)
tagsLRT w A t zero = t
tagsLRT w A t (suc X) = renameTag wk↪ᵗ (ρᴬ w A) (tag w X)

okBindLRT : ∀ (w : World) (T : Ty (ΔL w)) (A : Ty (storeR w)) t X
  → tagsLRT w A t (toRenameᵗ (embedᶜˢ (bind T ∷ [])) X)
    ≡ renameTag (embedᶜˢ (bind T ∷ [])) (ρᴬ w A) (tag w X)
okBindLRT w T A t X =
  trans (cong (tagsLRT w A t) (embed-var T X))
    (sym (cong (λ ρ → renameTag ρ (ρᴬ w A) (tag w X)) (embed-bind T)))

worldLRT : (w : World) (A : Ty (storeR w)) → Tag (suc (ΔL w)) (ΔRᴬ w A)
  → World
worldLRT w A t =
  mkWorld (suc (ΔL w)) (ΔRᴬ w A) (tagsLRT w A t) (suc (storeR w)) (preᴬ w A)
    (applyStores (bind A ∷ []) (ΣR w))

extLRT : ∀ (w : World) (T : Ty (ΔL w)) (A : Ty (storeR w)) t
  → worldLRT w A t ⊒ w
extLRT w T A t =
  stepExt {w = w} (bind T ∷ []) (bind A ∷ []) (stᴬ w A) (tagsLRT w A t)
    (okBindLRT w T A t)

-- `Λ⊑Λ`: both sides allocate and reveal; the body, related with the
-- bound variable's store entry, gives the `∀⊑∀` clause's relation at
-- the sealed descriptor `sdesc Xs Ys c`, one stage below the clause's.
-- The left's new store variable has the tag t (the fundamental lemma's
-- choice; a left `gen` against a right `gen` takes its entry, tagged by
-- the right's new store variable)
module LamPair (d : Dir) (s : ℕ) {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    (p : pair Φ ⊢ A ⊑ B) (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σ : Δ′ ⇒ˢ storeR w} (fδ : FreshI Φ d s both w δ σ)
    (pre : PreB w (δr δ) σ (`∀ B))
    (Xs : List (TyVar (ΔL w))) (Ys : List (Wrap (ΔR w)))
    (c : Desc (ΔL w) (ΔR w)) (wf : WFDesc c) {Tr : Ty (storeR w)}
    (hTr : repR Ys c ≡ ιT w Tr) (t : Tag (suc (ΔL w)) (ΔRᴬ w Tr))
    where

  Tl = repL Xs c
  e₁ = extLRT w Tl Tr t
  w₁ = worldLRT w Tr t

  -- the bound variable's store entry, and the clause's leaf
  Ls = syn (seals zero (map (renameVar (ρL e₁)) Xs)
             (rseal (toRenameᵗ (ιʷ w₁) zero) ∷ map (renameWrap (ρR e₁)) Ys)
             (renameDesc (ρL e₁) (ρR e₁) c))
  Lt = sem (leafBelowS d (≤′-refl {suc s}) (sdesc Xs Ys c))

  δβ = extPairI (＇ zero) (ιT w₁ (＇ zero)) Ls (δ ↑ᴵ e₁)
  δg = extPairI Tl (ιT w Tr) Lt δ ↑ᴵ e₁
  σβ = ＇ zero •ˢ (σ ↑ˢ e₁)
  σg = (Tr •ˢ σ) ↑ˢ e₁
  BtL = substᵗ (extsᵗ (δl δ)) A
  BtR = substᵗ (extsᵗ σ) B

  private
    hβ : ConvI d s both w₁ (m-pair {Φ = pair Φ} ↔-here zero) zero δβ δg σβ σg
    hβ = ConvI-newP e₁ (new-bind Tl) {Ls = Ls} {Lt = Lt} {Tl = Tl}
      {Tr = Tr} (new-bind Tr) ≤-refl fδ good-syn
      (leafBelowS-good d (≤′-refl {suc s}) (sdesc Xs Ys c))
      (proj₁ (oracle-all d (suc s)) (≤′-refl {suc s}) ≤-refl
        (sdesc Xs Ys c) wf Tr hTr)
      (SealEntryP.sealEntryP d s e₁ Xs Ys c zero zero {Φ = Φ} {δt = δ}
        {σt = σ} hTr)
      (bind-Σ (ΣR w) Tr)

    psβ : PreS w₁ δβ δg σβ σg B
    psβ = PreB-ext B (PreB-↑ pre e₁) (＇ zero) ,ᵖ
      PreB-↑ (PreB-ext B pre Tr) e₁

    mβ : CMode (pair Φ) zero (ΔL w₁) (storeR w₁)
    mβ = m-pair ↔-here zero

    K : ∀ {w₃} (e₃ : w₃ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p w₃ (δβ ↑ᴵ e₃) Ql Qr
      → ℰ d k p w₃ (δg ↑ᴵ e₃)
          (mplug (renameMFrame (ρL e₃)
            (just (cast (rev (sealₛ zero) (⇑ᵗ Tl) BtL)))) Ql)
          (mplug (renameMFrame (ρS e₃)
            (just (cast (rev (sealₛ zero) (⇑ᵗ Tr) BtR)))) Qr)
    K e₃ {k} k≤s {Ql} {Qr} ql qr q =
      ℰᵍ-≡
        (trans (revRen e₃ mβ (sealₛ zero) δβ δg Ql A)
          (⟨rev⟩-ren (ρL e₃) refl (sealₛ zero) (shift-ty Tl Tl)
            (open0 Tl (δl δ) A)))
        (trans (revM-↑ e₃ (rconv-↑ (ρL e₃) (ρS e₃) mβ σg) (sealₛ zero)
                 σβ Qr B)
          (⟨rev⟩-ren (ρS e₃) refl (sealₛ zero) (shift-ty Tr Tr)
            (open0 Tr σ B)))
        (revC d p (ConvI-↑ e₃ hβ) (renₛ (ρL e₃) (sealₛ zero))
          (RS-↑ (ρS e₃) (rconv-↑ (ρL e₃) (ρS e₃) mβ σg) (sealₛ zero))
          (PreM-just refl (PreS-↑ psβ e₃)) k≤s ql qr q)

  lamPair : ∀ {Ml Mr} → ℰ d s p w₁ δβ Ml Mr
    → ℰ d s p w₁ δg (Ml ⟨ rev (sealₛ zero) (⇑ᵗ Tl) BtL ⟩)
        (Mr ⟨ rev (sealₛ zero) (⇑ᵗ Tr) BtR ⟩)
  lamPair r =
    ℰ-bind₂ d s p p w₁ {δ₁ = δβ} {δ₂ = δg}
      (just (cast (rev (sealₛ zero) (⇑ᵗ Tl) BtL)))
      (just (cast (rev (sealₛ zero) (⇑ᵗ Tr) BtR))) r K

-- the conversion lemma in mode left at a left-only binder's reveal,
-- with slack g: the stage may exceed the conversion's bound by g
RevL : Dir → ℕ → RK → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → only Φ ⊢ A ⊑ B
  → Set₁
RevL d g rk {Φ = Φ} {A} {B} p =
  ∀ {N w₂ α δs δt σs σt}
  → ConvI d N rk w₂ (m-left {Φ = only Φ} {X = zero}) α δs δt σs σt
  → (s : Spot α) → PreM w₂ nothing δs δt σs σt B
  → ∀ {k} → k ≤ g + N → ∀ {Ql Qr} → Value Ql → Value Qr
  → 𝒱 d k p w₂ δs Ql Qr
  → ℰ d k p w₂ δt (Ql ⟨ rev s (δl δt zero) (substᵗ (δl δs) A) ⟩) Qr

-- no slack: the main conversion lemma
revL₀ : ∀ d rk {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : only Φ ⊢ A ⊑ B)
  → RevL d 0 rk p
revL₀ d rk p h s pm le ql qr q = revC d p h s tt pm le ql qr q

-- slack 1: in `≻` at a body into `★` (the guarded clause,
-- notes/logrel-dgg.md, F2)
revL₁ : ∀ rk {Δ Δ′} {Φ : Corr Δ Δ′} {A} → NonVar A
  → (p : only Φ ⊢ A ⊑ ★) → RevL ≻ 1 rk p
revL₁ rk a p h s pm le ql qr q = rev★G p a h s le ql qr q

-- the left allocates a store variable whose tag is t
tagsLE : (w : World) → Tag (suc (ΔL w)) (ΔR w)
  → TyVar (suc (ΔL w)) → Tag (suc (ΔL w)) (ΔR w)
tagsLE w t zero = t
tagsLE w t (suc X) = renameTag wk↪ᵗ id↪ᵗ (tag w X)

okBindLE : ∀ (w : World) (T : Ty (ΔL w)) t X
  → tagsLE w t (toRenameᵗ (embedᶜˢ (bind T ∷ [])) X)
    ≡ renameTag (embedᶜˢ (bind T ∷ [])) id↪ᵗ (tag w X)
okBindLE w T t X =
  trans (cong (tagsLE w t) (embed-var T X))
    (sym (cong (λ ρ → renameTag ρ id↪ᵗ (tag w X)) (embed-bind T)))

worldLE : (w : World) → Tag (suc (ΔL w)) (ΔR w) → World
worldLE w t =
  mkWorld (suc (ΔL w)) (ΔR w) (tagsLE w t) (storeR w) (pre w) (ΣR w)

extLE : ∀ (w : World) (T : Ty (ΔL w)) t → worldLE w t ⊒ w
extLE w T t =
  stepExt {w = w} (bind T ∷ []) [] (done refl) (tagsLE w t)
    (okBindLE w T t)

-- a left-only `Λ`: the left allocates the store variable β := Tl, with
-- tag t, and reveals it; the right does not move.  The clause's leaf is
-- bounded by n (by le₀); the conversion's bound is N ≤ n, and the body
-- is read at stages up to g + N (slack g, `RevL`: g = 0 for `allOnly`,
-- g = 1 for the guarded clause into `★` in `≻`, whose leaf is bounded
-- one below the stage).  The fundamental lemma and the cast lemma's
-- left `gen` take for t β's entry, `(nothing , seals β Xs [] c)`: an
-- argument at X is concealed by β and injected by `β!`, and `★` reads
-- β's tag (notes/logrel-dgg.md, "The left cast alone").
module LamOnly (d : Dir) (g : ℕ) {N n M : ℕ} (N≤n : N ≤ n) (le₀ : n ≤′ M)
    {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : only Φ ⊢ A ⊑ B) {rk}
    (revL : RevL d g rk p) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {σ : Δ′ ⇒ˢ storeR w}
    (fδ : FreshI Φ d N rk w δ σ)
    (Xs : List (TyVar (ΔL w))) (Ys : List (Wrap (ΔR w)))
    (c : Desc (ΔL w) (ΔR w)) (t : Tag (suc (ΔL w)) (ΔR w))
    where

  Tl = repL Xs c
  e₁ = extLE w Tl t
  w₁ = worldLE w t

  Ls = syn (seals zero (map (renameVar (ρL e₁)) Xs)
             (map (renameWrap (ρR e₁)) Ys) (renameDesc (ρL e₁) (ρR e₁) c))
  Lt = sem (onlyLeafS d le₀ (sdesc Xs Ys c))

  δβ = extOnlyI (＇ zero) Ls (δ ↑ᴵ e₁)
  δg = extOnlyI Tl Lt δ ↑ᴵ e₁
  BtL = substᵗ (extsᵗ (δl δ)) A

  private
    hβ : ConvI d N rk w₁ (m-left {Φ = only Φ} {X = zero}) zero δβ δg
      (σ ↑ˢ e₁) (σ ↑ˢ e₁)
    hβ = ConvI-newO e₁ (new-bind Tl) {Ls = Ls} {Lt = Lt} {Tl = Tl} ≤-refl
      fδ good-syn (onlyLeafS-good d le₀ (sdesc Xs Ys c))
      (proj₂ (oracle-all d n) le₀ ≤-refl (sdesc Xs Ys c))
      (SealEntryO.sealEntryO d N≤n le₀ e₁ Xs Ys c zero {Φ = Φ} {δt = δ}
        {σt = σ})

    K : ∀ {w₃} (e₃ : w₃ ⊒ w₁) {k} → k ≤ g + N → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p w₃ (δβ ↑ᴵ e₃) Ql Qr
      → ℰ d k p w₃ (δg ↑ᴵ e₃)
          (mplug (renameMFrame (ρL e₃)
            (just (cast (rev (sealₛ zero) (⇑ᵗ Tl) BtL)))) Ql) Qr
    K e₃ {k} k≤ {Ql} {Qr} ql qr q =
      ℰᵍ-≡
        (trans (revRen e₃ (m-left {Φ = only Φ} {X = zero}) (sealₛ zero)
                 δβ δg Ql A)
          (⟨rev⟩-ren (ρL e₃) refl (sealₛ zero) (shift-ty Tl Tl)
            (open0 Tl (δl δ) A)))
        refl
        (revL (ConvI-↑ e₃ hβ) (renₛ (ρL e₃) (sealₛ zero))
          (PreM-nothing refl refl) k≤ ql qr q)

  lamOnly : ∀ {s} → s ≤ g + N → ∀ {Ml Mr} → ℰ d s p w₁ δβ Ml Mr
    → ℰ d s p w₁ δg (Ml ⟨ rev (sealₛ zero) (⇑ᵗ Tl) BtL ⟩) Mr
  lamOnly {s} s≤ r =
    ℰ-bind₂ d s p p w₁ {δ₁ = δβ} {δ₂ = δg}
      (just (cast (rev (sealₛ zero) (⇑ᵗ Tl) BtL))) nothing r
      (λ e₃ k≤ → K e₃ (≤-trans k≤ s≤))
