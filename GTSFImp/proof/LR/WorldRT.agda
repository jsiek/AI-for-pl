module proof.LR.WorldRT where

-- File Charter:
--   * The runtime world of the graduality relation
--     (notes/merged-relation.md, Section 13.1): from a runtime store
--     Σ, a world whose left store and right store are Σ, each name its
--     own right partner, and each name's tag its natural entry (`natW`).
--   * The natural entries (`ents`): a name α bound to A has the entry
--     `seals α [] [ rseal α ] (desc (reflᵖ A) env envR)`, whose
--     environment gives the older names their own entries (recursion on
--     the store), so that its payloads are read at A as the older names
--     read.  A name an enclosing `Λ` binds (`store-lift`) has an entry
--     no conversion reads.
--   * An entry of that form satisfies the conversion lemma's hypothesis
--     `SealB` (`natSeal`), in any world whose interpretation reads the
--     environment's variables as the entry's descriptor does, along a
--     correspondence renaming (`RenI`); the natural entries do, in every
--     future of the runtime world (`natRen`).
--   * The runtime interpretation (`δΣ`) satisfies the fundamental lemma's
--     `FundI` and the conversion lemma's `BoundI` (`natFund`,
--     `natBound`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Unit using (tt)
import Data.Vec
open import Data.Vec using (Vec; lookup; tabulate) renaming ([] to []ᵛ)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Types
open import TyStore using (TyStore; _∋_⦂_; store-empty; store-lift;
  store-bind; Z∋; S-lift∋; S-bind∋)
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ)
open import Conversion using (seal)
open import CastTerms using (Term; Value; _↓_; `_; ƛ_; _·_; Λ_;
  _⦂∀_[_]; $; _⊕[_]_; _⟨_⟩; _↑_; blame)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst using (toRename-id-eq; toRename-wk-eq)
open import proof.LR.CastSubst using (subst-varᵗ)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone
open import proof.LR.SubstLemma using (_⇔_; iff; to; from; ⇔-trans;
  𝒱-ren; RenI;
  rl≡; rr≡; rleaf; RenI-transport)
open import proof.LR.PrecisionSubst using (CRen; ρl; ρr; ren↔; renOnly;
  wk-pairᴿ; renᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.ConvBase using (sealedL; sealedR; sealedL-map;
  ↔-functional)
open import proof.LR.ConvLemma using (ιT; sealedRᴿ; sealedRᴿ→;
  sealedRᴿ-map; peelSR→; peelSR←)
open import proof.LR.ConvLambda using (later-∷)
open import proof.LR.CompatBase using (entryTy-ren; RSealed-ren)
open import proof.LR.Semantic using (FundI; ent; δl≡; δr≡; leaf≡; tagP;
  tagO; entL; rsealP; noOrphan)
open import proof.LR.ConvRT using (SealB; readS; writeS; BoundI; goodB;
  lB; rB; ΣB; sealB)

private
  variable
    Δ : TyCtx

------------------------------------------------------------------------
-- Correspondence renamings, composed
------------------------------------------------------------------------

_∘ᴿ_ : ∀ {Δ₁ Δ₁′ Δ₂ Δ₂′ Δ₃ Δ₃′} {Ψ₁ : Corr Δ₁ Δ₁′} {Ψ₂ : Corr Δ₂ Δ₂′}
    {Ψ₃ : Corr Δ₃ Δ₃′}
  → CRen Ψ₂ Ψ₃ → CRen Ψ₁ Ψ₂ → CRen Ψ₁ Ψ₃
ρl (R₂ ∘ᴿ R₁) X = ρl R₂ (ρl R₁ X)
ρr (R₂ ∘ᴿ R₁) Y = ρr R₂ (ρr R₁ Y)
ren↔ (R₂ ∘ᴿ R₁) x = ren↔ R₂ (ren↔ R₁ x)
renOnly (R₂ ∘ᴿ R₁) o = renOnly R₂ (renOnly R₁ o)

module _ {Δ₁ Δ₁′ Δ₂ Δ₂′ Δ₃ Δ₃′ ΘL ΘR} {Ψ₁ : Corr Δ₁ Δ₁′}
    {Ψ₂ : Corr Δ₂ Δ₂′} {Ψ₃ : Corr Δ₃ Δ₃′} {R₁ : CRen Ψ₁ Ψ₂}
    {R₂ : CRen Ψ₂ Ψ₃} {δ₁ : Interp Δ₁ Δ₁′ ΘL ΘR}
    {δ₂ : Interp Δ₂ Δ₂′ ΘL ΘR} {δ₃ : Interp Δ₃ Δ₃′ ΘL ΘR} where

  RenI-∘ : RenI R₁ δ₁ δ₂ → RenI R₂ δ₂ δ₃ → RenI (R₂ ∘ᴿ R₁) δ₁ δ₃
  rl≡ (RenI-∘ h₁ h₂) X = trans (rl≡ h₁ X) (rl≡ h₂ (ρl R₁ X))
  rr≡ (RenI-∘ h₁ h₂) Y = trans (rr≡ h₁ Y) (rr≡ h₂ (ρr R₁ Y))
  rleaf (RenI-∘ h₁ h₂) X = ≈ˡ-trans (rleaf h₁ X) (rleaf h₂ (ρl R₁ X))

RenI-resp : ∀ {Δ₁ Δ₁′ Δ₂ Δ₂′ ΘL ΘR} {Ψ₁ : Corr Δ₁ Δ₁′} {Ψ₂ : Corr Δ₂ Δ₂′}
    {R : CRen Ψ₁ Ψ₂} {δ₁ δ₁′ : Interp Δ₁ Δ₁′ ΘL ΘR}
    {δ₂ : Interp Δ₂ Δ₂′ ΘL ΘR}
  → δ₁ ≈ᴵ δ₁′ → RenI R δ₁ δ₂ → RenI R δ₁′ δ₂
rl≡ (RenI-resp e h) X = trans (sym (δl≡ e X)) (rl≡ h X)
rr≡ (RenI-resp e h) Y = trans (sym (δr≡ e Y)) (rr≡ h Y)
rleaf (RenI-resp e h) X = ≈ˡ-trans (≈ˡ-sym (leaf≈ e X)) (rleaf h X)

-- a renaming between reflexive correspondences renames both sides alike
diag-ρ : ∀ {j} (ρ : CRen (diag j) (diag Δ)) X → ρr ρ X ≡ ρl ρ X
diag-ρ ρ X = sym (↔-functional (diag∋ (ρl ρ X)) (ren↔ ρ (diag∋ X)))

-- every derivation between two copies of R is the reflexive one
𝒱-at : ∀ d k w {δ : Interp Δ Δ (ΔL w) (ΔR w)} {T T′ R}
    (p : diag Δ ⊢ T ⊑ T′) → T ≡ R → T′ ≡ R → ∀ {V V′}
  → 𝒱 d k p w δ V V′ ⇔ 𝒱 d k (reflᵖ R) w δ V V′
𝒱-at d k w {δ} p refl refl {V} {V′} =
  iff (subst (λ q → 𝒱 d k q w δ V V′) (⊑-unique p (reflᵖ _)))
      (subst (λ q → 𝒱 d k q w δ V V′) (⊑-unique (reflᵖ _) p))

------------------------------------------------------------------------
-- An entry sealed by its name on both sides
------------------------------------------------------------------------

module _ {Δ₀ Δ₀′} {Φ₀ : Corr Δ₀ Δ₀′} {T T′} (q : Φ₀ ⊢ T ⊑ T′) where

  entry→ : ∀ d k w {α α′} {env : Vec (Entry (ΔL w) (ΔR w)) Δ₀}
      {envR : Vec (Ty (ΔR w)) Δ₀′} {Vl Vr}
    → entry d (suc k) w (seals α [] (rseal α′ ∷ []) (desc q env envR)) Vl Vr
    → sealedL α (leftTy (desc q env envR))
        (sealedRᴿ (ιʷ w) α′ (rightTy (desc q env envR))
          (𝒱 d k q w (envI env envR))) Vl Vr
  entry→ d k w {α′ = α′} {env} {envR} {Vl = V ↓ s} {Vr} (is , r) =
    is , peelSR→ {ι = ιʷ w} {Ys = []} {c = desc q env envR}
           (subst (λ g → peelL d (suc k) w g [] (rseal α′ ∷ [])
                           (desc q env envR) V Vr)
             (later-∷ d (rseal α′) []) r)
  entry→ d k w {Vl = ` x} ()
  entry→ d k w {Vl = ƛ M} ()
  entry→ d k w {Vl = L · M} ()
  entry→ d k w {Vl = Λ M} ()
  entry→ d k w {Vl = L ⦂∀ C [ U ]} ()
  entry→ d k w {Vl = $ κ} ()
  entry→ d k w {Vl = L ⊕[ op ] M} ()
  entry→ d k w {Vl = W ⟨ c′ ⟩} ()
  entry→ d k w {Vl = M ↑ c′} ()
  entry→ d k w {Vl = blame} ()

  -- writing: the seals, and the contents one stage down
  entry← : ∀ d n w {α α′} {env : Vec (Entry (ΔL w) (ΔR w)) Δ₀}
      {envR : Vec (Ty (ΔR w)) Δ₀′} {β R β′ R′ Vl Vr}
    → β ≡ α → R ≡ leftTy (desc q env envR)
    → toRenameᵗ (ιʷ w) β′ ≡ α′
    → renameᵗ (toRenameᵗ (ιʷ w)) R′ ≡ rightTy (desc q env envR)
    → (∀ k → n ≡ suc k → 𝒱 d k q w (envI env envR) Vl Vr)
    → entry d n w (seals α [] (rseal α′ ∷ []) (desc q env envR))
        (Vl ↓ seal β R) (Vr ↓ seal β′ R′)
  entry← d n w {α′ = α′} {env} {envR} {Vl = Vl} {Vr} eβ eR eβ′ eR′ cont =
    (eβ , eR) ,
    subst (λ g → peelL d n w g [] (rseal α′ ∷ []) (desc q env envR) Vl
                   (Vr ↓ seal _ _))
      (sym (later-∷ d (rseal α′) []))
      ((eβ′ , eR′) , cnt n cont)
    where
    cnt : ∀ m → (∀ k → m ≡ suc k → 𝒱 d k q w (envI env envR) Vl Vr)
      → contents d m w later (desc q env envR) Vl Vr
    cnt zero f = tt
    cnt (suc k) f = f k refl

-- the left and right types of such an entry, and its contents
module NatAt {w} {ηL : Δ ↪ᵗ ΔL w} {ηR : Δ ↪ᵗ storeR w}
    {δ : Interp Δ Δ (ΔL w) (ΔR w)} {R} {j} {A₀ : Ty j}
    {env : Vec (Entry (ΔL w) (ΔR w)) j} {envR : Vec (Ty (ΔR w)) j}
    (ρ : CRen (diag j) (diag Δ)) where

  eLeft : (∀ Y → δl δ Y ≡ ＇ toRenameᵗ ηL Y) → R ≡ renameᵗ (ρl ρ) A₀
    → RenI ρ (envI env envR) δ
    → leftTy (desc (reflᵖ A₀) env envR) ≡ renameᵗ (toRenameᵗ ηL) R
  eLeft hL refl ri =
    trans (substᵗ-cong A₀ (λ i → trans (rl≡ ri i) (hL (ρl ρ i))))
      (trans (subst-varᵗ (λ i → toRenameᵗ ηL (ρl ρ i)) A₀)
        (sym (renameᵗ-comp (ρl ρ) (toRenameᵗ ηL) A₀)))

  eRight : (∀ Y → δr δ Y ≡ ιT w (＇ toRenameᵗ ηR Y))
    → R ≡ renameᵗ (ρl ρ) A₀ → RenI ρ (envI env envR) δ
    → rightTy (desc (reflᵖ A₀) env envR)
      ≡ renameᵗ (toRenameᵗ (ιʷ w)) (renameᵗ (toRenameᵗ ηR) R)
  eRight hR refl ri =
    trans (substᵗ-cong A₀ pw)
      (trans (subst-varᵗ ι∘ A₀)
        (trans (sym (renameᵗ-comp (ρl ρ) (λ Y → ι (toRenameᵗ ηR Y)) A₀))
          (sym (renameᵗ-comp (toRenameᵗ ηR) ι (renameᵗ (ρl ρ) A₀)))))
    where
    ι = toRenameᵗ (ιʷ w)
    ι∘ = λ i → ι (toRenameᵗ ηR (ρl ρ i))
    pw : ∀ i → lookup envR i ≡ ＇ ι∘ i
    pw i = trans (rr≡ ri i)
      (trans (hR (ρr ρ i))
        (cong (λ Y → ＇ ι (toRenameᵗ ηR Y)) (diag-ρ ρ i)))

  𝒱-nat : R ≡ renameᵗ (ρl ρ) A₀ → RenI ρ (envI env envR) δ
    → ∀ d k {V V′}
    → 𝒱 d k (reflᵖ A₀) w (envI env envR) V V′ ⇔ 𝒱 d k (reflᵖ R) w δ V V′
  𝒱-nat eR ri d k =
    ⇔-trans (𝒱-ren d k ρ (reflᵖ A₀) w ri)
      (𝒱-at d k w (renᵖ ρ (reflᵖ A₀)) (sym eR)
        (trans (renameᵗ-cong A₀ (diag-ρ ρ)) (sym eR)))

-- an entry sealed by the name ηL X, ηR X, whose descriptor is reflexive
-- at a preimage A₀ of R and whose environment δ reads along ρ, holds
-- exactly of values sealed at the name with contents related at R one
-- stage down
natSeal : ∀ {w} {ηL : Δ ↪ᵗ ΔL w} {ηR : Δ ↪ᵗ storeR w}
    {δ : Interp Δ Δ (ΔL w) (ΔR w)} {X R} {j} {A₀ : Ty j}
    {env : Vec (Entry (ΔL w) (ΔR w)) j} {envR : Vec (Ty (ΔR w)) j}
    (ρ : CRen (diag j) (diag Δ))
  → GoodI δ
  → (∀ Y → δl δ Y ≡ ＇ toRenameᵗ ηL Y)
  → (∀ Y → δr δ Y ≡ ιT w (＇ toRenameᵗ ηR Y))
  → leaf δ X ≡ syn (seals (toRenameᵗ ηL X) []
      (rseal (toRenameᵗ (ιʷ w) (toRenameᵗ ηR X)) ∷ [])
      (desc (reflᵖ A₀) env envR))
  → R ≡ renameᵗ (ρl ρ) A₀
  → RenI ρ (envI env envR) δ
  → SealB w ηL ηR δ X R
readS (natSeal {w = w} {ηL} {ηR} {δ} {X} {R} {A₀ = A₀} {env} {envR} ρ g hL hR
    eE eR ri) d k {Vl} {Vr} r =
  sealedL-map refl (eLeft ρ hL eR ri)
    (λ {W} {V} p → sealedRᴿ→ (ιʷ w)
      (sealedRᴿ-map refl (eRight ρ hR eR ri) (to (𝒱-nat ρ eR ri d k)) p))
    (entry→ (reflᵖ A₀) d k w
      (subst (λ L → leafRel d (suc k) w L Vl Vr) eE r))
  where
  open NatAt {w = w} {ηL} {ηR} {δ} {R} {A₀ = A₀} {env} {envR}
writeS (natSeal {w = w} {ηL} {ηR} {δ} {X} {R} {A₀ = A₀} {env} {envR} ρ g hL hR
    eE eR ri) d n {Vl} {Vr} vl vr q =
  subst (λ L → leafRel d n w L _ _) (sym eE)
    (entry← (reflᵖ A₀) d n w refl (sym (eLeft ρ hL eR ri)) refl
      (sym (eRight ρ hR eR ri))
      (λ k eq → from (𝒱-nat ρ eR ri d k)
        (𝒱-down d (subst (k ≤_) (sym eq) (n≤1+n k)) (reflᵖ R) w g q)))
  where
  open NatAt {w = w} {ηL} {ηR} {δ} {R} {A₀ = A₀} {env} {envR}

------------------------------------------------------------------------
-- The natural entries of a runtime store
------------------------------------------------------------------------

wkE : ∀ {m} → Entry m m → Entry (suc m) (suc m)
wkE = renameEntry wk↪ᵗ wk↪ᵗ

-- a name an enclosing `Λ` binds: no conversion seals it
liftE : ∀ {m} → Entry (suc m) (suc m)
liftE = seals zero [] (rseal zero ∷ []) (desc (★⊑★ {Φ = []}) []ᵛ []ᵛ)

-- a name bound to A: sealed by itself on both sides, its payloads
-- related at A, whose names are read by their own entries
ents : ∀ {m} → TyStore m → TyVar m → Entry m m
ents store-empty ()
ents (store-lift Σ) zero = liftE
ents (store-lift Σ) (suc X) = wkE (ents Σ X)
ents (store-bind Σ A) zero =
  seals zero [] (rseal zero ∷ [])
    (desc (reflᵖ A) (tabulate (λ i → wkE (ents Σ i)))
      (tabulate (λ i → ＇ suc i)))
ents (store-bind Σ A) (suc X) = wkE (ents Σ X)

-- the runtime interpretation: each name is itself, its leaf its entry
δΣ : ∀ {m} → TyStore m → Interp m m m m
δΣ Σ = interp (λ X → ＇ X) (λ Y → ＇ Y) (λ X → syn (ents Σ X))

-- the runtime world: each name its own right partner, its tag its entry
natW : ∀ {m} → TyStore m → World
natW {m} Σ = mkWorld m m (λ X → just X , ents Σ X) m pid Σ

entryTy-ents : ∀ {m} (Σ : TyStore m) X → entryTy (ents Σ X) ≡ ＇ X
entryTy-ents (store-lift Σ) zero = refl
entryTy-ents (store-lift Σ) (suc X) =
  trans (entryTy-ren wk↪ᵗ wk↪ᵗ (ents Σ X))
    (trans (cong (renameᵗ (toRenameᵗ wk↪ᵗ)) (entryTy-ents Σ X))
      (cong ＇_ (toRename-wk-eq X)))
entryTy-ents (store-bind Σ A) zero = refl
entryTy-ents (store-bind Σ A) (suc X) =
  trans (entryTy-ren wk↪ᵗ wk↪ᵗ (ents Σ X))
    (trans (cong (renameᵗ (toRenameᵗ wk↪ᵗ)) (entryTy-ents Σ X))
      (cong ＇_ (toRename-wk-eq X)))

rsealed-ents : ∀ {m} (Σ : TyStore m) X → RSealed (ents Σ X) (＇ X)
rsealed-ents (store-lift Σ) zero = rsealed
rsealed-ents (store-lift Σ) (suc X) =
  subst (RSealed (wkE (ents Σ X))) (cong ＇_ (toRename-wk-eq X))
    (RSealed-ren wk↪ᵗ wk↪ᵗ (rsealed-ents Σ X))
rsealed-ents (store-bind Σ A) zero = rsealed
rsealed-ents (store-bind Σ A) (suc X) =
  subst (RSealed (wkE (ents Σ X))) (cong ＇_ (toRename-wk-eq X))
    (RSealed-ren wk↪ᵗ wk↪ᵗ (rsealed-ents Σ X))

-- a bound name's entry: reflexive at a preimage of its binding, its
-- environment read as the runtime interpretation reads, along ρ
record NatE {m} (Σ : TyStore m) (X : TyVar m) (R : Ty m) : Set₁ where
  field
    {j} : ℕ
    A₀ : Ty j
    env : Vec (Entry m m) j
    envR : Vec (Ty m) j
    ρ : CRen (diag j) (diag m)
    eE : ents Σ X ≡ seals X [] (rseal X ∷ []) (desc (reflᵖ A₀) env envR)
    eR : R ≡ renameᵗ (ρl ρ) A₀
    ri : RenI ρ (envI env envR) (δΣ Σ)

open NatE

-- the older names, one store entry later
wkΣ : ∀ {m} {Σ : TyStore m} {Σ′ : TyStore (suc m)}
  → (∀ Y → ents Σ′ (suc Y) ≡ wkE (ents Σ Y))
  → RenI (wk-pairᴿ {Ψ = diag m}) (transportI wk↪ᵗ wk↪ᵗ (δΣ Σ)) (δΣ Σ′)
rl≡ (wkΣ h) Y = cong ＇_ (toRename-wk-eq Y)
rr≡ (wkΣ h) Y = cong ＇_ (toRename-wk-eq Y)
rleaf (wkΣ h) Y = syn≈ (sym (h Y))

natE-wk : ∀ {m} {Σ : TyStore m} {Σ′ : TyStore (suc m)} {X R B}
  → (∀ Y → ents Σ′ (suc Y) ≡ wkE (ents Σ Y)) → B ≡ ⇑ᵗ R
  → NatE Σ X R → NatE Σ′ (suc X) B
natE-wk {Σ = Σ} {Σ′} {X = X} h eq n = record
  { A₀ = A₀ n
  ; env = renameEntries wk↪ᵗ wk↪ᵗ (env n)
  ; envR = Data.Vec.map (renameᵗ (toRenameᵗ wk↪ᵗ)) (envR n)
  ; ρ = wk-pairᴿ ∘ᴿ ρ n
  ; eE = trans (h X)
      (trans (cong wkE (eE n))
        (cong (λ Z → seals Z [] (rseal Z ∷ [])
                       (desc (reflᵖ (A₀ n)) (renameEntries wk↪ᵗ wk↪ᵗ (env n))
                         (Data.Vec.map (renameᵗ (toRenameᵗ wk↪ᵗ)) (envR n))))
          (toRename-wk-eq X)))
  ; eR = trans eq (trans (cong ⇑ᵗ (eR n)) (renameᵗ-comp (ρl (ρ n)) suc _))
  ; ri = RenI-∘ (RenI-resp (envI-transport wk↪ᵗ wk↪ᵗ (env n) (envR n))
           (RenI-transport wk↪ᵗ wk↪ᵗ (ri n)))
           (wkΣ {Σ = Σ} {Σ′ = Σ′} h)
  }

natE : ∀ {m} {Σ : TyStore m} {X R} → Σ ∋ X ⦂ R → NatE Σ X R
natE (Z∋ {Σ = Σ} {A = A} eq) = record
  { A₀ = A
  ; env = tabulate (λ i → wkE (ents Σ i))
  ; envR = tabulate (λ i → ＇ suc i)
  ; ρ = wk-pairᴿ
  ; eE = refl
  ; eR = eq
  ; ri = r
  }
  where
  r : RenI (wk-pairᴿ {Ψ = diag _})
    (envI (tabulate (λ i → wkE (ents Σ i))) (tabulate (λ i → ＇ suc i)))
    (δΣ (store-bind Σ A))
  rl≡ r i =
    trans (cong entryTy (lookup∘tabulate (λ i′ → wkE (ents Σ i′)) i))
      (trans (entryTy-ren wk↪ᵗ wk↪ᵗ (ents Σ i))
        (trans (cong (renameᵗ (toRenameᵗ wk↪ᵗ)) (entryTy-ents Σ i))
          (cong ＇_ (toRename-wk-eq i))))
  rr≡ r i = lookup∘tabulate (λ i′ → ＇ suc i′) i
  rleaf r i = syn≈ (lookup∘tabulate (λ i′ → wkE (ents Σ i′)) i)
natE (S-lift∋ {Σ = Σ} x eq) =
  natE-wk {Σ = Σ} {Σ′ = store-lift Σ} (λ Y → refl) eq (natE x)
natE (S-bind∋ {Σ = Σ} {C = C} x eq) =
  natE-wk {Σ = Σ} {Σ′ = store-bind Σ C} (λ Y → refl) eq (natE x)

------------------------------------------------------------------------
-- The runtime interpretation's hypotheses
------------------------------------------------------------------------

-- the right store variable of a name, in a future of the runtime world
natR : ∀ {m} (Σ : TyStore m) {w′} (e : w′ ⊒ natW Σ) (X : TyVar m)
  → toRenameᵗ (ρR e) X ≡ toRenameᵗ (ιʷ w′) (toRenameᵗ (ρS e ∘↪ id↪ᵗ) X)
natR Σ {w′} e X =
  trans (cong (toRenameᵗ (ρR e)) (sym (toRename-id-eq X)))
    (trans (coh e X)
      (cong (λ η → toRenameᵗ (ιʷ w′) (toRenameᵗ η X))
        (sym (∘↪-idʳ (ρS e)))))

natL : ∀ {m} {Θ} (π : m ↪ᵗ Θ) (X : TyVar m)
  → toRenameᵗ π X ≡ toRenameᵗ (π ∘↪ id↪ᵗ) X
natL π X = cong (λ η → toRenameᵗ η X) (sym (∘↪-idʳ π))

natBound : ∀ {m} (Σ : TyStore m)
  → BoundI Σ (natW Σ) id↪ᵗ id↪ᵗ (δΣ Σ)
goodB (natBound Σ) X = good-syn
lB (natBound Σ) X = cong ＇_ (sym (toRename-id-eq X))
rB (natBound Σ) Y =
  cong ＇_ (sym (trans (toRename-id-eq _) (toRename-id-eq Y)))
ΣB (natBound Σ) = StoreRen-id
sealB (natBound Σ) {X} {R} x {w′} e =
  natSeal (ρ n) (GoodI-↑ {δ = δΣ Σ} (λ Y → good-syn) e)
    (λ Y → cong ＇_ (natL (ρL e) Y)) (λ Y → cong ＇_ (natR Σ e Y))
    (cong syn (trans (cong (renameEntry (ρL e) (ρR e)) (eE n))
      (cong₂ (λ Z Z′ → seals Z [] (rseal Z′ ∷ [])
                         (desc (reflᵖ (A₀ n))
                           (renameEntries (ρL e) (ρR e) (env n))
                           (Data.Vec.map (renameᵗ (toRenameᵗ (ρR e)))
                             (envR n))))
        (natL (ρL e) X) (natR Σ e X))))
    (eR n)
    (RenI-resp (envI-transport (ρL e) (ρR e) (env n) (envR n))
      (RenI-transport (ρL e) (ρR e) (ri n)))
  where
  n = natE x

-- diag pairs each variable with itself only
diag-only : ∀ {Θ} {X : TyVar Θ} → diag Θ ∋ X only → ⊥
diag-only {suc Θ} (only-pair o) = diag-only o

diag-orphan : ∀ {Θ} {Y : TyVar Θ} → diag Θ ∋ Y orphan → ⊥
diag-orphan {suc Θ} (orph-pair o) = diag-orphan o

diag-↔ : ∀ {Θ} {X Y : TyVar Θ} → diag Θ ∋ X ↔ Y → Y ≡ X
diag-↔ {X = X} x = sym (↔-functional (diag∋ X) x)

natFund : ∀ {m} (Σ : TyStore m)
  → FundI (diag m) (natW Σ) id↪ᵗ id↪ᵗ (δΣ Σ)
ent (natFund Σ) X = ents Σ X
δl≡ (natFund Σ) X = cong ＇_ (sym (toRename-id-eq X))
δr≡ (natFund Σ) Y =
  cong ＇_ (sym (trans (toRename-id-eq _) (toRename-id-eq Y)))
leaf≡ (natFund Σ) X = refl
tagP (natFund Σ) {X} x with diag-↔ x
tagP (natFund Σ) {X} x | refl =
  cong₂ (λ Z E → just Z , E)
    (sym (toRename-id-eq (toRenameᵗ id↪ᵗ X)))
    (cong (ents Σ) (toRename-id-eq X))
tagO (natFund Σ) o = ⊥-elim (diag-only o)
entL (natFund Σ) X =
  trans (entryTy-ents Σ X) (cong ＇_ (sym (toRename-id-eq X)))
rsealP (natFund Σ) {X} x with diag-↔ x
rsealP (natFund Σ) {X} x | refl =
  subst (RSealed (ents Σ X))
    (cong ＇_ (sym (trans (toRename-id-eq _) (toRename-id-eq X))))
    (rsealed-ents Σ X)
noOrphan (natFund Σ) o = diag-orphan o
