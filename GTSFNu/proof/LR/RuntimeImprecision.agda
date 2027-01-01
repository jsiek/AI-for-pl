module proof.LR.RuntimeImprecision where

-- File Charter:
--   * Runtime imprecision: imprecision with rules for runtime names.  Raw
--     derivations (`RImp`, `Entry`) carry the types of their seals, and a
--     separate judgment `D ⦂ A ⊑ᴿ B` types them.
--   * A derivation is a closure `clo p δ` (an imprecision derivation p
--     with an interpretation δ of its variables), a chosen relation
--     `atom`, or one of these behind right seals (`sealᴿ`) and right tags
--     (`tagᴿ`).  An entry is a derivation behind one left seal (`sealᴸ`).
--   * An interpretation (`Interp`) is data: an entry for each left
--     variable and a type for each right variable.
--   * Example: `sealᴸ α ℕ (sealᴿ (clo ι⊑ι closedI) β ℕ)` relates
--     `3 ⟨ α ♯ ℕ ⟩` to `3 ⟨ β ♯ ℕ ⟩`.
--   * An atom (`AtomRel`) is any `Set`-valued relation that does not read
--     the world; free theorems use it.  So derivations and the relation
--     are in `Set₁`, with no impredicative universe
--     (notes/one-relation.md).

import Data.Fin as Fin
open import Data.Nat using (zero; suc; ℕ)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Vec using (Vec; lookup; []; _∷_)
import Data.Vec as Vec
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans;
  cong; cong₂; subst; subst₂)
open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; _∘↪_)
open import Data.Fin using () renaming (zero to fzero)
open import Data.List using ([]; _∷_; map)
open import Data.Vec using (Vec; lookup) renaming ([] to []ᵛ; _∷_ to _∷ᵛ_)
open import CastTerms using (Term; renameᵗᵐ)
open import proof.LR.Precision
open import proof.LR.StoreSteps using (renameVar-id; renameVar-∘; renameTy-id;
  renameTy-∘; map-renameTy-id; map-renameTy-∘; ∘↪-idˡ; ∘↪-assoc)

------------------------------------------------------------------------
-- Derivations and entries
------------------------------------------------------------------------

-- the empty type one level up: the relation is `Set₁`-valued, since it
-- quantifies over entries, which hold `Set`-valued relations
data ⊥₁ : Set₁ where

-- a relation chosen for a new name's payloads: any `Set`-valued relation
-- between left and right terms, at every future of the stores Θ and Θ′
-- it was chosen at (ρl, ρr embed them; ι is the right store in the right
-- scope), kept by extension and closed downward in the stage.  It does
-- not read the world's tags, so a world can store it.
record AtomRel (Θ Θ′ : TyCtx) : Set₁ where
  field
    atomRel : ∀ {ΔL ΘR ΔR} → Θ ↪ᵗ ΔL → Θ′ ↪ᵗ ΔR → ΘR ↪ᵗ ΔR
      → ℕ → Term ΔL → Term ΘR → Set
    atomMono : ∀ {ΔL ΘR ΔR ΔL′ ΘR′ ΔR′}
        {ρl : Θ ↪ᵗ ΔL} {ρr : Θ′ ↪ᵗ ΔR} {ι : ΘR ↪ᵗ ΔR}
        (πL : ΔL ↪ᵗ ΔL′) (πR : ΔR ↪ᵗ ΔR′) (πS : ΘR ↪ᵗ ΘR′)
        {ι′ : ΘR′ ↪ᵗ ΔR′}
      → (∀ X → toRenameᵗ πR (toRenameᵗ ι X)
                ≡ toRenameᵗ ι′ (toRenameᵗ πS X))
      → ∀ {k V V′} → atomRel ρl ρr ι k V V′
      → atomRel (πL ∘↪ ρl) (πR ∘↪ ρr) ι′ k (renameᵗᵐ πL V) (renameᵗᵐ πS V′)
    atomDown : ∀ {ΔL ΘR ΔR} {ρl : Θ ↪ᵗ ΔL} {ρr : Θ′ ↪ᵗ ΔR}
        {ι : ΘR ↪ᵗ ΔR} {k V V′}
      → atomRel ρl ρr ι (suc k) V V′ → atomRel ρl ρr ι k V V′

open AtomRel public

------------------------------------------------------------------------
-- Raw derivations
------------------------------------------------------------------------

mutual
  data RImp (ΔL ΔR : TyCtx) : Set₁ where
    -- an imprecision derivation, its variables interpreted
    clo : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
      → Φ ⊢ A ⊑ A′ → Interp Δ Δ′ ΔL ΔR → RImp ΔL ΔR
    -- a chosen relation
    atom : ∀ {Θ Θ′} → Ty Θ → Ty Θ′ → AtomRel Θ Θ′
      → Θ ↪ᵗ ΔL → Θ′ ↪ᵗ ΔR → RImp ΔL ΔR
    -- the right value is sealed at β, its contents of type B
    sealᴿ : RImp ΔL ΔR → TyVar ΔR → Ty ΔR → RImp ΔL ΔR
    -- the right value is tagged at β
    tagᴿ : RImp ΔL ΔR → TyVar ΔR → RImp ΔL ΔR

  -- the left value is sealed at α, its contents of type A
  record Entry (ΔL ΔR : TyCtx) : Set₁ where
    inductive
    eta-equality
    constructor sealᴸ
    field
      name : TyVar ΔL
      conTy : Ty ΔL
      content : RImp ΔL ΔR

  record Interp (Δ Δ′ ΔL ΔR : TyCtx) : Set₁ where
    inductive
    eta-equality
    constructor interp
    field
      entries : Vec (Entry ΔL ΔR) Δ
      rights : Vec (Ty ΔR) Δ′

open Entry public
open Interp public

leaf : ∀ {Δ Δ′ ΔL ΔR} → Interp Δ Δ′ ΔL ΔR → TyVar Δ → Entry ΔL ΔR
leaf δ = lookup (entries δ)

δr : ∀ {Δ Δ′ ΔL ΔR} → Interp Δ Δ′ ΔL ΔR → Δ′ ⇒ˢ ΔR
δr δ = lookup (rights δ)

entryTy : ∀ {ΔL ΔR} → Entry ΔL ΔR → Ty ΔL
entryTy e = ＇ name e

δl : ∀ {Δ Δ′ ΔL ΔR} → Interp Δ Δ′ ΔL ΔR → Δ ⇒ˢ ΔL
δl δ X = entryTy (leaf δ X)

-- the entry behind a right tag: the tag of a paired left name
tagE : ∀ {ΔL ΔR} → Entry ΔL ΔR → TyVar ΔR → Entry ΔL ΔR
tagE (sealᴸ α A D) β = sealᴸ α A (tagᴿ D β)

closedI : ∀ {ΔL ΔR} → Interp zero zero ΔL ΔR
closedI = interp [] []

extPairI : ∀ {Δ Δ′ ΔL ΔR} → Entry ΔL ΔR → Ty ΔR
  → Interp Δ Δ′ ΔL ΔR → Interp (suc Δ) (suc Δ′) ΔL ΔR
extPairI e B (interp es Bs) = interp (e ∷ es) (B ∷ Bs)

extOnlyI : ∀ {Δ Δ′ ΔL ΔR} → Entry ΔL ΔR
  → Interp Δ Δ′ ΔL ΔR → Interp (suc Δ) Δ′ ΔL ΔR
extOnlyI e (interp es Bs) = interp (e ∷ es) Bs

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

mutual
  renR : ∀ {ΔL ΔL′ ΔR ΔR′}
    → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → RImp ΔL ΔR → RImp ΔL′ ΔR′
  renR σL σR (clo p δ) = clo p (renI σL σR δ)
  renR σL σR (atom A A′ R ρl ρr) = atom A A′ R (σL ∘↪ ρl) (σR ∘↪ ρr)
  renR σL σR (sealᴿ D β B) =
    sealᴿ (renR σL σR D) (toRenameᵗ σR β) (renameᵗ (toRenameᵗ σR) B)
  renR σL σR (tagᴿ D β) = tagᴿ (renR σL σR D) (toRenameᵗ σR β)

  renE : ∀ {ΔL ΔL′ ΔR ΔR′}
    → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Entry ΔL ΔR → Entry ΔL′ ΔR′
  renE σL σR (sealᴸ α A D) =
    sealᴸ (toRenameᵗ σL α) (renameᵗ (toRenameᵗ σL) A) (renR σL σR D)

  renEs : ∀ {ΔL ΔL′ ΔR ΔR′ k}
    → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Vec (Entry ΔL ΔR) k → Vec (Entry ΔL′ ΔR′) k
  renEs σL σR [] = []
  renEs σL σR (e ∷ es) = renE σL σR e ∷ renEs σL σR es

  renI : ∀ {Δ Δ′ ΔL ΔL′ ΔR ΔR′}
    → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Interp Δ Δ′ ΔL ΔR → Interp Δ Δ′ ΔL′ ΔR′
  renI σL σR (interp es Bs) =
    interp (renEs σL σR es) (Vec.map (renameᵗ (toRenameᵗ σR)) Bs)

mutual
  renR-id : ∀ {ΔL ΔR} (D : RImp ΔL ΔR) → renR id↪ᵗ id↪ᵗ D ≡ D
  renR-id (clo p δ) = cong (clo p) (renI-id δ)
  renR-id (atom A A′ R ρl ρr) =
    cong₂ (atom A A′ R) (∘↪-idˡ ρl) (∘↪-idˡ ρr)
  renR-id (sealᴿ D β B)
    rewrite renR-id D | renameVar-id β | renameTy-id B = refl
  renR-id (tagᴿ D β) rewrite renR-id D | renameVar-id β = refl

  renE-id : ∀ {ΔL ΔR} (e : Entry ΔL ΔR) → renE id↪ᵗ id↪ᵗ e ≡ e
  renE-id (sealᴸ α A D)
    rewrite renameVar-id α | renameTy-id A | renR-id D = refl

  renEs-id : ∀ {ΔL ΔR k} (es : Vec (Entry ΔL ΔR) k)
    → renEs id↪ᵗ id↪ᵗ es ≡ es
  renEs-id [] = refl
  renEs-id (e ∷ es) = cong₂ _∷_ (renE-id e) (renEs-id es)

  renI-id : ∀ {Δ Δ′ ΔL ΔR} (δ : Interp Δ Δ′ ΔL ΔR)
    → renI id↪ᵗ id↪ᵗ δ ≡ δ
  renI-id (interp es Bs) = cong₂ interp (renEs-id es) (map-renameTy-id Bs)

module _ {ΔL₁ ΔL₂ ΔL₃ ΔR₁ ΔR₂ ΔR₃}
    (πL : ΔL₂ ↪ᵗ ΔL₃) (ηL : ΔL₁ ↪ᵗ ΔL₂)
    (πR : ΔR₂ ↪ᵗ ΔR₃) (ηR : ΔR₁ ↪ᵗ ΔR₂) where
  mutual
    renR-∘ : ∀ (D : RImp ΔL₁ ΔR₁)
      → renR πL πR (renR ηL ηR D) ≡ renR (πL ∘↪ ηL) (πR ∘↪ ηR) D
    renR-∘ (clo p δ) = cong (clo p) (renI-∘ δ)
    renR-∘ (atom A A′ R ρl ρr) =
      cong₂ (atom A A′ R) (sym (∘↪-assoc πL ηL ρl))
        (sym (∘↪-assoc πR ηR ρr))
    renR-∘ (sealᴿ D β B)
      rewrite renR-∘ D | renameVar-∘ πR ηR β | renameTy-∘ πR ηR B = refl
    renR-∘ (tagᴿ D β) rewrite renR-∘ D | renameVar-∘ πR ηR β = refl

    renE-∘ : ∀ (e : Entry ΔL₁ ΔR₁)
      → renE πL πR (renE ηL ηR e) ≡ renE (πL ∘↪ ηL) (πR ∘↪ ηR) e
    renE-∘ (sealᴸ α A D)
      rewrite renameVar-∘ πL ηL α | renameTy-∘ πL ηL A | renR-∘ D = refl

    renEs-∘ : ∀ {k} (es : Vec (Entry ΔL₁ ΔR₁) k)
      → renEs πL πR (renEs ηL ηR es) ≡ renEs (πL ∘↪ ηL) (πR ∘↪ ηR) es
    renEs-∘ [] = refl
    renEs-∘ (e ∷ es) = cong₂ _∷_ (renE-∘ e) (renEs-∘ es)

    renI-∘ : ∀ {Δ Δ′} (δ : Interp Δ Δ′ ΔL₁ ΔR₁)
      → renI πL πR (renI ηL ηR δ) ≡ renI (πL ∘↪ ηL) (πR ∘↪ ηR) δ
    renI-∘ (interp es Bs) =
      cong₂ interp (renEs-∘ es) (map-renameTy-∘ πR ηR Bs)

    leaf-∘ : ∀ {Δ Δ′} (δ : Interp Δ Δ′ ΔL₁ ΔR₁) X
      → leaf (renI (πL ∘↪ ηL) (πR ∘↪ ηR) δ) X
        ≡ leaf (renI πL πR (renI ηL ηR δ)) X
    leaf-∘ δ X = cong (λ δ′ → leaf δ′ X) (sym (renI-∘ δ))

-- a type read at renamed right types
ren-rights : ∀ {Δ′ ΔR ΔR′} (σR : ΔR ↪ᵗ ΔR′) (Bs : Vec (Ty ΔR) Δ′) A
  → renameᵗ (toRenameᵗ σR) (substᵗ (lookup Bs) A)
    ≡ substᵗ (lookup (Vec.map (renameᵗ (toRenameᵗ σR)) Bs)) A
ren-rights σR Bs A =
  trans (renameᵗ-subst (toRenameᵗ σR) (lookup Bs) A)
    (substᵗ-cong A (λ Y → sym (lookup-map Y _ Bs)))

-- lookups commute with renaming
module _ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′) where

  lookup-renEs : ∀ {k} (es : Vec (Entry ΔL ΔR) k) X
    → lookup (renEs σL σR es) X ≡ renE σL σR (lookup es X)
  lookup-renEs (e ∷ es) Fin.zero = refl
  lookup-renEs (e ∷ es) (Fin.suc X) = lookup-renEs es X

  leaf-ren : ∀ {Δ Δ′} (δ : Interp Δ Δ′ ΔL ΔR) X
    → leaf (renI σL σR δ) X ≡ renE σL σR (leaf δ X)
  leaf-ren (interp es Bs) = lookup-renEs es

  δr-ren : ∀ {Δ Δ′} (δ : Interp Δ Δ′ ΔL ΔR) Y
    → δr (renI σL σR δ) Y ≡ renameᵗ (toRenameᵗ σR) (δr δ Y)
  δr-ren (interp es Bs) Y = lookup-map Y _ Bs

  entryTy-ren : ∀ (e : Entry ΔL ΔR)
    → entryTy (renE σL σR e) ≡ renameᵗ (toRenameᵗ σL) (entryTy e)
  entryTy-ren (sealᴸ α A D) = refl

  δl-ren : ∀ {Δ Δ′} (δ : Interp Δ Δ′ ΔL ΔR) X
    → δl (renI σL σR δ) X ≡ renameᵗ (toRenameᵗ σL) (δl δ X)
  δl-ren δ X = trans (cong entryTy (leaf-ren δ X)) (entryTy-ren (leaf δ X))

------------------------------------------------------------------------
-- Typing
------------------------------------------------------------------------

infix 4 _⦂_⊑ᴿ_ _⦂ᴱ_ _⊨_

mutual
  data _⦂_⊑ᴿ_ {ΔL ΔR} : RImp ΔL ΔR → Ty ΔL → Ty ΔR → Set₁ where

    ⊢clo : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} {p : Φ ⊢ A ⊑ A′} {δ}
      → δ ⊨ Φ
        ---------------------------------------------
      → clo p δ ⦂ substᵗ (δl δ) A ⊑ᴿ substᵗ (δr δ) A′

    ⊢atom : ∀ {Θ Θ′} {A : Ty Θ} {A′ : Ty Θ′} {R ρl ρr}
        ----------------------------------------------------------
      → atom A A′ R ρl ρr
          ⦂ renameᵗ (toRenameᵗ ρl) A ⊑ᴿ renameᵗ (toRenameᵗ ρr) A′

    ⊢sealᴿ : ∀ {D A B β}
      → D ⦂ A ⊑ᴿ B
        ------------------------
      → sealᴿ D β B ⦂ A ⊑ᴿ ＇ β

    ⊢tagᴿ : ∀ {D A β}
      → D ⦂ A ⊑ᴿ ＇ β
        --------------------
      → tagᴿ D β ⦂ A ⊑ᴿ ★

  data _⦂ᴱ_ {ΔL ΔR} : Entry ΔL ΔR → Ty ΔR → Set₁ where

    ⊢sealᴸ : ∀ {D α A B}
      → D ⦂ A ⊑ᴿ B
        ------------------
      → sealᴸ α A D ⦂ᴱ B

  -- δ interprets Φ
  record _⊨_ {Δ Δ′ ΔL ΔR} (δ : Interp Δ Δ′ ΔL ΔR) (Φ : Corr Δ Δ′)
      : Set₁ where
    inductive
    field
      pairs : ∀ {X Y} → Φ ∋ X ↔ Y
        → Σ[ β ∈ TyVar ΔR ] (δr δ Y ≡ ＇ β × leaf δ X ⦂ᴱ ＇ β)
      onlys : ∀ {X} → Φ ∋ X only → leaf δ X ⦂ᴱ ★

open _⊨_ public

module _ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′) where
  mutual
    ⊢-ren : ∀ {D : RImp ΔL ΔR} {A B} → D ⦂ A ⊑ᴿ B
      → renR σL σR D
          ⦂ renameᵗ (toRenameᵗ σL) A ⊑ᴿ renameᵗ (toRenameᵗ σR) B
    ⊢-ren (⊢clo {A = A} {A′} {p} {δ} ok) =
      subst₂ (renR σL σR (clo p δ) ⦂_⊑ᴿ_)
        (trans (substᵗ-cong A (δl-ren σL σR δ))
          (sym (renameᵗ-subst (toRenameᵗ σL) (δl δ) A)))
        (trans (substᵗ-cong A′ (δr-ren σL σR δ))
          (sym (renameᵗ-subst (toRenameᵗ σR) (δr δ) A′)))
        (⊢clo (⊨-ren ok))
    ⊢-ren (⊢atom {A = A} {A′} {R} {ρl} {ρr}) =
      subst₂ (atom A A′ R (σL ∘↪ ρl) (σR ∘↪ ρr) ⦂_⊑ᴿ_)
        (sym (renameTy-∘ σL ρl A)) (sym (renameTy-∘ σR ρr A′)) ⊢atom
    ⊢-ren (⊢sealᴿ d) = ⊢sealᴿ (⊢-ren d)
    ⊢-ren (⊢tagᴿ d) = ⊢tagᴿ (⊢-ren d)

    ⊢ᴱ-ren : ∀ {e : Entry ΔL ΔR} {B} → e ⦂ᴱ B
      → renE σL σR e ⦂ᴱ renameᵗ (toRenameᵗ σR) B
    ⊢ᴱ-ren (⊢sealᴸ d) = ⊢sealᴸ (⊢-ren d)

    ⊨-ren : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {δ : Interp Δ Δ′ ΔL ΔR}
      → δ ⊨ Φ → renI σL σR δ ⊨ Φ
    pairs (⊨-ren {δ = δ} ok) x with pairs ok x
    pairs (⊨-ren {δ = δ} ok) {X} {Y} x | β , eq , t =
      toRenameᵗ σR β ,
      trans (δr-ren σL σR δ Y) (cong (renameᵗ (toRenameᵗ σR)) eq) ,
      subst (_⦂ᴱ _) (sym (leaf-ren σL σR δ X)) (⊢ᴱ-ren t)
    onlys (⊨-ren {δ = δ} ok) {X} o =
      subst (_⦂ᴱ _) (sym (leaf-ren σL σR δ X)) (⊢ᴱ-ren (onlys ok o))
