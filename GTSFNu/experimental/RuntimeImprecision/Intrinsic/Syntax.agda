module experimental.RuntimeImprecision.Intrinsic.Syntax where

-- File Charter:
--   * Runtime imprecision, intrinsic version: `RImp A B` is the type of
--     derivations of `A ⊑ᴿ B`, `Entry α B` of entries sealed at α whose
--     right values have type B, and `Env Φ` of interpretations of Φ.
--   * `clo`, `atom` and `link` state their types by equations, so that
--     renaming need not transport them.  The renaming laws relate
--     derivations of different (equal) types, so they use heterogeneous
--     equality (`_≅_`).
--   * Example: `sealᴸ (sealᴿ (clo ι⊑ι [] refl refl))` relates
--     `3 ⟨ α ♯ ℕ ⟩` to `3 ⟨ β ♯ ℕ ⟩`.

open import Data.Fin using (zero; suc)
open import Data.Product using (Σ-syntax; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Binary.HeterogeneousEquality as H using (_≅_; refl)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; _∘↪_)
open import proof.LR.Precision
open import proof.LR.Desc using (AtomRel)
open import proof.LR.WorldProps using (renameVar-id; renameVar-∘;
  renameTy-id; renameTy-∘; ∘↪-idˡ; ∘↪-assoc)

mutual
  data RImp (ΔL ΔR : TyCtx) : Ty ΔL → Ty ΔR → Set₁ where
    clo : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ Al Br} → Φ ⊢ A ⊑ A′
      → (δ : Env ΔL ΔR Φ) → Al ≡ substᵗ (δl δ) A → Br ≡ substᵗ (δr δ) A′
      → RImp ΔL ΔR Al Br
    atom : ∀ {Θ Θ′ Al Br} (A : Ty Θ) (A′ : Ty Θ′) → AtomRel Θ Θ′
      → (ρl : Θ ↪ᵗ ΔL) (ρr : Θ′ ↪ᵗ ΔR)
      → Al ≡ renameᵗ (toRenameᵗ ρl) A → Br ≡ renameᵗ (toRenameᵗ ρr) A′
      → RImp ΔL ΔR Al Br
    sealᴿ : ∀ {A B β} → RImp ΔL ΔR A B → RImp ΔL ΔR A (＇ β)
    tagᴿ : ∀ {A β} → RImp ΔL ΔR A (＇ β) → RImp ΔL ΔR A ★

  data Entry (ΔL ΔR : TyCtx) : TyVar ΔL → Ty ΔR → Set₁ where
    sealᴸ : ∀ {α A B} → RImp ΔL ΔR A B → Entry ΔL ΔR α B

  data Env (ΔL ΔR : TyCtx) : ∀ {Δ Δ′} → Corr Δ Δ′ → Set₁ where
    [] : Env ΔL ΔR []
    pair : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {α β}
      → Entry ΔL ΔR α (＇ β) → Env ΔL ΔR Φ → Env ΔL ΔR (pair Φ)
    only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {α}
      → Entry ΔL ΔR α ★ → Env ΔL ΔR Φ → Env ΔL ΔR (only Φ)
    dead : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {α B}
      → Entry ΔL ΔR α B → Env ΔL ΔR Φ → Env ΔL ΔR (dead Φ)
    gonly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {α} (B : Ty ΔR)
      → Entry ΔL ΔR α ★ → Env ΔL ΔR Φ → Env ΔL ΔR (gonly Φ)
    rvar : ∀ {Δ Δ′} {Φ : Corr Δ Δ′}
      → TyVar ΔR → Env ΔL ΔR Φ → Env ΔL ΔR (rvar Φ)
    link : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y α B}
      → Entry ΔL ΔR α B → (δ : Env ΔL ΔR Φ) → B ≡ δr δ Y
      → Env ΔL ΔR (link Y Φ)

  δl : ∀ {ΔL ΔR Δ Δ′} {Φ : Corr Δ Δ′} → Env ΔL ΔR Φ → Δ ⇒ˢ ΔL
  δl (pair {α = α} e δ) zero = ＇ α
  δl (pair e δ) (suc X) = δl δ X
  δl (only {α = α} e δ) zero = ＇ α
  δl (only e δ) (suc X) = δl δ X
  δl (dead {α = α} e δ) zero = ＇ α
  δl (dead e δ) (suc X) = δl δ X
  δl (gonly {α = α} B e δ) zero = ＇ α
  δl (gonly B e δ) (suc X) = δl δ X
  δl (rvar β δ) X = δl δ X
  δl (link {α = α} e δ eq) zero = ＇ α
  δl (link e δ eq) (suc X) = δl δ X

  δr : ∀ {ΔL ΔR Δ Δ′} {Φ : Corr Δ Δ′} → Env ΔL ΔR Φ → Δ′ ⇒ˢ ΔR
  δr (pair {β = β} e δ) zero = ＇ β
  δr (pair e δ) (suc Y) = δr δ Y
  δr (only e δ) Y = δr δ Y
  δr (dead e δ) Y = δr δ Y
  δr (gonly B e δ) zero = B
  δr (gonly B e δ) (suc Y) = δr δ Y
  δr (rvar β δ) zero = ＇ β
  δr (rvar β δ) (suc Y) = δr δ Y
  δr (link e δ eq) Y = δr δ Y

------------------------------------------------------------------------
-- Entries of any name and type; lookup
------------------------------------------------------------------------

record SomeE (ΔL ΔR : TyCtx) : Set₁ where
  constructor some
  field
    {nameˢ} : TyVar ΔL
    {typeˢ} : Ty ΔR
    entryˢ : Entry ΔL ΔR nameˢ typeˢ

open SomeE public

leaf : ∀ {ΔL ΔR Δ Δ′} {Φ : Corr Δ Δ′}
  → Env ΔL ΔR Φ → TyVar Δ → SomeE ΔL ΔR
leaf (pair e δ) zero = some e
leaf (pair e δ) (suc X) = leaf δ X
leaf (only e δ) zero = some e
leaf (only e δ) (suc X) = leaf δ X
leaf (dead e δ) zero = some e
leaf (dead e δ) (suc X) = leaf δ X
leaf (gonly B e δ) zero = some e
leaf (gonly B e δ) (suc X) = leaf δ X
leaf (rvar β δ) X = leaf δ X
leaf (link e δ eq) zero = some e
leaf (link e δ eq) (suc X) = leaf δ X

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

module _ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′) where
  mutual
    renR : ∀ {A B} → RImp ΔL ΔR A B
      → RImp ΔL′ ΔR′ (renameᵗ (toRenameᵗ σL) A) (renameᵗ (toRenameᵗ σR) B)
    renR (clo {A = A} {A′} p δ eA eB) =
      clo p (renI δ)
        (trans (cong (renameᵗ (toRenameᵗ σL)) eA)
          (trans (renameᵗ-subst (toRenameᵗ σL) (δl δ) A)
            (substᵗ-cong A (λ X → sym (δl-ren δ X)))))
        (trans (cong (renameᵗ (toRenameᵗ σR)) eB)
          (trans (renameᵗ-subst (toRenameᵗ σR) (δr δ) A′)
            (substᵗ-cong A′ (λ Y → sym (δr-ren δ Y)))))
    renR (atom A A′ R ρl ρr eA eB) =
      atom A A′ R (σL ∘↪ ρl) (σR ∘↪ ρr)
        (trans (cong (renameᵗ (toRenameᵗ σL)) eA) (renameTy-∘ σL ρl A))
        (trans (cong (renameᵗ (toRenameᵗ σR)) eB) (renameTy-∘ σR ρr A′))
    renR (sealᴿ D) = sealᴿ (renR D)
    renR (tagᴿ D) = tagᴿ (renR D)

    renE : ∀ {α B} → Entry ΔL ΔR α B
      → Entry ΔL′ ΔR′ (toRenameᵗ σL α) (renameᵗ (toRenameᵗ σR) B)
    renE (sealᴸ D) = sealᴸ (renR D)

    renI : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → Env ΔL ΔR Φ → Env ΔL′ ΔR′ Φ
    renI [] = []
    renI (pair e δ) = pair (renE e) (renI δ)
    renI (only e δ) = only (renE e) (renI δ)
    renI (dead e δ) = dead (renE e) (renI δ)
    renI (gonly B e δ) =
      gonly (renameᵗ (toRenameᵗ σR) B) (renE e) (renI δ)
    renI (rvar β δ) = rvar (toRenameᵗ σR β) (renI δ)
    renI (link {Y = Y} e δ eq) =
      link (renE e) (renI δ)
        (trans (cong (renameᵗ (toRenameᵗ σR)) eq) (sym (δr-ren δ Y)))

    δl-ren : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} (δ : Env ΔL ΔR Φ) X
      → δl (renI δ) X ≡ renameᵗ (toRenameᵗ σL) (δl δ X)
    δl-ren (pair e δ) zero = refl
    δl-ren (pair e δ) (suc X) = δl-ren δ X
    δl-ren (only e δ) zero = refl
    δl-ren (only e δ) (suc X) = δl-ren δ X
    δl-ren (dead e δ) zero = refl
    δl-ren (dead e δ) (suc X) = δl-ren δ X
    δl-ren (gonly B e δ) zero = refl
    δl-ren (gonly B e δ) (suc X) = δl-ren δ X
    δl-ren (rvar β δ) X = δl-ren δ X
    δl-ren (link e δ eq) zero = refl
    δl-ren (link e δ eq) (suc X) = δl-ren δ X

    δr-ren : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} (δ : Env ΔL ΔR Φ) Y
      → δr (renI δ) Y ≡ renameᵗ (toRenameᵗ σR) (δr δ Y)
    δr-ren (pair e δ) zero = refl
    δr-ren (pair e δ) (suc Y) = δr-ren δ Y
    δr-ren (only e δ) Y = δr-ren δ Y
    δr-ren (dead e δ) Y = δr-ren δ Y
    δr-ren (gonly B e δ) zero = refl
    δr-ren (gonly B e δ) (suc Y) = δr-ren δ Y
    δr-ren (rvar β δ) zero = refl
    δr-ren (rvar β δ) (suc Y) = δr-ren δ Y
    δr-ren (link e δ eq) Y = δr-ren δ Y

  renˢ : SomeE ΔL ΔR → SomeE ΔL′ ΔR′
  renˢ (some e) = some (renE e)

  leaf-ren : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} (δ : Env ΔL ΔR Φ) X
    → leaf (renI δ) X ≡ renˢ (leaf δ X)
  leaf-ren (pair e δ) zero = refl
  leaf-ren (pair e δ) (suc X) = leaf-ren δ X
  leaf-ren (only e δ) zero = refl
  leaf-ren (only e δ) (suc X) = leaf-ren δ X
  leaf-ren (dead e δ) zero = refl
  leaf-ren (dead e δ) (suc X) = leaf-ren δ X
  leaf-ren (gonly B e δ) zero = refl
  leaf-ren (gonly B e δ) (suc X) = leaf-ren δ X
  leaf-ren (rvar β δ) X = leaf-ren δ X
  leaf-ren (link e δ eq) zero = refl
  leaf-ren (link e δ eq) (suc X) = leaf-ren δ X

------------------------------------------------------------------------
-- Congruence of the constructors, across equal types
------------------------------------------------------------------------

module _ {ΔL ΔR : TyCtx} where

  clo-≅ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} {p : Φ ⊢ A ⊑ A′}
      {δ δ′ : Env ΔL ΔR Φ} {Al Al′ Br Br′ eA eA′ eB eB′}
    → δ ≡ δ′
    → clo {Al = Al} {Br} p δ eA eB ≅ clo {Al = Al′} {Br′} p δ′ eA′ eB′
  clo-≅ {eA = refl} {refl} {refl} {refl} refl = refl

  atom-≅ : ∀ {Θ Θ′} {A : Ty Θ} {A′ : Ty Θ′} {R : AtomRel Θ Θ′}
      {ρl ρl′ : Θ ↪ᵗ ΔL} {ρr ρr′ : Θ′ ↪ᵗ ΔR} {Al Al′ Br Br′ eA eA′ eB eB′}
    → ρl ≡ ρl′ → ρr ≡ ρr′
    → atom {Al = Al} {Br} A A′ R ρl ρr eA eB
      ≅ atom {Al = Al′} {Br′} A A′ R ρl′ ρr′ eA′ eB′
  atom-≅ {eA = refl} {refl} {refl} {refl} refl refl = refl

  sealᴿ-≅ : ∀ {A A′ B B′ β β′} {D : RImp ΔL ΔR A B} {D′ : RImp ΔL ΔR A′ B′}
    → A ≡ A′ → B ≡ B′ → β ≡ β′ → D ≅ D′
    → sealᴿ {β = β} D ≅ sealᴿ {β = β′} D′
  sealᴿ-≅ refl refl refl refl = refl

  tagᴿ-≅ : ∀ {A A′ β β′} {D : RImp ΔL ΔR A (＇ β)}
      {D′ : RImp ΔL ΔR A′ (＇ β′)}
    → A ≡ A′ → β ≡ β′ → D ≅ D′ → tagᴿ D ≅ tagᴿ D′
  tagᴿ-≅ refl refl refl = refl

  sealᴸ-≅ : ∀ {A A′ B B′ α α′} {D : RImp ΔL ΔR A B} {D′ : RImp ΔL ΔR A′ B′}
    → A ≡ A′ → B ≡ B′ → α ≡ α′ → D ≅ D′
    → sealᴸ {α = α} D ≅ sealᴸ {α = α′} D′
  sealᴸ-≅ refl refl refl refl = refl

  module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

    pair-≡ : ∀ {α α′ β β′} {e : Entry ΔL ΔR α (＇ β)}
        {e′ : Entry ΔL ΔR α′ (＇ β′)} {δ δ′ : Env ΔL ΔR Φ}
      → α ≡ α′ → β ≡ β′ → e ≅ e′ → δ ≡ δ′ → pair e δ ≡ pair e′ δ′
    pair-≡ refl refl refl refl = refl

    only-≡ : ∀ {α α′} {e : Entry ΔL ΔR α ★} {e′ : Entry ΔL ΔR α′ ★}
        {δ δ′ : Env ΔL ΔR Φ}
      → α ≡ α′ → e ≅ e′ → δ ≡ δ′ → only e δ ≡ only e′ δ′
    only-≡ refl refl refl = refl

    gonly-≡ : ∀ {α α′ B B′} {e : Entry ΔL ΔR α ★} {e′ : Entry ΔL ΔR α′ ★}
        {δ δ′ : Env ΔL ΔR Φ}
      → α ≡ α′ → B ≡ B′ → e ≅ e′ → δ ≡ δ′
      → gonly B e δ ≡ gonly B′ e′ δ′
    gonly-≡ refl refl refl refl = refl

    dead-≡ : ∀ {α α′ B B′} {e : Entry ΔL ΔR α B} {e′ : Entry ΔL ΔR α′ B′}
        {δ δ′ : Env ΔL ΔR Φ}
      → α ≡ α′ → B ≡ B′ → e ≅ e′ → δ ≡ δ′ → dead e δ ≡ dead e′ δ′
    dead-≡ refl refl refl refl = refl

    link-≡ : ∀ {Y α α′ B B′} {e : Entry ΔL ΔR α B} {e′ : Entry ΔL ΔR α′ B′}
        {δ δ′ : Env ΔL ΔR Φ} {eq : B ≡ δr δ Y} {eq′ : B′ ≡ δr δ′ Y}
      → α ≡ α′ → e ≅ e′ → δ ≡ δ′ → link {Y = Y} e δ eq ≡ link e′ δ′ eq′
    link-≡ {eq = refl} {refl} refl refl refl = refl

------------------------------------------------------------------------
-- The renaming laws
------------------------------------------------------------------------

mutual
  renR-id : ∀ {ΔL ΔR A B} (D : RImp ΔL ΔR A B) → renR id↪ᵗ id↪ᵗ D ≅ D
  renR-id (clo p δ eA eB) = clo-≅ (renI-id δ)
  renR-id (atom A A′ R ρl ρr eA eB) = atom-≅ (∘↪-idˡ ρl) (∘↪-idˡ ρr)
  renR-id (sealᴿ {A = A} {B} {β} D) =
    sealᴿ-≅ (renameTy-id A) (renameTy-id B) (renameVar-id β) (renR-id D)
  renR-id (tagᴿ {A = A} {β} D) =
    tagᴿ-≅ (renameTy-id A) (renameVar-id β) (renR-id D)

  renE-id : ∀ {ΔL ΔR α B} (e : Entry ΔL ΔR α B) → renE id↪ᵗ id↪ᵗ e ≅ e
  renE-id (sealᴸ {α = α} {A} {B} D) =
    sealᴸ-≅ (renameTy-id A) (renameTy-id B) (renameVar-id α) (renR-id D)

  renI-id : ∀ {ΔL ΔR Δ Δ′} {Φ : Corr Δ Δ′} (δ : Env ΔL ΔR Φ)
    → renI id↪ᵗ id↪ᵗ δ ≡ δ
  renI-id [] = refl
  renI-id (pair {α = α} {β} e δ) =
    pair-≡ (renameVar-id α) (renameVar-id β) (renE-id e) (renI-id δ)
  renI-id (only {α = α} e δ) =
    only-≡ (renameVar-id α) (renE-id e) (renI-id δ)
  renI-id (dead {α = α} {B} e δ) =
    dead-≡ (renameVar-id α) (renameTy-id B) (renE-id e) (renI-id δ)
  renI-id (gonly {α = α} B e δ) =
    gonly-≡ (renameVar-id α) (renameTy-id B) (renE-id e) (renI-id δ)
  renI-id (rvar β δ) = cong₂ rvar (renameVar-id β) (renI-id δ)
  renI-id (link {α = α} e δ eq) =
    link-≡ (renameVar-id α) (renE-id e) (renI-id δ)

module _ {ΔL₁ ΔL₂ ΔL₃ ΔR₁ ΔR₂ ΔR₃}
    (πL : ΔL₂ ↪ᵗ ΔL₃) (ηL : ΔL₁ ↪ᵗ ΔL₂)
    (πR : ΔR₂ ↪ᵗ ΔR₃) (ηR : ΔR₁ ↪ᵗ ΔR₂) where
  mutual
    renR-∘ : ∀ {A B} (D : RImp ΔL₁ ΔR₁ A B)
      → renR πL πR (renR ηL ηR D) ≅ renR (πL ∘↪ ηL) (πR ∘↪ ηR) D
    renR-∘ (clo p δ eA eB) = clo-≅ (renI-∘ δ)
    renR-∘ (atom A A′ R ρl ρr eA eB) =
      atom-≅ (sym (∘↪-assoc πL ηL ρl)) (sym (∘↪-assoc πR ηR ρr))
    renR-∘ (sealᴿ {A = A} {B} {β} D) =
      sealᴿ-≅ (renameTy-∘ πL ηL A) (renameTy-∘ πR ηR B)
        (renameVar-∘ πR ηR β) (renR-∘ D)
    renR-∘ (tagᴿ {A = A} {β} D) =
      tagᴿ-≅ (renameTy-∘ πL ηL A) (renameVar-∘ πR ηR β) (renR-∘ D)

    renE-∘ : ∀ {α B} (e : Entry ΔL₁ ΔR₁ α B)
      → renE πL πR (renE ηL ηR e) ≅ renE (πL ∘↪ ηL) (πR ∘↪ ηR) e
    renE-∘ (sealᴸ {α = α} {A} {B} D) =
      sealᴸ-≅ (renameTy-∘ πL ηL A) (renameTy-∘ πR ηR B)
        (renameVar-∘ πL ηL α) (renR-∘ D)

    renI-∘ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} (δ : Env ΔL₁ ΔR₁ Φ)
      → renI πL πR (renI ηL ηR δ) ≡ renI (πL ∘↪ ηL) (πR ∘↪ ηR) δ
    renI-∘ [] = refl
    renI-∘ (pair {α = α} {β} e δ) =
      pair-≡ (renameVar-∘ πL ηL α) (renameVar-∘ πR ηR β) (renE-∘ e)
        (renI-∘ δ)
    renI-∘ (only {α = α} e δ) =
      only-≡ (renameVar-∘ πL ηL α) (renE-∘ e) (renI-∘ δ)
    renI-∘ (dead {α = α} {B} e δ) =
      dead-≡ (renameVar-∘ πL ηL α) (renameTy-∘ πR ηR B) (renE-∘ e)
        (renI-∘ δ)
    renI-∘ (gonly {α = α} B e δ) =
      gonly-≡ (renameVar-∘ πL ηL α) (renameTy-∘ πR ηR B) (renE-∘ e)
        (renI-∘ δ)
    renI-∘ (rvar β δ) = cong₂ rvar (renameVar-∘ πR ηR β) (renI-∘ δ)
    renI-∘ (link {α = α} e δ eq) =
      link-≡ (renameVar-∘ πL ηL α) (renE-∘ e) (renI-∘ δ)
