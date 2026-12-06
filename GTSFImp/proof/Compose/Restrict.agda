module proof.Compose.Restrict where

-- File Charter:
--   * From a correspondence Φ : Corr Δ Δ′ with no orphan to the
--     reflexive correspondence `diag Δ′` on its paired variables, along
--     Φ's embedding (notes/merged-relation.md, Section 23).
--   * `unren`: a derivation whose left type is renamed by an injective
--     renaming that reflects pairs and left-only variables is a
--     derivation of the unrenamed type; at the embedding (`embedU`):
--     `Φ ⊢ embed A₀ ⊑ B` gives `diag Δ′ ⊢ A₀ ⊑ B` (`unembed`).
--     E.g. Φ = `only (diag 0)` (one left-only variable X):
--     `Φ ⊢ ℕ⇒ℕ ⊑ ★` gives `diag 0 ⊢ ℕ⇒ℕ ⊑ ★`.
--   * `embedR`: the embedding as a renaming of derivations
--     (`proof.LR.PrecisionSubst`, `CRen`); `restrictI`: an
--     interpretation read along it, with `RenI` (`restrictRen`), so the
--     value relation at the renamed derivation is the relation at the
--     original (`proof.LR.SubstLemma`, `𝒱-ren`); `restrictF`: a `FundI`
--     instance restricts.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using () renaming (suc to sucℕ)
open import Data.Maybe using (just)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym;
  trans; cong; subst)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import TypeRenaming using (ext-injective; unrename-occurs)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst using (CRen; ρl; ρr; ren↔; renOnly)
open import proof.LR.SubstLemma using (RenI; rl≡; rr≡; rleaf)
open import proof.LR.InterpProps using (≈ˡ-refl)
open import proof.LR.ConvBase using (↔-only-⊥)
open import proof.LR.World using (World; ΔL; ΔR; storeR; tag; ιʷ)
open import proof.LR.Relation using (Interp; interp; δl; δr; leaf)
open import proof.LR.Semantic using (FundI; ent; δl≡; δr≡; leaf≡; tagP;
  tagO; entL; rsealP; noOrphan)

private
  variable
    Δ Δ′ Δ₁ Δ₂ : TyCtx

------------------------------------------------------------------------
-- The reflexive correspondence
------------------------------------------------------------------------

diag-no-only : ∀ {X : TyVar Δ} → diag Δ ∋ X only → ⊥
diag-no-only {Δ = sucℕ Δ} (only-pair o) = diag-no-only o

diag-↔ : ∀ {X Y : TyVar Δ} → diag Δ ∋ X ↔ Y → Y ≡ X
diag-↔ ↔-here = refl
diag-↔ (↔-pair x) = cong suc (diag-↔ x)

diag-no-orphan : ∀ {Y : TyVar Δ} → diag Δ ∋ Y orphan → ⊥
diag-no-orphan (orph-pair o) = diag-no-orphan o

------------------------------------------------------------------------
-- Unrenaming a derivation
------------------------------------------------------------------------

-- ρ reflects the pairs and the left-only variables of Ψ′ into Ψ (the
-- two share their right context)
record URen (Ψ : Corr Δ₁ Δ′) (Ψ′ : Corr Δ₂ Δ′) : Set where
  field
    ρu : Δ₁ ⇒ʳ Δ₂
    injU : ∀ {X Y} → ρu X ≡ ρu Y → X ≡ Y
    un↔ : ∀ {X Y} → Ψ′ ∋ ρu X ↔ Y → Ψ ∋ X ↔ Y
    unOnly : ∀ {X} → Ψ′ ∋ ρu X only → Ψ ∋ X only

open URen public

module _ {Ψ : Corr Δ₁ Δ′} {Ψ′ : Corr Δ₂ Δ′} (u : URen Ψ Ψ′) where

  pairU : URen (pair Ψ) (pair Ψ′)
  ρu pairU = extᵗ (ρu u)
  injU pairU = ext-injective (injU u)
  un↔ pairU {zero} ↔-here = ↔-here
  un↔ pairU {suc X} (↔-pair x) = ↔-pair (un↔ u x)
  unOnly pairU {suc X} (only-pair o) = only-pair (unOnly u o)

  onlyU : URen (only Ψ) (only Ψ′)
  ρu onlyU = extᵗ (ρu u)
  injU onlyU = ext-injective (injU u)
  un↔ onlyU {suc X} (↔-only x) = ↔-only (un↔ u x)
  unOnly onlyU {zero} only-here = only-here
  unOnly onlyU {suc X} (only-only o) = only-only (unOnly u o)

  deadU : URen (dead Ψ) (dead Ψ′)
  ρu deadU = extᵗ (ρu u)
  injU deadU = ext-injective (injU u)
  un↔ deadU {suc X} (↔-dead x) = ↔-dead (un↔ u x)
  unOnly deadU {suc X} (only-dead o) = only-dead (unOnly u o)

unNonVar : ∀ {ρ : Δ₁ ⇒ʳ Δ₂} (A : Ty Δ₁) → NonVar (renameᵗ ρ A) → NonVar A
unNonVar (＇ X) ()
unNonVar (‵ ι) nv = nonvar-base
unNonVar ★ nv = nonvar-star
unNonVar (A ⇒ B) nv = nonvar-fun
unNonVar (`∀ A) nv = nonvar-all

unNonStar : ∀ {ρ : Δ₁ ⇒ʳ Δ₂} (A : Ty Δ₁) → NonStar (renameᵗ ρ A)
  → NonStar A
unNonStar (＇ X) ns = nonstar-X
unNonStar (‵ ι) ns = nonstar-ι
unNonStar ★ ()
unNonStar (A ⇒ B) ns = nonstar-⇒
unNonStar (`∀ A) ns = nonstar-∀

mutual
  unren : ∀ {Ψ : Corr Δ₁ Δ′} {Ψ′ : Corr Δ₂ Δ′} (u : URen Ψ Ψ′)
    (A : Ty Δ₁) {B} → Ψ′ ⊢ renameᵗ (ρu u) A ⊑ B → Ψ ⊢ A ⊑ B
  unren u (＇ X) (X⊑Y x) = X⊑Y (un↔ u x)
  unren u (＇ X) (X⊑★ o) = X⊑★ (unOnly u o)
  unren u (‵ ι) ι⊑ι = ι⊑ι
  unren u (‵ ι) ι⊑★ = ι⊑★
  unren u ★ ★⊑★ = ★⊑★
  unren u (A ⇒ B) (⇒⊑⇒ p q) = ⇒⊑⇒ (unren u A p) (unren u B q)
  unren u (A ⇒ B) (⇒⊑★ p q) = ⇒⊑★ (unren u A p) (unren u B q)
  unren u (`∀ (＇ zero)) (∀⊑∀ p) = pairCase u (＇ zero) p
  unren u (`∀ (＇ zero)) (∀⊑ Anv z p) = onlyCase u (＇ zero) Anv z p
  unren u (`∀ (＇ zero)) (∀⊑★ ns p) = deadCase u (＇ zero) ns p
  unren u (`∀ (＇ zero)) bot-elim = bot-elim
  unren u (`∀ (＇ zero)) bot⊑★ = bot⊑★
  unren u (`∀ (＇ suc X)) (∀⊑∀ p) = pairCase u (＇ suc X) p
  unren u (`∀ (＇ suc X)) (∀⊑ Anv z p) = onlyCase u (＇ suc X) Anv z p
  unren u (`∀ (＇ suc X)) (∀⊑★ ns p) = deadCase u (＇ suc X) ns p
  unren u (`∀ (‵ ι)) (∀⊑∀ p) = pairCase u (‵ ι) p
  unren u (`∀ (‵ ι)) (∀⊑ Anv z p) = onlyCase u (‵ ι) Anv z p
  unren u (`∀ (‵ ι)) (∀⊑★ ns p) = deadCase u (‵ ι) ns p
  unren u (`∀ ★) (∀⊑∀ p) = pairCase u ★ p
  unren u (`∀ ★) (∀⊑ Anv z p) = onlyCase u ★ Anv z p
  unren u (`∀ ★) (∀⊑★ ns p) = deadCase u ★ ns p
  unren u (`∀ ★) ∀★⊑★ = ∀★⊑★
  unren u (`∀ (A ⇒ B)) (∀⊑∀ p) = pairCase u (A ⇒ B) p
  unren u (`∀ (A ⇒ B)) (∀⊑ Anv z p) = onlyCase u (A ⇒ B) Anv z p
  unren u (`∀ (A ⇒ B)) (∀⊑★ ns p) = deadCase u (A ⇒ B) ns p
  unren u (`∀ (`∀ A)) (∀⊑∀ p) = pairCase u (`∀ A) p
  unren u (`∀ (`∀ A)) (∀⊑ Anv z p) = onlyCase u (`∀ A) Anv z p
  unren u (`∀ (`∀ A)) (∀⊑★ ns p) = deadCase u (`∀ A) ns p

  -- the three rules for a `∀` whose premise derives the body
  pairCase : ∀ {Ψ : Corr Δ₁ Δ′} {Ψ′ : Corr Δ₂ Δ′} (u : URen Ψ Ψ′)
    (A : Ty (sucℕ Δ₁)) {B}
    → pair Ψ′ ⊢ renameᵗ (extᵗ (ρu u)) A ⊑ B → Ψ ⊢ `∀ A ⊑ `∀ B
  pairCase u A p = ∀⊑∀ (unren (pairU u) A p)

  onlyCase : ∀ {Ψ : Corr Δ₁ Δ′} {Ψ′ : Corr Δ₂ Δ′} (u : URen Ψ Ψ′)
    (A : Ty (sucℕ Δ₁)) {B}
    → NonVar (renameᵗ (extᵗ (ρu u)) A)
    → zero ∈ᵗ renameᵗ (extᵗ (ρu u)) A
    → only Ψ′ ⊢ renameᵗ (extᵗ (ρu u)) A ⊑ B → Ψ ⊢ `∀ A ⊑ B
  onlyCase u A Anv z p =
    ∀⊑ (unNonVar A Anv)
      (unrename-occurs (extᵗ (ρu u)) (ext-injective (injU u)) z)
      (unren (onlyU u) A p)

  deadCase : ∀ {Ψ : Corr Δ₁ Δ′} {Ψ′ : Corr Δ₂ Δ′} (u : URen Ψ Ψ′)
    (A : Ty (sucℕ Δ₁))
    → NonStar (renameᵗ (extᵗ (ρu u)) A)
    → dead Ψ′ ⊢ renameᵗ (extᵗ (ρu u)) A ⊑ ★ → Ψ ⊢ `∀ A ⊑ ★
  deadCase u A ns p = ∀⊑★ (unNonStar A ns) (unren (deadU u) A p)

------------------------------------------------------------------------
-- Along the embedding of a correspondence with no orphan
------------------------------------------------------------------------

module _ {Φ : Corr Δ Δ′} (no : ∀ {Y} → Φ ∋ Y orphan → ⊥) where

  -- each right variable is paired with its embedding
  embed↔ : ∀ Y → Φ ∋ embed Φ Y ↔ Y
  embed↔ Y = pair-from-embed no refl

  embedU : URen (diag Δ′) Φ
  ρu embedU = embed Φ
  injU embedU = toRenameᵗ-injective (embedᶜ Φ)
  un↔ embedU {X} x =
    subst (λ Z → diag _ ∋ X ↔ Z)
      (toRenameᵗ-injective (embedᶜ Φ) (sym (embed-pair x))) (diag∋ X)
  unOnly embedU {X} o = ⊥-elim (↔-only-⊥ (embed↔ X) o)

  unembed : ∀ {A₀ B} → Φ ⊢ renameᵗ (embed Φ) A₀ ⊑ B → diag Δ′ ⊢ A₀ ⊑ B
  unembed {A₀} = unren embedU A₀

  embedR : CRen (diag Δ′) Φ
  ρl embedR = embed Φ
  ρr embedR Y = Y
  ren↔ embedR {X} x with diag-↔ x
  ... | refl = embed↔ X
  renOnly embedR o = ⊥-elim (diag-no-only o)

-- an interpretation read along the embedding
restrictI : ∀ {ΘL ΘR} (Φ : Corr Δ Δ′) → Interp Δ Δ′ ΘL ΘR
  → Interp Δ′ Δ′ ΘL ΘR
restrictI Φ δ =
  interp (λ Y → δl δ (embed Φ Y)) (δr δ) (λ Y → leaf δ (embed Φ Y))

restrictRen : ∀ {ΘL ΘR} {Φ : Corr Δ Δ′} (no : ∀ {Y} → Φ ∋ Y orphan → ⊥)
  (δ : Interp Δ Δ′ ΘL ΘR) → RenI (embedR no) (restrictI Φ δ) δ
rl≡ (restrictRen no δ) Y = refl
rr≡ (restrictRen no δ) Y = refl
rleaf (restrictRen no δ) Y = ≈ˡ-refl

-- a fundamental-lemma instance restricts to the paired variables
restrictF : ∀ {Φ : Corr Δ Δ′} {w : World} {ηL : Δ ↪ᵗ ΔL w}
    {ηR : Δ′ ↪ᵗ storeR w} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → (fi : FundI Φ w ηL ηR δ)
  → FundI (diag Δ′) w (ηL ∘↪ embedᶜ Φ) ηR (restrictI Φ δ)
ent (restrictF {Φ = Φ} fi) Y = ent fi (embed Φ Y)
δl≡ (restrictF {Φ = Φ} {ηL = ηL} fi) Y =
  trans (δl≡ fi (embed Φ Y))
    (cong ＇_ (sym (toRenameᵗ-∘ ηL (embedᶜ Φ) Y)))
δr≡ (restrictF fi) Y = δr≡ fi Y
leaf≡ (restrictF {Φ = Φ} fi) Y = leaf≡ fi (embed Φ Y)
tagP (restrictF {Φ = Φ} {w = w} {ηL = ηL} fi) {X} x with diag-↔ x
... | refl =
  trans (cong (tag w) (toRenameᵗ-∘ ηL (embedᶜ Φ) X))
    (tagP fi (embed↔ (noOrphan fi) X))
tagO (restrictF fi) o = ⊥-elim (diag-no-only o)
entL (restrictF {Φ = Φ} {ηL = ηL} fi) Y =
  trans (entL fi (embed Φ Y))
    (cong ＇_ (sym (toRenameᵗ-∘ ηL (embedᶜ Φ) Y)))
rsealP (restrictF fi) {X} x with diag-↔ x
... | refl = rsealP fi (embed↔ (noOrphan fi) X)
noOrphan (restrictF fi) o = diag-no-orphan o
