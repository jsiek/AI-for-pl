module proof.LR.IdentityCast where

-- File Charter:
--   * Identity casts `refl∼ T` (notes/logrel-dgg.md, Section 6.9, item
--     6): an identity step (`id` at an atom) or inert (a function or
--     `∀` proxy, `reflShape`); `refl∼` commutes with `sym∼`, renaming,
--     substitution at identity casts and opening (`refl-sym`,
--     `refl-rename`, `refl-subst`, `refl-open`, `open-•`), and a
--     renamed embedded identity cast is the identity cast at the
--     renamed type (`ren-refl`).
--   * The cast lemma's base cases at a variable whose casts are
--     identities at a variable (`idVarL`, `idVarLR`; `selfO-id`,
--     `selfPL-id`, `selfP-id` at a variable whose source and target
--     entries agree).  A `∀` clause's new variable is a store name
--     (notes/step2-design.md, "The relation's `∀` clauses"), so its
--     identity cast is `id` at a variable: one step, and the value is
--     related at the same entry.  Step 1a's identity-cast lemma over
--     the semantic leaves (`identityCast`, its leaf closure
--     `leafBelowS-closed`) is gone with them: it served only to close
--     those leaves.
--   * Stage plumbing for clauses read at a lower stage (`toℰ`,
--     `fromℰ`) and one left step before any stage up to n
--     (`ℰ-stepL≤`).

open import Data.Fin using (zero; suc)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (Σ-syntax; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Types
open import Consistency
open import Coercion using (⌈_⌉; renameᵐ⇝)
import Coercion as C
open import CastTerms using (Term; Value; _⟨_⟩; Inert; fun; all)
open import Reduction using (_—→_; β-id)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.InterpProps using (ℰᵍ-map; entry-≡)
open import proof.LR.Monotone using (𝒱≤-cast)
open import proof.LR.ConvBase using (ℰ-steps?; stay; step; ℰ-app-steps)
open import proof.LR.SubstLemma using (substᵗ-∘; to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.CastLemma using (CastRel)
open import proof.LR.CastCases2 using (⌈⌉ˢ-ren)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Identity casts
------------------------------------------------------------------------

-- an identity cast is an identity step or inert
reflShape : ∀ {Θ} {μ : Env∼ Θ} (T : Ty Θ)
  → (Σ[ a ∈ Atom T ] ⌈ refl∼ {μ = μ} T ⌉ ≡ C.id a)
    ⊎ Inert ⌈ refl∼ {μ = μ} T ⌉
reflShape (＇ X) = inj₁ (＇ X , refl)
reflShape (‵ ι) = inj₁ (‵ ι , refl)
reflShape ★ = inj₁ (★ , refl)
reflShape (A ⇒ B) = inj₂ fun
reflShape (`∀ A) = inj₂ all

refl-transport : ∀ {Θ} {μ ν : Env∼ Θ} (eq : Env∼Eq μ ν) (A : Ty Θ)
  → transport-env∼ eq (refl∼ A) ≡ refl∼ A
refl-transport eq (＇ X) = refl
refl-transport eq (‵ ι) = refl
refl-transport eq ★ = refl
refl-transport eq (A ⇒ B) =
  cong₂ _↦_ (refl-transport (flipEnv∼Eq eq) A) (refl-transport eq B)
refl-transport eq (`∀ A) = cong ∀ᶜ_ (refl-transport (extEnv∼Eq eq) A)

refl-sym : ∀ {Θ} {μ : Env∼ Θ} (A : Ty Θ)
  → sym∼ (refl∼ {μ = μ} A) ≡ refl∼ A
refl-sym (＇ X) = refl
refl-sym (‵ ι) = refl
refl-sym ★ = refl
refl-sym (A ⇒ B) = cong₂ _↦_ (refl-sym A) (refl-sym B)
refl-sym (`∀ A) =
  cong ∀ᶜ_ (trans (cong (transport-env∼ flip-extᵐ) (refl-sym A))
    (refl-transport flip-extᵐ A))

refl-rename : ∀ {Θ Θ′} {μ : Env∼ Θ} {μ′ : Env∼ Θ′} (ρ : Θ ⇒ʳ Θ′)
    (h : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X) (A : Ty Θ)
  → rename∼ {μ = μ} {μ′ = μ′} ρ h (refl∼ A) ≡ refl∼ (renameᵗ ρ A)
refl-rename ρ h (＇ X) = refl
refl-rename ρ h (‵ ι) = refl
refl-rename ρ h ★ = refl
refl-rename {μ = μ} {μ′} ρ h (A ⇒ B) =
  cong₂ _↦_ (refl-rename {μ = flipᵐ μ} {μ′ = flipᵐ μ′} ρ _ A)
    (refl-rename ρ h B)
refl-rename {μ = μ} {μ′} ρ h (`∀ A) =
  cong ∀ᶜ_ (refl-rename {μ = extᵐ μ} {μ′ = extᵐ μ′} (extᵗ ρ) _ A)

-- a substitution whose casts at the variables are identity casts
refl-subst : ∀ {Θ Θ′} {μ : Env∼ Θ} {ν : Env∼ Θ′} {σ : Θ ⇒ˢ Θ′}
    (s : SubstEnv∼ μ ν σ)
  → (∀ X → SubstEnv∼.self s X ≡ refl∼ (σ X))
  → ∀ A → subst∼ s (refl∼ A) ≡ refl∼ (substᵗ σ A)
refl-subst s hs (＇ X) = hs X
refl-subst s hs (‵ ι) = refl
refl-subst s hs ★ = refl
refl-subst {σ = σ} s hs (A ⇒ B) =
  cong₂ _↦_
    (refl-subst (flip-SubstEnv∼ s)
      (λ X → trans (cong sym∼ (hs X)) (refl-sym (σ X))) A)
    (refl-subst s hs B)
refl-subst {ν = ν} {σ = σ} s hs (`∀ A) =
  cong ∀ᶜ_ (refl-subst (ext-SubstEnv∼ s) hs′ A)
  where
  hs′ : ∀ X → SubstEnv∼.self (ext-SubstEnv∼ s) X ≡ refl∼ (extsᵗ σ X)
  hs′ zero = refl
  hs′ (suc X) =
    trans (cong (rename∼ {μ = ν} {μ′ = extᵐ ν} suc _) (hs X))
      (refl-rename {μ = ν} {μ′ = extᵐ ν} suc _ (σ X))

-- the identity cast, opened at T
refl-open : ∀ {Θ} {μ : Env∼ Θ} (A : Ty (suc Θ)) (T : Ty Θ)
  → (refl∼ {μ = extᵐ μ} A) [ T ]ᶜ ≡ refl∼ (A [ T ]ᵗ)
refl-open A T = refl-subst _ (λ X → refl) A

-- opening a body substituted under a binder
open-• : ∀ {Θ Θ′} (σ : Θ ⇒ˢ Θ′) (T : Ty Θ′) (A : Ty (suc Θ))
  → substᵗ (T •ˢ σ) A ≡ (substᵗ (extsᵗ σ) A) [ T ]ᵗ
open-• σ T A =
  sym (trans (substᵗ-∘ (singleSubᵗ T) (extsᵗ σ) A) (substᵗ-cong A eq))
  where
  eq : ∀ X → substᵗ (singleSubᵗ T) (extsᵗ σ X) ≡ (T •ˢ σ) X
  eq zero = refl
  eq (suc X) = shift-openᵗ (σ X) T

-- a renamed identity cast is the identity cast at the renamed type
ren-refl : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) {μ : Env∼ Θ} (V : Term Θ′) (T : Ty Θ)
    {T′} → T′ ≡ renameᵗ (toRenameᵗ ρ) T
  → V ⟨ renameᵐ⇝ ρ ⌈ refl∼ {μ = μ} T ⌉ ⟩
    ≡ V ⟨ ⌈ refl∼ {μ = renameEnv∼ ρ μ} T′ ⌉ ⟩
ren-refl ρ {μ} V T refl =
  cong (λ c → V ⟨ c ⟩)
    (trans (⌈⌉ˢ-ren (toRenameᵗ ρ) (renameEnv∼-preserves ρ μ)
        (renameEnv∼-preserves ρ μ) (refl∼ T) C.none C.none)
      (cong ⌈_⌉ (refl-rename {μ = μ} {μ′ = renameEnv∼ ρ μ} (toRenameᵗ ρ)
        (renameEnv∼-preserves ρ μ) T)))

------------------------------------------------------------------------
-- Stage plumbing
------------------------------------------------------------------------

toℰ : ∀ d {n n′} (le : n′ ≤′ n) {Φ : Corr Δ Δ′} {A A′}
    (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → ℰᵍ d n′ w (λ le′ w′ e → 𝒱≤ d (≤′-trans le′ le) p w′ (δ ↑ᴵ e)) Ml Mr
  → ℰ d n′ p w δ Ml Mr
toℰ d le p w =
  ℰᵍ-map d _ w (λ le′ w′ e V V′ → 𝒱≤-cast d (≤′-trans le′ le) le′ p w′)

fromℰ : ∀ d {n n′} (le : n′ ≤′ n) {Φ : Corr Δ Δ′} {A A′}
    (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → ℰ d n′ p w δ Ml Mr
  → ℰᵍ d n′ w (λ le′ w′ e → 𝒱≤ d (≤′-trans le′ le) p w′ (δ ↑ᴵ e)) Ml Mr
fromℰ d le p w =
  ℰᵍ-map d _ w (λ le′ w′ e V V′ → 𝒱≤-cast d le′ (≤′-trans le′ le) p w′)

-- one left step, then any stage up to n
ℰ-stepL≤ : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml′ Mr}
  → Ml —→ Ml′ → (∀ {s} → s ≤ n → ℰ d s p w δ Ml′ Mr)
  → ℰ d n p w δ Ml Mr
ℰ-stepL≤ d n p w sl k =
  ℰ-app-steps d p w nothing ≤-refl sl refl (λ s≤ _ → k s≤)

------------------------------------------------------------------------
-- The cast lemma's base cases at an identity at a variable
------------------------------------------------------------------------

-- the left cast is the identity at a variable: one step
idVarL : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A A′ B B′}
    (p : Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′) w
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)} {Y}
  → (∀ {V V′} → 𝒱 d k p w δs V V′ → 𝒱 d k r w δt V V′)
  → CastRel d k p r w δs δt (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩) (λ V → V)
idVarL d k p r w f vl vr a =
  ℰ-steps? d k r w (step (β-id vl)) stay vl vr (f a)

-- both casts are identities at variables: one step each
idVarLR : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A A′ B B′}
    (p : Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′) w
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
    {μ′ : Env∼ (storeR w)} {Y Y′}
  → (∀ {V V′} → 𝒱 d k p w δs V V′ → 𝒱 d k r w δt V V′)
  → CastRel d k p r w δs δt (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩)
      (λ V → V ⟨ C.id {μ = μ′} (＇ Y′) ⟩)
idVarLR d k p r w f vl vr a =
  ℰ-steps? d k r w (step (β-id vl)) (step (β-id vr)) vl vr (f a)

-- `VarI.selfO` at a left-only variable whose source and target
-- entries agree and whose cast is the identity at a variable (a `∀`
-- clause's new name)
selfO-id : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {Z} (o : Φs ∋ Z only)
    (o′ : Φt ∋ Z only) w {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → leaf δs Z ≡ leaf δt Z → ∀ {μ : Env∼ (ΔL w)} {Y}
  → CastRel d k (X⊑★ o) (X⊑★ o′) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩) (λ V → V)
selfO-id d k o o′ w eq =
  idVarL d k (X⊑★ o) (X⊑★ o′) w
    (λ a → to (𝒱-X★ d k o′ w) (entry-≡ d k w eq (from (𝒱-X★ d k o w) a)))

-- `VarI.selfPL` and `VarI.selfP` likewise at a paired variable
selfPL-id : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {Z Y′} (x : Φs ∋ Z ↔ Y′)
    (x′ : Φt ∋ Z ↔ Y′) w {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → leaf δs Z ≡ leaf δt Z → ∀ {μ : Env∼ (ΔL w)} {Y}
  → CastRel d k (X⊑Y x) (X⊑Y x′) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩) (λ V → V)
selfPL-id d k x x′ w eq =
  idVarL d k (X⊑Y x) (X⊑Y x′) w
    (λ a → to (𝒱-XY d k x′ w) (entry-≡ d k w eq (from (𝒱-XY d k x w) a)))

selfP-id : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {Z Y′} (x : Φs ∋ Z ↔ Y′)
    (x′ : Φt ∋ Z ↔ Y′) w {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → leaf δs Z ≡ leaf δt Z → ∀ {μ : Env∼ (ΔL w)} {μ′ : Env∼ (storeR w)}
    {Y Y″}
  → CastRel d k (X⊑Y x) (X⊑Y x′) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩) (λ V → V ⟨ C.id {μ = μ′} (＇ Y″) ⟩)
selfP-id d k x x′ w eq =
  idVarLR d k (X⊑Y x) (X⊑Y x′) w
    (λ a → to (𝒱-XY d k x′ w) (entry-≡ d k w eq (from (𝒱-XY d k x w) a)))
