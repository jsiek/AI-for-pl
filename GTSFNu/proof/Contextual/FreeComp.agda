module proof.Contextual.FreeComp where

-- File Charter:
--   * The free theorem of `∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y` for compiled
--     programs: if F [ A ] [ B ] f a returns a value, then it is
--     contextually equivalent to f a (`free-comp`).
--   * The two results need not be equal: F's result went through a, under
--     reflexive proxies, and the two runs allocate different names.
--   * `proof.LR.FreeComp` (parametricity) gives a run of f from a under
--     proxies; the simulation runs f from a itself in step with it.

open import Data.Fin using (suc)
open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; trans; subst)

open import Types
open import Consistency
open import CastTerms hiding (subst)
open import Reduction hiding (keep)
open import Elaborate using (compileᴱ)
import GradualTerms as G
open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)
open import proof.CompileTyping using (⊢tyApp; compileᴱ-typing)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (toRename-id-eq)
open import proof.Reduction.Determinism using (det-steps)
open import proof.LR.FreeK using (Proxied; bare; proxy; proxied-typed)
open import proof.LR.FreeTheorems using (∅⊢_⦂_; IsTm; isTm-typed)
open import proof.LR.FreeComp using (CBody; cApp₂; Answer; answer; comp)
open import proof.LR.Guarantee using (↠→^)
open import proof.LR.Semantic using (liftsᵗ)
open import proof.LR.Steps
open import proof.Contextual.Related
open import proof.Contextual.Advance
open import ContextualEquivalence using (_≈ᶜᵗˣ_)
open import proof.Contextual.Equivalence
import proof.Contextual.Simulation as Sim

private
  variable
    Δ Δ′ m n : TyCtx

open Sim NoHoles (λ ()) (λ ()) (λ ()) using (sim)

------------------------------------------------------------------------
-- a closed term is related to itself, renamed and under proxies
------------------------------------------------------------------------

lefts : ∀ m → Nm m 0
lefts zero = []
lefts (suc m) = left (lefts m)

self : ∀ {a : Term 0} {T} {M : Term m}
  → ∅⊢ a ⦂ T → IsTm a M → NoHoles ∣ lefts m ⊢ M ≍ a
self {m = m} {a} t (ρ , refl) =
  subst (λ N → NoHoles ∣ lefts m ⊢ renameᵗᵐ ρ a ≍ N) (renameᵗᵐ-id a)
    (≍-ren {ρ = ρ} {ρ′ = id↪ᵗ} (λ ()) (≍-refl t))

proxied-self : ∀ {a : Term 0} {T} {M : Term m}
  → ∅⊢ a ⦂ T → Proxied T a M → NoHoles ∣ lefts m ⊢ M ≍ a
proxied-self t (bare i) = self t i
proxied-self t (proxy p r _ _) = ≍-proxyˡ (proxied-self t p) r

------------------------------------------------------------------------
-- Renaming the left side alone
------------------------------------------------------------------------

pushˡ : (ρ : m ↪ᵗ Δ) (ν : Nm m n)
  → Σ[ ν′ ∈ Nm Δ n ] Carry ν ν′ (toRenameᵗ ρ) (λ Y → Y)
pushˡ (skip ρ) ν with pushˡ ρ ν
pushˡ (skip ρ) ν | ν′ , h = left ν′ , λ x → left↑ (h x)
pushˡ ρ (right ν) with pushˡ ρ ν
pushˡ ρ (right ν) | ν′ , h = right ν′ , λ { (right↑ x) → right↑ (h x) }
pushˡ empty [] = [] , λ ()
pushˡ (keep ρ) (both ν) with pushˡ ρ ν
pushˡ (keep ρ) (both ν) | ν′ , h =
  both ν′ , λ { here → here ; (both↑ x) → both↑ (h x) }
pushˡ (keep ρ) (left ν) with pushˡ ρ ν
pushˡ (keep ρ) (left ν) | ν′ , h = left ν′ , λ { (left↑ x) → left↑ (h x) }

renˡ : ∀ (ρ : m ↪ᵗ Δ) {ν : Nm m n} {M M′}
  → NoHoles ∣ ν ⊢ M ≍ M′
  → Σ[ ν′ ∈ Nm Δ n ] (NoHoles ∣ ν′ ⊢ renameᵗᵐ ρ M ≍ M′)
renˡ ρ {ν} {M′ = M′} r with pushˡ ρ ν
renˡ ρ {ν} {M′ = M′} r | ν′ , h =
  ν′ , subst (λ N → NoHoles ∣ ν′ ⊢ _ ≍ N) (renameᵗᵐ-id M′)
    (≍-ren {ρ = ρ} {ρ′ = id↪ᵗ} h′ r)
  where
  h′ : Carry ν ν′ (toRenameᵗ ρ) (toRenameᵗ id↪ᵗ)
  h′ {X} {Y} x rewrite toRename-id-eq Y = h x

------------------------------------------------------------------------
-- What f returns from a under proxies is what it returns from a
------------------------------------------------------------------------

answer-twin : ∀ {A B f a} {W : Term m}
  → ∅⊢ f ⦂ (A ⇒ B) → ∅⊢ a ⦂ A → Answer A f a W
  → Σ[ n ∈ TyCtx ] Σ[ χs ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
    ((f · a —↠[ χs ] W′) × Value W′
      × Σ[ ν ∈ Nm m n ] (NoHoles ∣ ν ⊢ W ≍ W′))
answer-twin tf ta (answer i j vᵃ r u ρ refl) with ↠→^ r
answer-twin tf ta (answer i j vᵃ r u ρ refl) | k , r₁
    with sim (⊢· (isTm-typed {Σ = liftsᵗ _} i refl tf)
               (proxied-typed j refl ta)) (⊢· tf ta)
             (≍-· (self tf i) (proxied-self ta j)) r₁ (inj₁ u)
answer-twin tf ta (answer i j vᵃ r u ρ refl) | k , r₁
    | adv r₂ r′ _ (e , f) with det-steps r₂ r₁
answer-twin tf ta (answer i j vᵃ r () ρ refl) | k , r₁
    | adv r₂ r′ _ (e , inj₂ (refl , _)) | refl
answer-twin tf ta (answer i j vᵃ r u ρ refl) | k , r₁
    | adv r₂ r′ _ (e , inj₁ (_ , w)) | refl =
  _ , _ , _ , r′ , w , renˡ ρ e

------------------------------------------------------------------------
-- The free theorem
------------------------------------------------------------------------

-- an application that returns takes a step
app-returns : ∀ {L M : Term 0} {χs : StoreChanges 0 m} {W : Term m}
  → L · M —↠[ χs ] W → Value W → Returns (L · M) W
app-returns r w with ↠→^ r
app-returns r () | zero , none
app-returns r w | suc k , s = returns s w

-- F [ A ] [ B ] has type (A ⇒ B) ⇒ A ⇒ B
instance-typed : ∀ {M : G.GTerm zero} (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (`∀ CBody))
    (A B : Ty 0)
  → ∅⊢ cApp₂ (compileᴱ M⊢) A B ⦂ ((A ⇒ B) ⇒ A ⇒ B)
instance-typed M⊢ A B =
  subst (λ T → ∅⊢ cApp₂ (compileᴱ M⊢) A B ⦂ ((T ⇒ B) ⇒ T ⇒ B)) unshift
    (⊢tyApp (⊢tyApp (compileᴱ-typing M⊢)))
  where
  unshift : ⇑ᵗ A [ B ]ᵗ ≡ A
  unshift = trans (substᵗ-rename (singleSubᵗ B) suc A) (substᵗ-id A)

free-comp : ∀ {M : G.GTerm zero} (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (`∀ CBody))
    {A B : Ty 0} {f a : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m} {W : Term m}
  → Value f → Value a → ∅⊢ f ⦂ (A ⇒ B) → ∅⊢ a ⦂ A
  → cApp₂ (compileᴱ M⊢) A B · f · a —↠[ χs ] W → Value W
  → cApp₂ (compileᴱ M⊢) A B · f · a ≈ᶜᵗˣ f · a
free-comp M⊢ vf va tf ta r w with answer-twin tf ta (comp M⊢ vf va tf ta r w)
free-comp M⊢ vf va tf ta r w | _ , _ , _ , r′ , w′ , _ , e =
  twins-≈ (twins (⊢· (⊢· (instance-typed M⊢ _ _) tf) ta) (⊢· tf ta)
    (app-returns r w) (app-returns r′ w′) e)
