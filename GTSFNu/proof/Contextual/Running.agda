module proof.Contextual.Running where

-- File Charter:
--   * Programs are related in every world when what they return is
--     (notes/one-relation.md).
--   * `M ⇝ N`: the closed program M runs to N, whose type variables are
--     renamed into the store of the run.  N need not mention the names
--     the run created.
--   * `⇝-⊨`: if M ⇝ N and M′ ⇝ N′, then M and M′ are related whenever N
--     and N′ are.  In any world, M runs as it does from the empty store,
--     with the new names on top (`run-in`), and backward reduction goes
--     from N back to M.
--   * `⇝-≃`: so a program that runs to a compiled program N is
--     contextually equivalent to N.
--   * `free-id-≃`, `free-const-≃`, `free-choice-≃`: the free theorems at
--     ∀X. X ⇒ X, ∀X. X ⇒ ι and ∀X. X ⇒ X ⇒ X, as equivalences: an
--     instance that returns a value is contextually equivalent to its
--     argument, to a constant, or to one of its two arguments.

open import Data.Fin using (zero; suc)
open import Data.List using ([])
open import Data.Maybe using (nothing)
open import Data.Nat.Properties using (m≤n+m)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Types
open import Consistency using (_↪ᵗ_; empty; keep; skip; toRenameᵗ; ε↪ᵗ)
open import CastTerms using (Term; Subst; Value; renameᵗᵐ; _·_; `_; $;
  ⟨_,_,_⟩; _⊢_⦂_; ⊢·; ⊢$)
import CastTerms as CT
open import Primitives using (Const; κℕ; κ𝔹; constTy)
open import TyStore using (TyStore)
import GradualTerms as G
open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)
open import Elaborate using (compileᴱ; tyApp)
open import Reduction using (StoreChanges; []; _—↠[_]_; ↠-refl)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.CompileTyping using (⊢tyApp; compileᴱ-typing;
  compileᴱ-value)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.WorldProps
open import proof.LR.Relation
open import proof.LR.Steps
open import proof.LR.Expression using (ℰ-anti-≺; ℰ-anti-≻; ℰ-down)
open import proof.LR.CompatSubst using (subst-id)
open import proof.LR.Semantic
open import proof.LR.Guarantee using (↠→^)
open import proof.LR.FreeTheorems using (∅⊢_⦂_; IsTm; X; ident;
  const; choice)
open import proof.Contextual.Related using (ε-unique; ren-ε; ∅⊢-ren;
  subst-closed)
open import proof.Contextual.RenameRun using (up; upχs; run-in)
open import proof.Contextual.Equivalence using (base-stays)
open import proof.Contextual.Approximation
open import proof.LR.Refl using (reflᵖ)
open import proof.TypeSafety.Preservation using (multi-preservation)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Running to a term, up to renaming
------------------------------------------------------------------------

infix 3 _⇝_

_⇝_ : Term 0 → Term 0 → Set
M ⇝ N = Σ[ m ∈ TyCtx ] Σ[ χs ∈ StoreChanges 0 m ]
  (M —↠[ χs ] renameᵗᵐ ε↪ᵗ N)

⇝-refl : ∀ {N} → N ⇝ N
⇝-refl {N} = 0 , [] , subst (λ T → N —↠[ [] ] T) (sym (renameᵗᵐ-id N)) ↠-refl

IsTm-⇝ : ∀ {M N : Term 0} {m} {χs : StoreChanges 0 m} {W : Term m}
  → M —↠[ χs ] W → IsTm N W → M ⇝ N
IsTm-⇝ r (ρ , refl) rewrite ε-unique ρ = _ , _ , r

-- the same run, in the store Θ
in-store : ∀ Θ {k m} {M N : Term 0} {χs : StoreChanges 0 m}
  → M —→^ k [ χs ] renameᵗᵐ ε↪ᵗ N
  → renameᵗᵐ ε↪ᵗ M —→^ k [ upχs Θ χs ] renameᵗᵐ ε↪ᵗ N
in-store Θ {k} {m} {M} {N} {χs} r =
  subst (λ T → renameᵗᵐ ε↪ᵗ M —→^ k [ upχs Θ χs ] T) (ren-ε (up m Θ) N)
    (run-in Θ r)

------------------------------------------------------------------------
-- Tags for the names of a run
------------------------------------------------------------------------

-- t at the old names, d at the new ones
along : ∀ {T : Set₁} → Δ ↪ᵗ Δ′ → (TyVar Δ → T) → (TyVar Δ′ → T)
  → TyVar Δ′ → T
along empty t d Y = d Y
along (keep η) t d zero = t zero
along (keep η) t d (suc Y) = along η (λ X → t (suc X)) (λ X → d (suc X)) Y
along (skip η) t d zero = d zero
along (skip η) t d (suc Y) = along η t (λ X → d (suc X)) Y

along-old : ∀ {T : Set₁} (η : Δ ↪ᵗ Δ′) (t : TyVar Δ → T) d X
  → along η t d (toRenameᵗ η X) ≡ t X
along-old (keep η) t d zero = refl
along-old (keep η) t d (suc X) = along-old η _ _ X
along-old (skip η) t d X = along-old η t _ X

-- a tag for a name that no value mentions
unused : TyVar Δ → Tag Δ Δ′
unused X = nothing , seals X [] [] (desc (ι⊑ι {Φ = []} {ι = `ℕ}) []ᵛ []ᵛ)

------------------------------------------------------------------------
-- Closed programs in a world
------------------------------------------------------------------------

fund-closed : ∀ {w ηL ηR} {δ : Interp 0 0 (ΔL w) (ΔR w)}
  → FundI [] w ηL ηR δ
ent fund-closed ()
δl≡ fund-closed ()
δr≡ fund-closed ()
leaf≡ fund-closed ()
tagP fund-closed ()
tagO fund-closed ()
entL fund-closed ()
rsealP fund-closed ()
noOrphan fund-closed ()

close-closed : ∀ {Θ M A} (η : 0 ↪ᵗ Θ) (σ : Subst Θ) → ∅⊢ M ⦂ A
  → close η σ M ≡ renameᵗᵐ ε↪ᵗ M
close-closed {M = M} η σ t =
  trans (cong (λ ρ → CT.subst σ (renameᵗᵐ ρ M)) (ε-unique η))
    (subst-closed σ (λ ()) (∅⊢-ren {Σ = liftsᵗ _} t))

-- what a run arrives at, in the world with the run's names
module _ {A} {N N′ : Term 0} (h : [] ⊨ N ⊑ N′ ⦂ A) where

  at-world : ∀ d n w (δ : Interp 0 0 (ΔL w) (ΔR w))
    → ℰ d n (reflᵖ A) w δ (renameᵗᵐ ε↪ᵗ N) (renameᵗᵐ ε↪ᵗ N′)
  at-world d n w δ =
    subst₂ (ℰ d n (reflᵖ A) w δ) (subst-id `_ (λ x → refl) _)
      (subst-id `_ (λ x → refl) _)
      (run h d n w ε↪ᵗ ε↪ᵗ δ fund-closed `_ `_ (λ ()))

  back : ∀ d n w (δ : Interp 0 0 (ΔL w) (ΔR w)) {M M′ : Term 0}
    → M ⇝ N → M′ ⇝ N′
    → ℰ d n (reflᵖ A) w δ (renameᵗᵐ ε↪ᵗ M) (renameᵗᵐ ε↪ᵗ M′)
  back d n w δ (_ , _ , r) (_ , χs′ , r′) with ↠→^ r | ↠→^ r′
      | steps (pre w) (upχs (storeR w) χs′)
  back ≺ n w δ (_ , χs , r) (_ , χs′ , r′) | j , s | k , s′
      | _ , _ , ρ , st =
    ℰ-down ≺ (m≤n+m n j) (reflᵖ A) w
      (ℰ-anti-≺ (reflᵖ A) (in-store (ΔL w) s)
        (steps→↠ (in-store (storeR w) s′)) st
        (along (embedᶜˢ (upχs (ΔL w) χs)) old unused)
        (along-old (embedᶜˢ (upχs (ΔL w) χs)) old unused)
        (at-world ≺ n _ _))
    where
    old = λ X → renameTag (embedᶜˢ (upχs (ΔL w) χs)) ρ (tag w X)
  back ≻ n w δ (_ , χs , r) (_ , χs′ , r′) | j , s | k , s′
      | _ , _ , ρ , st =
    ℰ-down ≻ (m≤n+m n k) (reflᵖ A) w
      (ℰ-anti-≻ (reflᵖ A) (steps→↠ (in-store (ΔL w) s))
        (in-store (storeR w) s′) st
        (along (embedᶜˢ (upχs (ΔL w) χs)) old unused)
        (along-old (embedᶜˢ (upχs (ΔL w) χs)) old unused)
        (at-world ≻ n _ _))
    where
    old = λ X → renameTag (embedᶜˢ (upχs (ΔL w) χs)) ρ (tag w X)

  ⇝-⊨ : ∀ {M M′} → ∅⊢ M ⦂ A → ∅⊢ M′ ⦂ A → M ⇝ N → M′ ⇝ N′
    → [] ⊨ M ⊑ M′ ⦂ A
  typedR (⇝-⊨ t t′ r r′) = t′
  run (⇝-⊨ t t′ r r′) d n w ηL ηR δ f σL σR G =
    subst₂ (ℰ d n (reflᵖ A) w δ) (sym (close-closed ηL σL t))
      (sym (close-closed ηR σR t′)) (back d n w δ r r′)

compiled⊢ : ∀ {N : G.GTerm 0} {A : Ty 0} (N⊢ : 0 ∣ᴳ [] ⊢ N ⦂ A)
  → ∅⊢ compileᴱ N⊢ ⦂ A
compiled⊢ N⊢ = compileᴱ-typing N⊢

-- a program that runs to a compiled one is equivalent to it
⇝-≃ : ∀ {M : Term 0} {N : G.GTerm 0} {A : Ty 0}
    (N⊢ : 0 ∣ᴳ [] ⊢ N ⦂ A) → ∅⊢ M ⦂ A → M ⇝ compileᴱ N⊢
  → [] ⊢ M ≃ compileᴱ N⊢ ⦂ A
⇝-≃ N⊢ t r =
  ⊨-≃ {Γ = []} (⇝-⊨ (refl⊨ N⊢) t tN r ⇝-refl)
    (⇝-⊨ (refl⊨ N⊢) tN t ⇝-refl r)
  where
  tN = compiled⊢ N⊢

------------------------------------------------------------------------
-- Free theorems as contextual equivalences
------------------------------------------------------------------------

module _ {F : G.GTerm 0} {T : Ty 0} {a : G.GTerm 0}
    (a⊢ : 0 ∣ᴳ [] ⊢ a ⦂ T) (va : G.Value a) {m} {χs : StoreChanges 0 m}
    {W : Term m} where

  private
    A = compileᴱ a⊢
    vA = compileᴱ-value va a⊢
    tA = compiled⊢ a⊢

  free-id-≃ : (F⊢ : 0 ∣ᴳ [] ⊢ F ⦂ `∀ (X ⇒ X))
    → tyApp (compileᴱ F⊢) (X ⇒ X) T · A —↠[ χs ] W → Value W
    → [] ⊢ tyApp (compileᴱ F⊢) (X ⇒ X) T · A ≃ A ⦂ T
  free-id-≃ F⊢ r w with ident F⊢ vA vA tA r w
  free-id-≃ F⊢ r w | i , _ =
    ⇝-≃ a⊢ (⊢· (⊢tyApp (compiled⊢ F⊢)) tA) (IsTm-⇝ r i)

  free-const-≃ : ∀ {ι} (F⊢ : 0 ∣ᴳ [] ⊢ F ⦂ `∀ (X ⇒ ‵ ι))
    → tyApp (compileᴱ F⊢) (X ⇒ ‵ ι) T · A —↠[ χs ] W → Value W
    → Σ[ κ ∈ Const ]
        ([] ⊢ tyApp (compileᴱ F⊢) (X ⇒ ‵ ι) T · A ≃ $ κ ⦂ ‵ ι)
  free-const-≃ {ι} F⊢ r w with const F⊢ vA vA tA r w
  free-const-≃ {ι} F⊢ r w | κ , refl , _ =
    κ , at κ (const-ty κ (subst (λ B → ⟨ _ , _ , [] ⟩ ⊢ $ κ ⦂ B)
      (base-stays χs) (multi-preservation tP r))) tP (_ , _ , r)
    where
    tP : ∅⊢ tyApp (compileᴱ F⊢) (X ⇒ ‵ ι) T · A ⦂ ‵ ι
    tP = ⊢· (⊢tyApp (compiled⊢ F⊢)) tA

    const-ty : ∀ {Δ} {Σ : TyStore Δ} κ
      → ⟨ Δ , Σ , [] ⟩ ⊢ $ κ ⦂ ‵ ι → constTy κ ≡ ‵ ι
    const-ty (κℕ n) (⊢$ _) = refl
    const-ty (κ𝔹 b) (⊢$ _) = refl

    at : ∀ {P B} κ → constTy κ ≡ B → ∅⊢ P ⦂ B → P ⇝ $ κ
      → [] ⊢ P ≃ $ κ ⦂ B
    at κ refl t r = ⇝-≃ (G.⊢$ κ) t r

  free-choice-≃ : ∀ {b : G.GTerm 0} (b⊢ : 0 ∣ᴳ [] ⊢ b ⦂ T) → G.Value b
    → (F⊢ : 0 ∣ᴳ [] ⊢ F ⦂ `∀ (X ⇒ X ⇒ X))
    → tyApp (compileᴱ F⊢) (X ⇒ X ⇒ X) T · A · compileᴱ b⊢ —↠[ χs ] W
    → Value W
    → ([] ⊢ tyApp (compileᴱ F⊢) (X ⇒ X ⇒ X) T · A · compileᴱ b⊢ ≃ A ⦂ T)
      ⊎ ([] ⊢ tyApp (compileᴱ F⊢) (X ⇒ X ⇒ X) T · A · compileᴱ b⊢
           ≃ compileᴱ b⊢ ⦂ T)
  free-choice-≃ b⊢ vb F⊢ r w
      with choice F⊢ vA (compileᴱ-value vb b⊢) vA (compileᴱ-value vb b⊢) tA
             (compiled⊢ b⊢) r w
  free-choice-≃ b⊢ vb F⊢ r w | _ , _ , _ , _ , _ , inj₁ (i , _) =
    inj₁ (⇝-≃ a⊢ (⊢· (⊢· (⊢tyApp (compiled⊢ F⊢)) tA)
      (compiled⊢ b⊢)) (IsTm-⇝ r i))
  free-choice-≃ b⊢ vb F⊢ r w | _ , _ , _ , _ , _ , inj₂ (i , _) =
    inj₂ (⇝-≃ b⊢ (⊢· (⊢· (⊢tyApp (compiled⊢ F⊢)) tA)
      (compiled⊢ b⊢)) (IsTm-⇝ r i))
