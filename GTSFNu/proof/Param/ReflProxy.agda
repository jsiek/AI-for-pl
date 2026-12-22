{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.ReflProxy (res : Resizing) where

-- File Charter:
--   * Values under reflexive proxies are related to the values without
--     them (notes/idwrap-paper-check.md, Sections 3, 6 and 7).
--     Example: if `(g, g′)` is related at `ℕ ⇒ ℕ`, so is
--     `(g ⟨id ↦ id⟩, g′)`, and `(I ⟨∀ᶜ (id ↦ id)⟩, I′)` at `∀X. X ⇒ X`.
--   * The typing premise: the proxy `q : S ⇝ T` has `S` and `T` equal to
--     the relation's type `A`, read through the interpretation on the
--     proxy's side (`renameᵗ (σL ρ) A` on the left).  Without it the
--     lemma is false at atoms: `$3 ⟨id ↦ id⟩` is a value, not related to
--     `$3` at `ℕ` (notes/IdWrapRuns.agda, `bad-unrelated`).
--   * `wrapL𝒱`: an inert proxy (`↦`, `∀ᶜ`) on the left keeps the pair
--     in `𝒱`; `wrapLℰ`: any reflexive proxy on the left keeps it in `ℰ`
--     (an `id` steps away).  `wrapR𝒱`, `wrapRℰ`: the mirror images.
--     By induction on the type, and on the stage for the clause's lower
--     stage; the codomain and the `∀` body go through a one-sided bind
--     (`proof.Param.BindSide`).
--   * `argL`, `argR`, `argLR`: a related function applied to a related
--     argument under a proxy on one or both sides.
--   * `idWrapL𝒱`, `idWrapR𝒱`: the corollary for `IdWrap`, values under
--     any number of typed reflexive proxies.  `reflℰ`: proxies around
--     values in a context, which are values or step away.

open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans)

open import Types
open import Consistency using (toRenameᵗ)
open import Coercion hiding (Sealed)
open import CastTerms hiding (subst)
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.BindSide res
open import proof.Param.FreeKit res
  using (Refl⇝; r-id; r-↦; r-∀; Refl-ren; IdWrap; unwrapped; wrapped;
    reflStep; appℰ; ℰ-stepL; wkValue)
open import proof.LR.Frame using (cast)

open Resizing.Resizing res

private
  variable
    Δ m n : ℕ

------------------------------------------------------------------------
-- The proxy's type, along a world extension
------------------------------------------------------------------------

ren-wk : ∀ {m′} (π : Δ ⇒ʳ m) (π′ : Δ ⇒ʳ m′) (p : m ≼ m′)
  → (∀ X → π′ X ≡ wkFin p (π X))
  → ∀ {A : Ty Δ} {S} → S ≡ renameᵗ π A → renameᵗ (wkFin p) S ≡ renameᵗ π′ A
ren-wk π π′ p h {A} refl =
  trans (renameᵗ-comp π (wkFin p) A) (renameᵗ-cong A (λ X → sym (h X)))

-- under the new variable of a `∀` clause
ren-ext : ∀ {m′} (π : Δ ⇒ʳ m) (π′ : suc Δ ⇒ʳ suc m′) (p : m ≼ m′)
  → π′ zero ≡ zero → (∀ X → π′ (suc X) ≡ suc (wkFin p (π X)))
  → ∀ {B : Ty (suc Δ)} {S} → S ≡ renameᵗ (extᵗ π) B
  → renameᵗ (extᵗ (wkFin p)) S ≡ renameᵗ π′ B
ren-ext π π′ p h₀ hs {B} refl =
  trans (renameᵗ-comp (extᵗ π) (extᵗ (wkFin p)) B) (renameᵗ-cong B pt)
  where
  pt : ∀ X → extᵗ (wkFin p) (extᵗ π X) ≡ π′ X
  pt zero = sym h₀
  pt (suc X) = sym (hs X)

module _ {k m′ n′} {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
    (ρ : Interp Δ m n) where

  tyL : ∀ {A : Ty Δ} {S} → S ≡ renameᵗ (σL ρ) A
    → renameᵗ (wkFin (leL e)) S ≡ renameᵗ (σL (ρ ↑ᴵ e)) A
  tyL = ren-wk (σL ρ) (σL (ρ ↑ᴵ e)) (leL e) (σL-wk (leL e) (leR e) ρ)

  tyR : ∀ {A : Ty Δ} {S} → S ≡ renameᵗ (σR ρ) A
    → renameᵗ (wkFin (leR e)) S ≡ renameᵗ (σR (ρ ↑ᴵ e)) A
  tyR = ren-wk (σR ρ) (σR (ρ ↑ᴵ e)) (leR e) (σR-wk (leL e) (leR e) ρ)

  tyL∀ : ∀ {B : Ty (suc Δ)} {S} → S ≡ renameᵗ (extᵗ (σL ρ)) B
    → renameᵗ (extᵗ (wkFin (leL e))) S ≡ renameᵗ (σL (extᴵ (ρ ↑ᴵ e))) B
  tyL∀ = ren-ext (σL ρ) (σL (extᴵ (ρ ↑ᴵ e))) (leL e) refl
    (λ X → trans (σL-wk (≼-step ≼-refl) (≼-step ≼-refl) (ρ ↑ᴵ e) X)
      (cong suc (trans (wkFin-refl _) (σL-wk (leL e) (leR e) ρ X))))

  tyR∀ : ∀ {B : Ty (suc Δ)} {S} → S ≡ renameᵗ (extᵗ (σR ρ)) B
    → renameᵗ (extᵗ (wkFin (leR e))) S ≡ renameᵗ (σR (extᴵ (ρ ↑ᴵ e))) B
  tyR∀ = ren-ext (σR ρ) (σR (extᴵ (ρ ↑ᴵ e))) (leR e) refl
    (λ X → trans (σR-wk (≼-step ≼-refl) (≼-step ≼-refl) (ρ ↑ᴵ e) X)
      (cong suc (trans (wkFin-refl _) (σR-wk (leL e) (leR e) ρ X))))

------------------------------------------------------------------------
-- A proxy on the left
------------------------------------------------------------------------

mutual
  wrapL𝒱 : ∀ k {w : World k m n} {ρ : Interp Δ m n} (A : Ty Δ)
    {μ S T} {q : μ ⊢ S ⇝ T}
    → Refl⇝ q → Inert q → S ≡ renameᵗ (σL ρ) A → T ≡ renameᵗ (σL ρ) A
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
    → 𝒱 k w ρ A (V ⟨ q ⟩) V′
  wrapL𝒱 zero A r i eS eT v v′ h = tt
  wrapL𝒱 (suc k) A r-id () eS eT v v′ h
  wrapL𝒱 (suc k) (＇ X) (r-↦ rc rd) i () eT v v′ h
  wrapL𝒱 (suc k) (‵ ι) (r-↦ rc rd) i () eT v v′ h
  wrapL𝒱 (suc k) ★ (r-↦ rc rd) i () eT v v′ h
  wrapL𝒱 (suc k) (`∀ B) (r-↦ rc rd) i () eT v v′ h
  wrapL𝒱 (suc k) (＇ X) (r-∀ rc) i () eT v v′ h
  wrapL𝒱 (suc k) (‵ ι) (r-∀ rc) i () eT v v′ h
  wrapL𝒱 (suc k) ★ (r-∀ rc) i () eT v v′ h
  wrapL𝒱 (suc k) (A ⇒ B) (r-∀ rc) i () eT v v′ h
  wrapL𝒱 (suc k) {ρ = ρ} (A ⇒ B) (r-↦ rc rd) i refl refl v v′ (h₀ , hf) =
    wrapL𝒱 k (A ⇒ B) (r-↦ rc rd) i refl refl v v′ h₀
    , up (λ {_} {_} w′ e W W′ vW vW′ hW →
        ℰ-antiL k (pure-step (β-⇒ (wkValue (leL e) v) vW))
          (ℰ-bindL k (cast _)
            (argL k A (Refl-ren _ _ rc) (tyL e ρ refl) (tyL e ρ refl)
              (wkValue (leL e) v) vW vW′
              (𝒱-down (A ⇒ B) (mono𝒱 (suc k) e ρ (A ⇒ B) (h₀ , hf)))
              (𝒱-down A hW))
            (contL k B (Refl-ren _ _ rd) (tyL e ρ refl) (tyL e ρ refl))))
  wrapL𝒱 (suc k) {ρ = ρ} (`∀ B) (r-∀ rc) i refl refl v v′ (h₀ , hf) =
    wrapL𝒱 k (`∀ B) (r-∀ rc) i refl refl v v′ h₀
    , up (λ {_} {_} w′ e r →
        ℰ-antiL k (pure-step (β-∀• (wkValue (leL e) v)))
          (ℰ-bindL k (cast _) (ℰ-down k (down hf w′ e r))
            (contL k B (Refl-ren _ _ rc) (tyL∀ e ρ refl) (tyL∀ e ρ refl))))

  -- the argument under a proxy on the left
  argL : ∀ k {w : World k m n} {ρ : Interp Δ m n} (D : Ty Δ) {T : Ty Δ}
    {μ S S′} {c : μ ⊢ S ⇝ S′}
    → Refl⇝ c → S ≡ renameᵗ (σL ρ) D → S′ ≡ renameᵗ (σL ρ) D
    → ∀ {U U′ W W′} → Value U → Value W → Value W′
    → 𝒱 k w ρ (D ⇒ T) U U′ → 𝒱 k w ρ D W W′
    → ℰ k w ρ T (U · (W ⟨ c ⟩)) (U′ · W′)
  argL k D r eS eT u vW vW′ hU hW with reflStep r vW
  argL k D r eS eT u vW vW′ hU hW | inj₁ (_ 《 i 》) =
    appℰ k hU (vW 《 i 》) vW′ (wrapL𝒱 k D r i eS eT vW vW′ hW)
  argL k D r eS eT u vW vW′ hU hW | inj₂ s =
    ℰ-stepL k (ξ-·₂ u (pure-step s) refl) (appℰ k hU vW vW′ hW)

  -- the frame `□ ⟨ d ⟩` on the left, at every stage
  contL : ∀ j {w : World j m n} {ρ : Interp Δ m n} (B : Ty Δ)
    {μ S S′} {d : μ ⊢ S ⇝ S′}
    → Refl⇝ d → S ≡ renameᵗ (σL ρ) B → S′ ≡ renameᵗ (σL ρ) B
    → ContL j w ρ B B (cast d)
  contL zero B r eS eT = tt
  contL (suc j) {ρ = ρ} B r eS eT =
    up (λ {_} {_} w₁ e U U′ vU vU′ hU →
         wrapLℰ (suc j) B (Refl-ren _ _ r) (tyL e ρ eS) (tyL e ρ eT)
           vU vU′ hU)
    , contL j B r eS eT

  wrapLℰ : ∀ k {w : World k m n} {ρ : Interp Δ m n} (A : Ty Δ)
    {μ S T} {q : μ ⊢ S ⇝ T}
    → Refl⇝ q → S ≡ renameᵗ (σL ρ) A → T ≡ renameᵗ (σL ρ) A
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
    → ℰ k w ρ A (V ⟨ q ⟩) V′
  wrapLℰ k A r eS eT v v′ h with reflStep r v
  wrapLℰ k A r eS eT v v′ h | inj₁ (_ 《 i 》) =
    ℰ-val k (v 《 i 》) v′ (wrapL𝒱 k A r i eS eT v v′ h)
  wrapLℰ k A r eS eT v v′ h | inj₂ s =
    ℰ-stepL k (pure-step s) (ℰ-val k v v′ h)

------------------------------------------------------------------------
-- A proxy on the right: its steps are free
------------------------------------------------------------------------

-- one pure right step
ℰ-stepR : ∀ k {w : World k m n} {ρ : Interp Δ m n} {A M} {M′ M₁′ : Term n}
  → M′ —→[ keep ] M₁′ → ℰ k w ρ A M M₁′ → ℰ k w ρ A M M′
ℰ-stepR k {w = w} {ρ} s h =
  ℰ-antiR k (⊒-refl {w = w}) (↠-step s ↠-refl)
    (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl h)

mutual
  wrapR𝒱 : ∀ k {w : World k m n} {ρ : Interp Δ m n} (A : Ty Δ)
    {μ S T} {q : μ ⊢ S ⇝ T}
    → Refl⇝ q → Inert q → S ≡ renameᵗ (σR ρ) A → T ≡ renameᵗ (σR ρ) A
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
    → 𝒱 k w ρ A V (V′ ⟨ q ⟩)
  wrapR𝒱 zero A r i eS eT v v′ h = tt
  wrapR𝒱 (suc k) A r-id () eS eT v v′ h
  wrapR𝒱 (suc k) (＇ X) (r-↦ rc rd) i () eT v v′ h
  wrapR𝒱 (suc k) (‵ ι) (r-↦ rc rd) i () eT v v′ h
  wrapR𝒱 (suc k) ★ (r-↦ rc rd) i () eT v v′ h
  wrapR𝒱 (suc k) (`∀ B) (r-↦ rc rd) i () eT v v′ h
  wrapR𝒱 (suc k) (＇ X) (r-∀ rc) i () eT v v′ h
  wrapR𝒱 (suc k) (‵ ι) (r-∀ rc) i () eT v v′ h
  wrapR𝒱 (suc k) ★ (r-∀ rc) i () eT v v′ h
  wrapR𝒱 (suc k) (A ⇒ B) (r-∀ rc) i () eT v v′ h
  wrapR𝒱 (suc k) {ρ = ρ} (A ⇒ B) (r-↦ rc rd) i refl refl v v′ (h₀ , hf) =
    wrapR𝒱 k (A ⇒ B) (r-↦ rc rd) i refl refl v v′ h₀
    , up (λ {_} {_} w′ e W W′ vW vW′ hW →
        ℰ-stepR (suc k) (pure-step (β-⇒ (wkValue (leR e) v′) vW′))
          (ℰ-bindR (suc k) (cast _)
            (argR (suc k) A (Refl-ren _ _ rc) (tyR e ρ refl) (tyR e ρ refl)
              (wkValue (leR e) v′) vW vW′
              (mono𝒱 (suc k) e ρ (A ⇒ B) (h₀ , hf)) hW)
            (contR (suc k) B (Refl-ren _ _ rd) (tyR e ρ refl)
              (tyR e ρ refl))))
  wrapR𝒱 (suc k) {ρ = ρ} (`∀ B) (r-∀ rc) i refl refl v v′ (h₀ , hf) =
    wrapR𝒱 k (`∀ B) (r-∀ rc) i refl refl v v′ h₀
    , up (λ {_} {_} w′ e r →
        ℰ-stepR (suc k) (pure-step (β-∀• (wkValue (leR e) v′)))
          (ℰ-bindR (suc k) (cast _) (down hf w′ e r)
            (contR (suc k) B (Refl-ren _ _ rc) (tyR∀ e ρ refl)
              (tyR∀ e ρ refl))))

  -- the argument under a proxy on the right
  argR : ∀ k {w : World k m n} {ρ : Interp Δ m n} (D : Ty Δ) {T : Ty Δ}
    {μ S S′} {c : μ ⊢ S ⇝ S′}
    → Refl⇝ c → S ≡ renameᵗ (σR ρ) D → S′ ≡ renameᵗ (σR ρ) D
    → ∀ {U U′ W W′} → Value U′ → Value W → Value W′
    → 𝒱 k w ρ (D ⇒ T) U U′ → 𝒱 k w ρ D W W′
    → ℰ k w ρ T (U · W) (U′ · (W′ ⟨ c ⟩))
  argR k D r eS eT u′ vW vW′ hU hW with reflStep r vW′
  argR k D r eS eT u′ vW vW′ hU hW | inj₁ (_ 《 i 》) =
    appℰ k hU vW (vW′ 《 i 》) (wrapR𝒱 k D r i eS eT vW vW′ hW)
  argR k D r eS eT u′ vW vW′ hU hW | inj₂ s =
    ℰ-stepR k (ξ-·₂ u′ (pure-step s) refl) (appℰ k hU vW vW′ hW)

  contR : ∀ j {w : World j m n} {ρ : Interp Δ m n} (B : Ty Δ)
    {μ S S′} {d : μ ⊢ S ⇝ S′}
    → Refl⇝ d → S ≡ renameᵗ (σR ρ) B → S′ ≡ renameᵗ (σR ρ) B
    → ContR j w ρ B B (cast d)
  contR zero B r eS eT = tt
  contR (suc j) {ρ = ρ} B r eS eT =
    up (λ {_} {_} w₁ e U U′ vU vU′ hU →
         wrapRℰ (suc j) B (Refl-ren _ _ r) (tyR e ρ eS) (tyR e ρ eT)
           vU vU′ hU)
    , contR j B r eS eT

  wrapRℰ : ∀ k {w : World k m n} {ρ : Interp Δ m n} (A : Ty Δ)
    {μ S T} {q : μ ⊢ S ⇝ T}
    → Refl⇝ q → S ≡ renameᵗ (σR ρ) A → T ≡ renameᵗ (σR ρ) A
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
    → ℰ k w ρ A V (V′ ⟨ q ⟩)
  wrapRℰ k A r eS eT v v′ h with reflStep r v′
  wrapRℰ k A r eS eT v v′ h | inj₁ (_ 《 i 》) =
    ℰ-val k v (v′ 《 i 》) (wrapR𝒱 k A r i eS eT v v′ h)
  wrapRℰ k A r eS eT v v′ h | inj₂ s =
    ℰ-stepR k (pure-step s) (ℰ-val k v v′ h)

------------------------------------------------------------------------
-- Proxies on both sides, and the corollary for IdWrap
------------------------------------------------------------------------

argLR : ∀ k {w : World k m n} {ρ : Interp Δ m n} (D : Ty Δ) {T : Ty Δ}
  {μ μ′ S S′ R R′} {c : μ ⊢ S ⇝ S′} {c′ : μ′ ⊢ R ⇝ R′}
  → Refl⇝ c → S ≡ renameᵗ (σL ρ) D → S′ ≡ renameᵗ (σL ρ) D
  → Refl⇝ c′ → R ≡ renameᵗ (σR ρ) D → R′ ≡ renameᵗ (σR ρ) D
  → ∀ {U U′ W W′} → Value U → Value U′ → Value W → Value W′
  → 𝒱 k w ρ (D ⇒ T) U U′ → 𝒱 k w ρ D W W′
  → ℰ k w ρ T (U · (W ⟨ c ⟩)) (U′ · (W′ ⟨ c′ ⟩))
argLR k D r eS eS′ r′ eR eR′ u u′ vW vW′ hU hW with reflStep r vW
argLR k D r eS eS′ r′ eR eR′ u u′ vW vW′ hU hW | inj₁ (_ 《 i 》) =
  argR k D r′ eR eR′ u′ (vW 《 i 》) vW′ hU (wrapL𝒱 k D r i eS eS′ vW vW′ hW)
argLR k D r eS eS′ r′ eR eR′ u u′ vW vW′ hU hW | inj₂ s =
  ℰ-stepL k (ξ-·₂ u (pure-step s) refl) (argR k D r′ eR eR′ u′ vW vW′ hU hW)

-- reflexive proxies around values in contexts C, C′: values under
-- proxies, or one step away
reflℰ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {B}
  {C : Term m → Term m} {C′ : Term n → Term n}
  → (∀ {M M₁} → M —→ M₁ → C M —→[ keep ] C M₁)
  → (∀ {M M₁} → M —→ M₁ → C′ M —→[ keep ] C′ M₁)
  → ∀ {T T′ V V′ U U′} {μ μ′ S₁ S₂ S₁′ S₂′} {g : μ ⊢ S₁ ⇝ S₂}
    {g′ : μ′ ⊢ S₁′ ⇝ S₂′}
  → Value U → Value U′ → IdWrap T V U → IdWrap T′ V′ U′
  → Refl⇝ g → S₁ ≡ T → S₂ ≡ T → Refl⇝ g′ → S₁′ ≡ T′ → S₂′ ≡ T′
  → (∀ {U₁ U₁′} → Value U₁ → Value U₁′ → IdWrap T V U₁
     → IdWrap T′ V′ U₁′ → ℰ k w ρ B (C U₁) (C′ U₁′))
  → ℰ k w ρ B (C (U ⟨ g ⟩)) (C′ (U′ ⟨ g′ ⟩))
reflℰ k sC sC′ u u′ iw iw′ r e₁ e₂ r′ e₁′ e₂′ K
  with reflStep r u | reflStep r′ u′
reflℰ k sC sC′ u u′ iw iw′ r e₁ e₂ r′ e₁′ e₂′ K | inj₁ v | inj₁ v′ =
  K v v′ (wrapped iw r e₁ e₂) (wrapped iw′ r′ e₁′ e₂′)
reflℰ k sC sC′ u u′ iw iw′ r e₁ e₂ r′ e₁′ e₂′ K | inj₁ v | inj₂ s′ =
  ℰ-stepR k (sC′ s′) (K v u′ (wrapped iw r e₁ e₂) iw′)
reflℰ k sC sC′ u u′ iw iw′ r e₁ e₂ r′ e₁′ e₂′ K | inj₂ s | inj₁ v′ =
  ℰ-stepL k (sC s) (K u v′ iw (wrapped iw′ r′ e₁′ e₂′))
reflℰ k sC sC′ u u′ iw iw′ r e₁ e₂ r′ e₁′ e₂′ K | inj₂ s | inj₂ s′ =
  ℰ-stepR k (sC′ s′) (ℰ-stepL k (sC s) (K u u′ iw iw′))

-- a value under typed reflexive proxies is related wherever the value is
idWrapL𝒱 : ∀ k {w : World k m n} {ρ : Interp Δ m n} (A : Ty Δ)
  {T V W V′} → IdWrap T V W → T ≡ renameᵗ (σL ρ) A
  → Value W → Value V′ → 𝒱 k w ρ A V V′ → 𝒱 k w ρ A W V′
idWrapL𝒱 k A unwrapped eT vW v′ h = h
idWrapL𝒱 k A (wrapped iw r eS eS′) eT (vW 《 i 》) v′ h =
  wrapL𝒱 k A r i (trans eS eT) (trans eS′ eT) vW v′
    (idWrapL𝒱 k A iw eT vW v′ h)

idWrapR𝒱 : ∀ k {w : World k m n} {ρ : Interp Δ m n} (A : Ty Δ)
  {T V V′ W′} → IdWrap T V′ W′ → T ≡ renameᵗ (σR ρ) A
  → Value V → Value W′ → 𝒱 k w ρ A V V′ → 𝒱 k w ρ A V W′
idWrapR𝒱 k A unwrapped eT v vW′ h = h
idWrapR𝒱 k A (wrapped iw r eS eS′) eT v (vW′ 《 i 》) h =
  wrapR𝒱 k A r i (trans eS eT) (trans eS′ eT) v vW′
    (idWrapR𝒱 k A iw eT v vW′ h)
