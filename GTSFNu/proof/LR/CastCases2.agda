module proof.LR.CastCases2 where

-- File Charter:
--   * Cases of the cast lemma (`proof.LR.CastLemma`, `CastCase`) that
--     use the induction hypothesis but no world change
--     (notes/logrel-dgg.md, "The cast lemma: the case table"):
--       - `case↦↦`: a left `↦` against a right `↦`.  Both wrappers are
--         values; applied, both take `β-⇒` (`ℰ-both`), then the
--         argument casts are related by the hypothesis at the domains,
--         read at the flipped environments (`flipHyp`), the functions
--         by `app-core`, and the result casts by the hypothesis at the
--         codomains, all in the future of the application
--         (`CastHyp-↑`).  The right argument cast must be valid in the
--         right store, for the argument to be typed (`ValidR`, a
--         premise: `CastHyp` does not record which store variables the
--         right seal environment seals).
--   * Plumbing: embedding commutes with renaming at any seal
--     environments (`⌈⌉ˢ-ren`, since `⌈_⌉ˢ` reads only the modes); the
--     casts of a renamed cast term (`castRen`, from `⌈⌉ˢ-ren` and
--     `rns`), `PreB` at a function type's parts, a right value cast by
--     a valid coercion typed (`typedCast`).

open import Data.Maybe using (just; nothing)
open import Data.Nat using (s≤s; _<_; _≤_; suc; zero; _+_)
open import Data.Nat.Properties using (<⇒≤; ≤-refl; ≤-trans; n≤1+n; m≤m+n;
  m≤n+m; +-mono-≤)
open import Data.Product using (_,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym;
  trans; cong₂)
open import Data.Vec using (Vec; lookup)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; renameᵐ⇝; _⊢♯_; tagVar; projVar;
  Sealed; kept; sealed⁺; sealed⁻; SealEnv; _‼ˢ_; flipˢ; keepˢ; rename⇝;
  ν̅ᵐ-rename; ev-var-target; ev-var-source) renaming (_∷_ to _∷ˢ_)
import Coercion as C
open import CastTerms using (Value; _·_; _⟨_⟩; _《_》; fun; renameᵗᵐ; ⊢·; ⊢⟨⟩;
  Term)
open import Reduction using (_—→_; β-⇒)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import Data.Empty using (⊥-elim)
open import proof.LR.Iff using (from; to)
open import proof.LR.Precision
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.InterpProps using (Typedᴿ-≡; ℰᵍ-≡)
open import proof.LR.Monotone using (funRel-down; funRel-mono; 𝒱-down)
open import proof.LR.Expression using (Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-stepL; ℰ-stepR;
  ℰ-value)
open import proof.LR.ConvBase using (app-core)
open import proof.LR.ConvLemma using (PreB; PreB-↑; pre-typed; preB; pre≡)
open import proof.LR.CastLemma using (castˢ; CastCase; CastHyp; CastHyp-↑; eL;
  eR; flipHyp; sL; sR; srcI; σR; renSE; renameˢ; ≅ᶜ-⟨⟩ˢ)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses
open import proof.LR.CastSubst using (rns; ren-after; uip)

private
------------------------------------------------------------------------
-- Embedding and renaming
------------------------------------------------------------------------

  ⌈⌉ˢ-sr : ∀ {Δ} {μ ν : Env∼ Δ} {A B B′} (e : B ≡ B′) (c : μ ⊢ A ∼ B)
      (s : SealEnv μ ν)
    → ⌈ subst-right-∼ e c ⌉ˢ s ≡ C.subst-right-⇝ e (⌈ c ⌉ˢ s)
  ⌈⌉ˢ-sr refl c s = refl

  ⌈⌉ˢ-sl : ∀ {Δ} {μ ν : Env∼ Δ} {A A′ B} (e : A ≡ A′) (c : μ ⊢ A ∼ B)
      (s : SealEnv μ ν)
    → ⌈ subst-left-∼ e c ⌉ˢ s ≡ C.subst-left-⇝ e (⌈ c ⌉ˢ s)
  ⌈⌉ˢ-sl refl c s = refl

-- the embedding commutes with renaming, at any two seal environments
-- (it reads only the modes, `proof.LR.CastLemma.⌈⌉ˢ-irr`)
mutual
  ⌈⌉ˢ-ren : ∀ {Δ Δ′} {μ ν : Env∼ Δ} {μ′ ν′ : Env∼ Δ′} (ρ : Δ ⇒ʳ Δ′)
      (eμ : ∀ X → μ′ ‼ ρ X ≡ μ ‼ X) (eν : ∀ X → ν′ ‼ ρ X ≡ ν ‼ X)
      {A B} (c : μ ⊢ A ∼ B) (s : SealEnv μ ν) (s′ : SealEnv μ′ ν′)
    → rename⇝ ρ eν (⌈ c ⌉ˢ s) ≡ ⌈ rename∼ ρ eμ c ⌉ˢ s′
  ⌈⌉ˢ-ren ρ eμ eν (id ★) s s′ = refl
  ⌈⌉ˢ-ren ρ eμ eν (id (‵ ι)) s s′ = refl
  ⌈⌉ˢ-ren ρ eμ eν (id (＇ X)) s s′ = refl
  ⌈⌉ˢ-ren {μ = μ} {ν} {μ′} {ν′} ρ eμ eν (c ↦ d) s s′ =
    cong₂ C._↦_
      (⌈⌉ˢ-ren ρ (flip-rename-env {μ = μ} {μ′} ρ eμ)
        (flip-rename-env {μ = ν} {ν′} ρ eν) c (flipˢ s) (flipˢ s′))
      (⌈⌉ˢ-ren ρ eμ eν d s s′)
  ⌈⌉ˢ-ren ρ eμ eν (∀ᶜ c) s s′ =
    cong C.∀ᶜ_ (⌈⌉ˢ-ren (extᵗ ρ) (extᵐ-rename ρ eμ) (extᵐ-rename ρ eν) c
      (keepˢ s) (keepˢ s′))
  ⌈⌉ˢ-ren ρ eμ eν (_! ⦃ Gᵍ ⦄ ⦃ ⇒∼★ ⦄ c ⦃ Ans ⦄) s s′ =
    cong (λ k → C._! ⦃ renameGround ρ Gᵍ ⦄ ⦃ ⇒∼★ ⦄ k
      ⦃ renameNonStar ρ Ans ⦄) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  ⌈⌉ˢ-ren ρ eμ eν (_! ⦃ Gᵍ ⦄ ⦃ ι∼★ ⦄ c ⦃ Ans ⦄) s s′ =
    cong (λ k → C._! ⦃ renameGround ρ Gᵍ ⦄ ⦃ ι∼★ ⦄ k
      ⦃ renameNonStar ρ Ans ⦄) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  ⌈⌉ˢ-ren ρ eμ eν (_! ⦃ Gᵍ ⦄ ⦃ ∀∼★ ⦄ c ⦃ Ans ⦄) s s′ =
    cong (λ k → C._! ⦃ renameGround ρ Gᵍ ⦄ ⦃ ∀∼★ ⦄ k
      ⦃ renameNonStar ρ Ans ⦄) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  ⌈⌉ˢ-ren ρ eμ eν (_! ⦃ Gᵍ ⦄ ⦃ X∼★ᶜ {X = X} eq ⦄ c ⦃ Ans ⦄) s s′ =
    cong₂ (λ q k → C._! ⦃ renameGround ρ Gᵍ ⦄ ⦃ X∼★ᶜ q ⦄ k
        ⦃ renameNonStar ρ Ans ⦄)
      (uip _ _) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  ⌈⌉ˢ-ren ρ eμ eν (_! ⦃ Gᵍ ⦄ ⦃ X∼★ᵍ {X = X} eq ⦄ c ⦃ Ans ⦄) s s′ =
    tagVar-ren ρ eμ eν s s′ (s ‼ˢ X) (s′ ‼ˢ ρ X) (eν X) eq
      (trans (eμ X) eq) refl refl c Ans
  ⌈⌉ˢ-ren ρ eμ eν (？_ ⦃ Gᵍ ⦄ ⦃ ★∼⇒ ⦄ c ⦃ Bns ⦄) s s′ =
    cong (λ k → C.？_ ⦃ renameGround ρ Gᵍ ⦄ ⦃ ★∼⇒ ⦄ k
      ⦃ renameNonStar ρ Bns ⦄) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  ⌈⌉ˢ-ren ρ eμ eν (？_ ⦃ Gᵍ ⦄ ⦃ ★∼ι ⦄ c ⦃ Bns ⦄) s s′ =
    cong (λ k → C.？_ ⦃ renameGround ρ Gᵍ ⦄ ⦃ ★∼ι ⦄ k
      ⦃ renameNonStar ρ Bns ⦄) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  ⌈⌉ˢ-ren ρ eμ eν (？_ ⦃ Gᵍ ⦄ ⦃ ★∼∀ ⦄ c ⦃ Bns ⦄) s s′ =
    cong (λ k → C.？_ ⦃ renameGround ρ Gᵍ ⦄ ⦃ ★∼∀ ⦄ k
      ⦃ renameNonStar ρ Bns ⦄) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  ⌈⌉ˢ-ren ρ eμ eν (？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᶜ {X = X} eq ⦄ c ⦃ Bns ⦄) s s′ =
    cong₂ (λ q k → C.？_ ⦃ renameGround ρ Gᵍ ⦄ ⦃ ★∼Xᶜ q ⦄ k
        ⦃ renameNonStar ρ Bns ⦄)
      (uip _ _) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  ⌈⌉ˢ-ren ρ eμ eν (？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᵍ {X = X} eq ⦄ c ⦃ Bns ⦄) s s′ =
    projVar-ren ρ eμ eν s s′ (s ‼ˢ X) (s′ ‼ˢ ρ X) (eν X) eq
      (trans (eμ X) eq) refl refl c Bns
  ⌈⌉ˢ-ren ρ eμ eν (inst_ {B = B} ⦃ Anv ⦄ ⦃ z ⦄ c B≢★) s s′ =
    cong (λ k → (C.ν̅ᶜ_ ⦃ renameNonVar (extᵗ ρ) Anv ⦄
        ⦃ rename-∈ᵗ (extᵗ ρ) z ⦄ k) (rename-≢★ ρ B≢★))
      (trans (cong (C.subst-right-⇝ (renameᵗ-shift ρ B))
          (⌈⌉ˢ-ren (extᵗ ρ) (instᵐ-rename ρ eμ) (ν̅ᵐ-rename ρ eν) c
            (sealed⁺ ∷ˢ s) (sealed⁺ ∷ˢ s′)))
        (sym (⌈⌉ˢ-sr (renameᵗ-shift ρ B) _ (sealed⁺ ∷ˢ s′))))
  ⌈⌉ˢ-ren ρ eμ eν (gen_ {A = A} ⦃ Bnv ⦄ ⦃ z ⦄ c A≢★) s s′ =
    cong (λ k → (C.νᶜ_ ⦃ renameNonVar (extᵗ ρ) Bnv ⦄
        ⦃ rename-∈ᵗ (extᵗ ρ) z ⦄ k) (rename-≢★ ρ A≢★))
      (trans (cong (C.subst-left-⇝ (renameᵗ-shift ρ A))
          (⌈⌉ˢ-ren (extᵗ ρ) (genᵐ-rename ρ eμ) (genᵐ-rename ρ eν) c
            (keepˢ s) (keepˢ s′)))
        (sym (⌈⌉ˢ-sl (renameᵗ-shift ρ A) _ (keepˢ s′))))
  ⌈⌉ˢ-ren ρ eμ eν bot-elim s s′ = refl
  ⌈⌉ˢ-ren ρ eμ eν bot-intro s s′ = refl

  tagVar-ren : ∀ {Δ Δ′} {μ ν : Env∼ Δ} {μ′ ν′ : Env∼ Δ′} (ρ : Δ ⇒ʳ Δ′)
      (eμ : ∀ X → μ′ ‼ ρ X ≡ μ ‼ X) (eν : ∀ X → ν′ ‼ ρ X ≡ ν ‼ X)
      {A X u v u′ v′} (s : SealEnv μ ν) (s′ : SealEnv μ′ ν′)
      (x : Sealed u v) (x′ : Sealed u′ v′) (ev : v′ ≡ v)
      (eq : u ≡ X∼★) (eq′ : u′ ≡ X∼★) (νX : ν ‼ X ≡ v)
      (νX′ : ν′ ‼ ρ X ≡ v′) (c : μ ⊢ A ∼ ＇ X) (Ans : NonStar A)
    → rename⇝ ρ eν (tagVar s x eq νX c Ans)
      ≡ tagVar s′ x′ eq′ νX′ (rename∼ ρ eμ c) (renameNonStar ρ Ans)
  tagVar-ren ρ eμ eν {X = X} s s′ kept kept ev eq eq′ νX νX′ c Ans =
    cong₂ (λ q k → C._! ⦃ ＇ ρ X ⦄ ⦃ X∼★ᵍ q ⦄ k ⦃ renameNonStar ρ Ans ⦄)
      (uip _ _) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  tagVar-ren ρ eμ eν s s′ kept sealed⁺ refl () eq′ νX νX′ c Ans
  tagVar-ren ρ eμ eν s s′ kept sealed⁻ ev eq () νX νX′ c Ans
  tagVar-ren ρ eμ eν s s′ sealed⁺ kept refl eq () νX νX′ c Ans
  tagVar-ren ρ eμ eν {X = X} s s′ sealed⁺ sealed⁺ ev eq eq′ νX νX′
      (id (＇ X)) Ans =
    cong (λ q → C._♭_ (ρ X) ★ ⦃ q ⦄) (uip _ _)
  tagVar-ren ρ eμ eν s s′ sealed⁺ sealed⁺ ev eq eq′ νX νX′ (？ c) ()
  tagVar-ren ρ eμ eν s s′ sealed⁺ sealed⁺ ev eq eq′ νX νX′
      c@(inst_ d B≢★) Ans =
    ⊥-elim (ev-var-target c Ans nonvar-all)
  tagVar-ren ρ eμ eν s s′ sealed⁺ sealed⁻ ev eq () νX νX′ c Ans
  tagVar-ren ρ eμ eν s s′ sealed⁻ x′ ev () eq′ νX νX′ c Ans

  projVar-ren : ∀ {Δ Δ′} {μ ν : Env∼ Δ} {μ′ ν′ : Env∼ Δ′} (ρ : Δ ⇒ʳ Δ′)
      (eμ : ∀ X → μ′ ‼ ρ X ≡ μ ‼ X) (eν : ∀ X → ν′ ‼ ρ X ≡ ν ‼ X)
      {B X u v u′ v′} (s : SealEnv μ ν) (s′ : SealEnv μ′ ν′)
      (x : Sealed u v) (x′ : Sealed u′ v′) (ev : v′ ≡ v)
      (eq : u ≡ ★∼X) (eq′ : u′ ≡ ★∼X) (νX : ν ‼ X ≡ v)
      (νX′ : ν′ ‼ ρ X ≡ v′) (c : μ ⊢ ＇ X ∼ B) (Bns : NonStar B)
    → rename⇝ ρ eν (projVar s x eq νX c Bns)
      ≡ projVar s′ x′ eq′ νX′ (rename∼ ρ eμ c) (renameNonStar ρ Bns)
  projVar-ren ρ eμ eν {X = X} s s′ kept kept ev eq eq′ νX νX′ c Bns =
    cong₂ (λ q k → C.？_ ⦃ ＇ ρ X ⦄ ⦃ ★∼Xᵍ q ⦄ k ⦃ renameNonStar ρ Bns ⦄)
      (uip _ _) (⌈⌉ˢ-ren ρ eμ eν c s s′)
  projVar-ren ρ eμ eν s s′ kept sealed⁻ refl () eq′ νX νX′ c Bns
  projVar-ren ρ eμ eν s s′ kept sealed⁺ ev eq () νX νX′ c Bns
  projVar-ren ρ eμ eν s s′ sealed⁻ kept refl eq () νX νX′ c Bns
  projVar-ren ρ eμ eν {X = X} s s′ sealed⁻ sealed⁻ ev eq eq′ νX νX′
      (id (＇ X)) Bns =
    cong (λ q → C._♯_ (ρ X) ★ ⦃ q ⦄) (uip _ _)
  projVar-ren ρ eμ eν s s′ sealed⁻ sealed⁻ ev eq eq′ νX νX′ (c !) ()
  projVar-ren ρ eμ eν s s′ sealed⁻ sealed⁻ ev eq eq′ νX νX′
      c@(gen_ d A≢★) Bns =
    ⊥-elim (ev-var-source c Bns nonvar-all)
  projVar-ren ρ eμ eν s s′ sealed⁻ sealed⁺ ev eq () νX νX′ c Bns
  projVar-ren ρ eμ eν s s′ sealed⁺ x′ ev () eq′ νX νX′ c Bns

-- a cast term at a substituted cast, renamed: the cast at the renamed
-- environments
castRen : ∀ {Δ Θ Θ′} {μ : Env∼ Δ} {ν νC : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (ρ : Θ ↪ᵗ Θ′) (s : SubstEnv∼ μ ν σ) (e : SealEnv ν νC) {A B}
    (c : μ ⊢ A ∼ B) (Q : Term Θ′)
  → Q ⟨ renameᵐ⇝ ρ (⌈ subst∼ s c ⌉ˢ e) ⟩
    ≡ castˢ (renameˢ ρ e) (subst∼ (renSE ρ s) c) Q
castRen {ν = ν} {νC} ρ s e c Q =
  trans (cong (λ k → Q ⟨ k ⟩)
      (⌈⌉ˢ-ren (toRenameᵗ ρ) (renameEnv∼-preserves ρ ν)
        (renameEnv∼-preserves ρ νC) (subst∼ s c) e (renameˢ ρ e)))
    (≅ᶜ-⟨⟩ˢ Q (renameˢ ρ e) (renameˢ ρ e) refl
      (rns (toRenameᵗ ρ) (renameEnv∼-preserves ρ ν)
        (ren-after (toRenameᵗ ρ) (renameEnv∼-preserves ρ ν) s) c))

-- the measure at the two halves
↦-lt₁ : ∀ a b a′ b′ → a + a′ < suc (a + b) + suc (a′ + b′)
↦-lt₁ a b a′ b′ =
  s≤s (+-mono-≤ (m≤m+n a b) (≤-trans (m≤m+n a′ b′) (n≤1+n _)))

↦-lt₂ : ∀ a b a′ b′ → b + b′ < suc (a + b) + suc (a′ + b′)
↦-lt₂ a b a′ b′ =
  s≤s (+-mono-≤ (m≤n+m b a) (≤-trans (m≤n+m b′ a′) (n≤1+n _)))

------------------------------------------------------------------------
-- Plumbing
------------------------------------------------------------------------

-- both sides take a step
ℰ-both : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml′ Mr Mr′}
  → Ml —→ Ml′ → Mr —→ Mr′
  → (∀ {s} → s < n → ℰ d s p w δ Ml′ Mr′)
  → ℰ d n p w δ Ml Mr
ℰ-both d zero p w sl sr k = ℰ-zero d p w
ℰ-both ≺ (suc m) p w sl sr k =
  ℰ-stepL ≺ m p w sl (ℰ-stepR ≺ m p w sr (k ≤-refl))
ℰ-both ≻ (suc m) p w sl sr k =
  ℰ-stepR ≻ m p w sr (ℰ-stepL ≻ m p w sl (k ≤-refl))

private
  ⇒-inj : ∀ {Δ} {A B A′ B′ : Ty Δ} → A ⇒ B ≡ A′ ⇒ B′
    → (A ≡ A′) × (B ≡ B′)
  ⇒-inj refl = refl , refl

PreB-dom : ∀ {Δ′} {w : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ A B}
  → PreB w Bs σ (A ⇒ B) → PreB w Bs σ A
PreB-dom pb = preB (proj₁ (⇒-inj (pre≡ pb)))

PreB-cod : ∀ {Δ′} {w : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ A B}
  → PreB w Bs σ (A ⇒ B) → PreB w Bs σ B
PreB-cod pb = preB (proj₂ (⇒-inj (pre≡ pb)))

-- a right value cast between preimages by a valid coercion, typed
typedCast : ∀ {Δ′} {w : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ A B} {V}
    {μ : Env∼ (storeR w)}
  → PreB w Bs σ A → PreB w Bs σ B → Typedᴿ w (substᵗ (lookup Bs) A) V
  → (c : μ ⊢ substᵗ σ A ⇝ substᵗ σ B) → ΣR w ⊢♯ c
  → Typedᴿ w (substᵗ (lookup Bs) B) (V ⟨ c ⟩)
typedCast {σ = σ} {B = B} pa pb t c ok =
  typedᴿ (substᵗ σ B) (pre≡ pb) (⊢⟨⟩ (pre-typed pa t) c ok)

-- the right cast c′, read at any hypotheses, is valid in the right
-- store
ValidR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ A′ : Ty Δ′} → ν′ ⊢ C′ ∼ A′ → Set₁
ValidR {ν′ = ν′} c′ =
  ∀ {Δ} {ν : Env∼ Δ} {Φs Φt : Corr Δ _} {d w}
    {δ : Interp Δ _ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → ΣR w ⊢♯ ⌈ subst∼ (sR h) c′ ⌉ˢ (eR h)

------------------------------------------------------------------------
-- A left `↦` against a right `↦`
------------------------------------------------------------------------

case↦↦ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {C C′ D D′ : Ty Δ′}
    (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
    (c′ : flipᵐ ν′ ⊢ C′ ∼ C) (d′ : ν′ ⊢ D ∼ D′)
  → ValidR c′ → CastCase c c′ → CastCase d d′
  → CastCase (c ↦ d) (c′ ↦ d′)
case↦↦ {C = C} {C′} {D} c d c′ d′ vc ihc ihd dr n (⇒⊑⇒ p₁ p₂)
    (⇒⊑⇒ r₁ r₂) w {δ} h pC pA {Vl} {Vr} vl vr (t , f) =
  ℰ-value dr n (⇒⊑⇒ r₁ r₂) w (vl 《 fun 》) (vr 《 fun 》)
    (from (fun⇔ dr n r₁ r₂ w) g)
  where
  g : Fun dr n r₁ r₂ w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl)
        (castˢ (eR h) (subst∼ (sR h) (c′ ↦ d′)) Vr)
  g {w′} e {k₀} lt Wl Wr wl wr a tW =
    ℰᵍ-≡ (sym (cong (_· Wl) (castRen (ρL e) (sL h) (eL h) (c ↦ d) Vl′)))
      (sym (cong (_· Wr) (castRen (ρS e) (sR h) (eR h) (c′ ↦ d′) Vr′)))
      (ℰ-both dr (suc k₀) r₂ w′ (β-⇒ vl′ wl) (β-⇒ vr′ wr) (λ {s} s< →
          ℰ-bind₂ᵀ dr s p₂ r₂ w′ {δ₁ = δ′s} {δ₂ = δ′}
            (just (cast (⌈ dL ⌉ˢ (eL h′)))) (just (cast (⌈ dR ⌉ˢ (eR h′))))
            tApp
            (app-core dr s p₁ p₂ w′ vl′ vr′ nothing nothing tU
              (inner s<) (funAt s<)
              (λ e″ k≤ ql qr r → ℰ-value dr _ p₂ _ ql qr r))
            (Kd s)))
    where
    δ′ = δ ↑ᴵ e
    δ′s = srcI h ↑ᴵ e
    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
    cL = subst∼ (sL (flipHyp h′)) c
    cR = subst∼ (sR (flipHyp h′)) c′
    dL = subst∼ (sL h′) d
    dR = subst∼ (sR h′) d′

    pC′ = PreB-↑ pC e
    pA′ = PreB-↑ pA e
    pCdom = PreB-dom pC′
    pCcod = PreB-cod pC′
    pAdom = PreB-dom pA′
    pAcod = PreB-cod pA′

    tU : Typedᴿ w′ (substᵗ (δr δ′) C) (castˢ (eR (flipHyp h′)) cR Wr)
    tU = typedCast pAdom pCdom tW (⌈ cR ⌉ˢ (eR (flipHyp h′)))
      (vc (flipHyp h′))

    tF : Typedᴿ w′ (substᵗ (δr δ′) (C ⇒ D)) Vr′
    tF = Typedᴿ-≡ (ren-rights (ρR e) (rights δ) (C ⇒ D))
      (Typedᴿ-mono e t)

    tApp : Typedᴿ w′ (substᵗ (δr δ′) D)
      (Vr′ · castˢ (eR (flipHyp h′)) cR Wr)
    tApp = typedᴿ (substᵗ (σR h′) D) (pre≡ pCcod)
      (⊢· (pre-typed pC′ tF) (pre-typed pCdom tU))

    inner : ∀ {s} → s < suc k₀
      → ℰ dr s p₁ w′ δ′s (castˢ (eL (flipHyp h′)) cL Wl)
          (castˢ (eR (flipHyp h′)) cR Wr)
    inner {s} (s≤s s≤) =
      ihc dr s r₁ p₁ w′ (flipHyp h′) pAdom pCdom wl wr
        (tW , 𝒱-down dr s≤ r₁ w′ a)

    funAt : ∀ {s} → s < suc k₀ → Fun dr s p₁ p₂ w′ δ′s Vl′ Vr′
    funAt {s} s< = to (fun⇔ dr s p₁ p₂ w′)
      (funRel-down dr (<⇒≤ (≤-trans s< lt)) p₁ p₂ w′
        (funRel-mono dr n p₁ p₂ e f))

    Kd : ∀ s {w″} (e″ : w″ ⊒ w′) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 dr k p₂ w″ (δ′s ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δ′ ↑ᴵ e″)) D) Qr
      → ℰ dr k r₂ w″ (δ′ ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ dL ⌉ˢ (eL h′)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ dR ⌉ˢ (eR h′)) ⟩)
    Kd s e″ {k} k≤ {Ql} {Qr} ql qr r tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h′) (eL h′) d Ql))
        (sym (castRen (ρS e″) (sR h′) (eR h′) d′ Qr))
        (ihd dr k p₂ r₂ _ (CastHyp-↑ h′ e″) (PreB-↑ pCcod e″)
          (PreB-↑ pAcod e″) ql qr (tq , r))
