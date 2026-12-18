module proof.LR.CompatTyApp where

-- File Charter:
--   * The compatibility lemmas for the type applications `•⊑•` and
--     `•⊑` of `proof.LR.CastPrecision` (notes/logrel-dgg.md, Section 7,
--     "Compatibility lemmas"; notes/overview.md, Finding F1).
--   * A type application is `Elaborate.tyApp`, a `ν` binder over the
--     operator: the operators run to values related at `∀⊑∀ p` (at
--     `∀⊑ a z p`), a bind whose plugs are the binders, and the binders
--     are related by `proof.LR.TyAppReveal`'s `tyAppPair` (`tyAppOnly`)
--     in the values' world.  There the programs' coercions, renamed
--     twice, are generated reveals at renamed spots (`ν-ren`).

open import Data.Fin using (zero)
open import Data.Maybe using (just; nothing)
open import Relation.Binary.PropositionalEquality using (refl; sym)

open import Types
open import Consistency using (toRenameᵗ) renaming (keep to keepᵗ)
open import Coercion using (renameᵐ⇝; 〖_,_↑_〗♯)
open import Elaborate using (tyApp)
open import proof.CompileTyping using (⊢tyApp)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (bodyν)
open import proof.LR.Expression using (ℰ-bind₂)
open import proof.LR.ConvSyntax using (renₛ; sealₛ)
open import proof.LR.ConvBase using (ℰ-≡)
open import proof.LR.Semantic
open import proof.LR.CompatBase using (FundI-↑)
open import proof.LR.TyAppReveal using (ν-ren; tyAppPair; tyAppOnly)

private
  variable
    Δ Δ′ : TyCtx

-- values related at `∀⊑∀` are related by the pair clause
𝒱∀ : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n (∀⊑∀ p) w δ V V′ → allPair d n p w δ V V′
𝒱∀ ≺ n p w r = r
𝒱∀ ≻ n p w r = r

------------------------------------------------------------------------
-- •⊑•
------------------------------------------------------------------------

compat-•⊑• : ∀ {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {γ : PrecCtx Φ}
    {M M′ T T′ A B p}
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ `∀ A ⊑ `∀ B ∶ ∀⊑∀ p
  → (q : Φ ⊢ T ⊑ T′) (r : Φ ⊢ A [ T ]ᵗ ⊑ B [ T′ ]ᵗ)
  → Φ ∣ γ ⊨ tyApp M A T ⊑ tyApp M′ B T′ ⦂ A [ T ]ᵗ ⊑ B [ T′ ]ᵗ ∶ r
typedR (compat-•⊑• h q r) = ⊢tyApp (typedR h)
run (compat-•⊑• {T = T} {T′} {A} {B} {p} h q r) d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ d n (∀⊑∀ p) r w
    (just (bodyν (renameᵗ (toRenameᵗ ηL) T)
      (renameᵐ⇝ (keepᵗ ηL) 〖 zero , ⇑ᵗ T ↑ A 〗♯)))
    (just (bodyν (renameᵗ (toRenameᵗ ηR) T′)
      (renameᵐ⇝ (keepᵗ ηR) 〖 zero , ⇑ᵗ T′ ↑ B 〗♯)))
    (run h d n w ηL ηR δ f σL σR G)
    (λ e {n′} le {Vl} {Vr} vl vr v →
      ℰ-≡ d n′ r _ (δ ↑ᴵ e)
        (sym (ν-ren (ρL e) ηL T A Vl)) (sym (ν-ren (ρS e) ηR T′ B Vr))
        (tyAppPair d n′ q p r (FundI-↑ f e)
          (renₛ (keepᵗ (ρL e)) (renₛ (keepᵗ ηL) (sealₛ zero)))
          (renₛ (keepᵗ (ρS e)) (renₛ (keepᵗ ηR) (sealₛ zero)))
          vl vr (𝒱∀ d n′ p _ v)))

------------------------------------------------------------------------
-- •⊑
------------------------------------------------------------------------

compat-•⊑ : ∀ {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {γ : PrecCtx Φ}
    {M M′ T A B p Anv z∈A}
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ `∀ A ⊑ B ∶ ∀⊑ Anv z∈A p
  → (q : Φ ⊢ T ⊑ ★) (r : Φ ⊢ A [ T ]ᵗ ⊑ B)
  → Φ ∣ γ ⊨ tyApp M A T ⊑ M′ ⦂ A [ T ]ᵗ ⊑ B ∶ r
typedR (compat-•⊑ h q r) = typedR h
run (compat-•⊑ {T = T} {A} {p = p} {Anv} {z∈A} h q r)
    d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ d n (∀⊑ Anv z∈A p) r w
    (just (bodyν (renameᵗ (toRenameᵗ ηL) T)
      (renameᵐ⇝ (keepᵗ ηL) 〖 zero , ⇑ᵗ T ↑ A 〗♯)))
    nothing (run h d n w ηL ηR δ f σL σR G)
    (λ e {n′} le {Vl} {Vr} vl vr v →
      ℰ-≡ d n′ r _ (δ ↑ᴵ e) (sym (ν-ren (ρL e) ηL T A Vl)) refl
        (tyAppOnly d n′ q Anv z∈A p r (FundI-↑ f e)
          (renₛ (keepᵗ (ρL e)) (renₛ (keepᵗ ηL) (sealₛ zero))) vl v))
