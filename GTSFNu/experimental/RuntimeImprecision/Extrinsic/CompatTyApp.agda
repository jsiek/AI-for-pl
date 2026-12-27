module experimental.RuntimeImprecision.Extrinsic.CompatTyApp where

-- File Charter:
--   * `proof.LR.CompatTyApp` over runtime imprecision: the compatibility
--     lemmas for the type applications `•⊑•` and `•⊑`.  The operators run
--     to values related at `∀⊑∀ p` (at `∀⊑ a z p`), and the `ν` binders
--     around them are related by `tyAppPair` (`tyAppOnly`).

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
open import proof.LR.Frame using (bodyν)
open import proof.LR.ConvSyntax using (renₛ; sealₛ)
open import proof.LR.TyAppReveal using (ν-ren)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Semantic
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-bind₂)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-≡)
open import experimental.RuntimeImprecision.Extrinsic.CompatBase using (
  FundI-↑)
open import experimental.RuntimeImprecision.Extrinsic.TyAppReveal using (
  tyAppPair; tyAppOnly)

private
  variable
    Δ Δ′ : TyCtx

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
          vl vr v))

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
