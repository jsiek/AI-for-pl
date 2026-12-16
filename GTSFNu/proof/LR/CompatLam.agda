module proof.LR.CompatLam where

-- File Charter:
--   * The compatibility lemma for the rule `Λ⊑Λ` of `proof.LR.CastPrecision`
--     (notes/logrel-dgg.md, Section 7, "Compatibility lemmas").  The
--     left-only `Λ⊑` is in `proof.LR.CompatLamOnly`.
--   * `Λ⊑Λ` (notes/step2-design.md, "The relation's `∀` clauses"): the
--     pair clause gives the new names α, β and the entry E; both sides
--     step by `β-Λ•`, `(Λ V) • —→ V`, allocating nothing, and the bodies
--     are related by the premise's judgment in `pairW w′ np t` with the
--     bound variable read as α against β, its leaf E.  The producer's tag
--     is `t = (just β , E)` (notes/step2-f2-options.md, A+): `FundI.tagP`
--     asks exactly that of a paired variable.  The closing substitutions
--     move to the new world (`𝒢-mono`), their precisions weakened past
--     the bound variable (`𝒱-ren` at `wk-pairᴿ`).
--   * Shared with `CompatLamOnly`: one pure step on each side, or on the
--     left only, before a premise read at every lower stage (`ℰ-step₂`,
--     `ℰ-stepL₁`), and the inclusion of the `∀⊑∀` clause in `𝒱` (`∀𝒱`).

open import Data.Fin using (zero; suc)
open import Data.List using (_∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _≤_; _≤′_) renaming (zero to zeroℕ; suc to sucℕ)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; ≤′⇒≤)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Types
open import TyStore using (store-lift)
open import TermCtx using (renameCtx)
open import Consistency using (_↪ᵗ_; toRenameᵗ; keep; wk↪ᵗ; _∘↪_;
  toRenameᵗ-∘)
open import CastTerms using (Term; Value; Λ_; renameᵗᵐ; liftˢ; ⟨_,_,_⟩; ⊢Λ;
  _⊢_⦂_)
import CastTerms as CT
open import Reduction using (_—→_; β-Λ•)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-wk-eq)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.WorldProps using (pairW⊒)
open import proof.LR.Relation
open import proof.LR.Semantic
open import proof.LR.PrecisionSubst using (wk-pairᴿ; renᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.SubstLemma using (to; 𝒱-ren; RenI; rl≡; rr≡; rleaf;
  •ˢ-shift)
open import proof.LR.InterpProps using (ℰᵍ-≡; Typedᴿ-≡)
open import proof.LR.Expression using (ℰ-value; ℰ-stepL; ℰ-stepR)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.IdentityCast using (fromℰ)
open import proof.LR.CompatSubst using (close-Λ)
open import proof.LR.CompatBase

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Shared plumbing
------------------------------------------------------------------------

-- the pair clause is the value relation at `∀⊑∀`
∀𝒱 : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → allPair d n p w δ V V′ → 𝒱 d n (∀⊑∀ p) w δ V V′
∀𝒱 ≺ n p w r = r
∀𝒱 ≻ n p w r = r

-- one pure step on each side, before a premise at every lower stage
ℰ-step₂ : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml′ Mr Mr′}
  → Ml —→ Ml′ → Mr —→ Mr′
  → (∀ {k} → k ≤ n → ℰ d k p w δ Ml′ Mr′)
  → ℰ d n p w δ Ml Mr
ℰ-step₂ d zeroℕ p w sl sr h = ℰ-zero d p w
ℰ-step₂ ≺ (sucℕ k) p w sl sr h =
  ℰ-stepL ≺ k p w sl (ℰ-stepR ≺ k p w sr (h (n≤1+n k)))
ℰ-step₂ ≻ (sucℕ k) p w sl sr h =
  ℰ-stepL ≻ (sucℕ k) p w sl (ℰ-stepR ≻ k p w sr (h (n≤1+n k)))

-- one pure step on the left only
ℰ-stepL₁ : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml′ Mr}
  → Ml —→ Ml′
  → (∀ {k} → k ≤ n → ℰ d k p w δ Ml′ Mr)
  → ℰ d n p w δ Ml Mr
ℰ-stepL₁ ≺ zeroℕ p w sl h = ℰ-zero ≺ p w
ℰ-stepL₁ ≺ (sucℕ k) p w sl h = ℰ-stepL ≺ k p w sl (h (n≤1+n k))
ℰ-stepL₁ ≻ n p w sl h = ℰ-stepL ≻ n p w sl (h ≤-refl)

-- a store variable read under a weakening, past a new variable 0
wk-var : ∀ {Θ Θ′} (η : Θ ↪ᵗ Θ′) X
  → toRenameᵗ (keep η) (suc X) ≡ toRenameᵗ (wk↪ᵗ ∘↪ η) X
wk-var η X = sym (trans (toRenameᵗ-∘ wk↪ᵗ η X) (toRename-wk-eq _))

-- a new pair's entry: outermost sealed by α on the left, by β on the
-- right
pairEntry-ty : ∀ {ΘL ΘR} {β : TyVar ΘR} {R} {E : Entry (sucℕ ΘL) ΘR}
  → PairEntry β R E → entryTy E ≡ ＇ zero
pairEntry-ty (pair-entry wf eq) = refl

pairEntry-rs : ∀ {ΘL ΘR} {β : TyVar ΘR} {R} {E : Entry (sucℕ ΘL) ΘR}
  → PairEntry β R E → RSealed E (＇ β)
pairEntry-rs (pair-entry wf eq) = rsealed

------------------------------------------------------------------------
-- Contexts under a `Λ` on both sides
------------------------------------------------------------------------

rightCtx-pair : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (pair Φ)}
  → LiftPair γ γ′ → rightCtx γ′ ≡ renameCtx suc (rightCtx γ)
rightCtx-pair lp-[] = refl
rightCtx-pair (lp-∷ lp) = cong (_ ∷_) (rightCtx-pair lp)

-- a variable of the context under the `Λ`, read before it
liftPair-∋ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (pair Φ)}
  → LiftPair γ γ′ → ∀ {x A′ B′ q′} → γ′ ∋ᵖ x ⦂ ⟪ A′ , B′ , q′ ⟫
  → Σ[ A ∈ Ty Δ ] Σ[ B ∈ Ty Δ′ ] Σ[ q ∈ Φ ⊢ A ⊑ B ]
      (γ ∋ᵖ x ⦂ ⟪ A , B , q ⟫ × A′ ≡ ⇑ᵗ A × B′ ≡ ⇑ᵗ B)
liftPair-∋ (lp-∷ {A = A} {B} {p} lp) Zᵖ = A , B , p , Zᵖ , refl , refl
liftPair-∋ (lp-∷ lp) (Sᵖ x∈) with liftPair-∋ lp x∈
liftPair-∋ (lp-∷ lp) (Sᵖ x∈) | A , B , q , y∈ , eA , eB =
  A , B , q , Sᵖ y∈ , eA , eB

------------------------------------------------------------------------
-- Λ ⊑ Λ
------------------------------------------------------------------------

compat-Λ⊑Λ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (pair Φ)}
    {V V′ A B p}
  → LiftPair γ γ′ → Value V → Value V′
  → pair Φ ∣ γ′ ⊨ V ⊑ V′ ⦂ A ⊑ B ∶ p
  → Φ ∣ γ ⊨ Λ V ⊑ Λ V′ ⦂ `∀ A ⊑ `∀ B ∶ ∀⊑∀ p
typedR (compat-Λ⊑Λ {Δ′ = Δ′} {V′ = V′} {B = B} lp v v′ h) =
  ⊢Λ v′ (subst (λ Γ → ⟨ sucℕ Δ′ , store-lift (liftsᵗ Δ′) , Γ ⟩ ⊢ V′ ⦂ B)
    (rightCtx-pair lp) (typedR h))
run (compat-Λ⊑Λ {Φ = Φ} {γ} {γ′} {V} {V′} {A} {B} {p} lp v v′ h)
    d n w ηL ηR δ f σL σR G =
  ℰ-value d n (∀⊑∀ p) w (Λ vL) (Λ vR) (∀𝒱 d n p w clause)
  where
  bodyL = CT.subst (liftˢ σL) (renameᵗᵐ (keep ηL) V)
  bodyR = CT.subst (liftˢ σR) (renameᵗᵐ (keep ηR) V′)

  vL : Value bodyL
  vL = subst-preserves-Value (liftˢ σL)
    (renameᵗᵐ-preserves-Value (keep ηL) v)

  vR : Value bodyR
  vR = subst-preserves-Value (liftˢ σR)
    (renameᵗᵐ-preserves-Value (keep ηR) v′)

  clause : allPair d n p w δ (Λ bodyL) (Λ bodyR)
  clause {w′} e {n′} le np =
    tg , fromℰ d le p w₁
      (ℰ-step₂ d n′ p w₁ β-Λ• β-Λ• inner)
    where
    tg : Tag (sucℕ (ΔL w′)) (ΔRᴺ np)
    tg = just (βᴺ np) , entryᴺ np

    w₁ = pairW w′ np tg
    e₁ = pairW⊒ w′ np tg
    ηL′ = ρL e ∘↪ ηL
    ηR′ = ρS e ∘↪ ηR
    δ′ = (δ ↑ᴵ e) ↑ᴾ np
    δ₁ = extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) δ′

    -- the body's interpretation: the new pair, tagged by tg
    f₁ : FundI (pair Φ) w₁ (keep ηL′) (keep ηR′) δ₁
    f₁ = FundI-pair (FundI-↑ (FundI-↑ f e) e₁) (keep ηL′) (keep ηR′)
      (wk-var ηL′) (wk-var ηR′) (entryᴺ np) refl
      (pairEntry-ty (entry-ok np)) (pairEntry-rs (entry-ok np))

    σL₁ = λ x → CT.⇑ᵗᵐ (renameᵗᵐ (ρL e) (σL x))
    σR₁ = λ x → CT.⇑ᵗᵐ (renameᵗᵐ (ρS e) (σR x))

    renI : RenI (wk-pairᴿ {Ψ = Φ}) δ′ δ₁
    rl≡ renI X = refl
    rr≡ renI Y = refl
    rleaf renI X = refl

    -- the closing substitutions, in the new world
    G₁ : ∀ {k} → k ≤ n′ → 𝒢 d k γ′ w₁ δ₁ σL₁ σR₁
    G₁ k≤ {x} {p = q′} x∈′ with liftPair-∋ lp x∈′
    G₁ {k} k≤ {x} {p = q′} x∈′ | A₀ , B₀ , q , x∈ , refl , refl
        with 𝒢-down d (≤-trans k≤ (≤′⇒≤ le))
               (𝒢-mono d n e₁ (𝒢-mono d n e G)) x∈
    G₁ {k} k≤ {x} {p = q′} x∈′ | A₀ , B₀ , q , x∈ , refl , refl
        | vl , vr , t , a =
      vl , vr , Typedᴿ-≡ (sym (•ˢ-shift (＇ βᴺ np) (δr δ′) B₀)) t ,
      subst (λ q₁ → 𝒱 d k q₁ w₁ δ₁ _ _) (⊑-unique _ q′)
        (to (𝒱-ren d k (wk-pairᴿ {Ψ = Φ}) q w₁ renI) a)

    -- the bodies, by the premise
    inner : ∀ {k} → k ≤ n′
      → ℰ d k p w₁ δ₁ (renameᵗᵐ (keep (ρL e)) bodyL)
          (renameᵗᵐ (keep (ρS e)) bodyR)
    inner {k} k≤ =
      ℰᵍ-≡ (sym (close-Λ (ρL e) ηL σL V)) (sym (close-Λ (ρS e) ηR σR V′))
        (run h d k w₁ (keep ηL′) (keep ηR′) δ₁ f₁ σL₁ σR₁ (G₁ k≤))
