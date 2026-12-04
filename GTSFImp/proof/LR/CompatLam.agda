module proof.LR.CompatLam where

-- File Charter:
--   * The compatibility lemma for the rule `Λ⊑Λ` of `LR.CastPrecision`
--     (notes/logrel-dgg.md, Section 7, "Compatibility lemmas").  The
--     left-only `Λ⊑` is open there: its right term need not be a value,
--     so each clause needs the right's run replayed.
--   * `Λ⊑Λ`: a clause of `∀⊑∀` at a sealed descriptor `sdesc Xs Ys c₀`
--     and types T (left), T₀ (right).  Both sides take `β-Λ`
--     (`anti₁₁`), allocating β := T and β′ := T₀; the body is related by
--     the premise's judgment at the world after the allocations, with
--     the bound variable read as β against β′, its leaf β's store entry
--     `seals β Xs (β′ ∷ Ys) c₀` and β's tag that entry, tagged by β′
--     (`FundI-pair`): the conversion lemma's instance `LamPair` then
--     turns the bodies' relation into the clause's.  The closing
--     substitutions move to the new world (`𝒢-pair`), their precisions
--     weakened past the bound variable (`𝒱-ren` at `wk-pairᴿ`).

open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; _≤_; _<_; s≤s; _≤′_; ≤′-refl)
  renaming (zero to zeroℕ; suc to sucℕ)
open import Data.Nat.Properties using (≤-trans; n≤1+n)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Types
open import TyStore using (store-lift)
open import TermCtx using (renameCtx)
open import Consistency using (_↪ᵗ_; toRenameᵗ; keep; wk↪ᵗ)
open import Conversion using (〖_,_↑_〗)
open import CastTerms using (Term; Value; Λ_; _⦂∀_[_]; _↑_; ⇑ᵗᵐ;
  renameᵗᵐ; liftˢ; ⟨_,_,_⟩; ⊢Λ; _⊢_⦂_)
import CastTerms as CT
open import Reduction using (_—→[_]_; β-Λ; bind; []; _∷_)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import LR.Precision
open import LR.CastPrecision
open import LR.Desc
open import LR.World
open import LR.Relation
open import LR.Steps using (embedᶜˢ)
open import LR.Semantic
open import proof.LR.PrecisionSubst using (wk-pairᴿ; renᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.Monotone using (GoodI-↑; 𝒱-mono; 𝒱-down)
open import proof.LR.InterpProps using (ℰᵍ-≡; Typedᴿ-≡)
open import proof.LR.Expression using (ℰ-value)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (ιT; ΔRᴬ; preᴬ; ρᴬ; stᴬ; anti₁₁;
  shift-term; embed-var)
open import proof.LR.ConvMain using (allPair-from; ℰ-pairI; pre∀)
open import proof.LR.ConvLambda using (StoreI; σI; preI; FreshI-store;
  tagsLRT; okBindLRT; module LamPair)
open import proof.LR.Case7 using (pair→𝒱)
open import proof.LR.SubstLemma using (to; 𝒱-ren; RenI; rl≡; rr≡; rleaf)
open import proof.LR.InterpProps using (≈ˡ-refl)
open import proof.LR.CompatSubst using (close-Λ)
open import proof.LR.CompatBase

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- The fundamental lemma's interpretations are store interpretations
------------------------------------------------------------------------

storeIF : ∀ {Φ : Corr Δ Δ′} {w ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL ηR δ → StoreI w δ
StoreI.varL (storeIF {ηL = ηL} f) X = toRenameᵗ ηL X , δl≡ f X
StoreI.varR (storeIF {ηR = ηR} f) Y = toRenameᵗ ηR Y , δr≡ f Y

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
  ℰ-value d n (∀⊑∀ p) w (Λ vL) (Λ vR)
    (pair→𝒱 d n p w (allPair-from d n p w clause))
  where
  bodyL = CT.subst (liftˢ σL) (renameᵗᵐ (keep ηL) V)
  bodyR = CT.subst (liftˢ σR) (renameᵗᵐ (keep ηR) V′)

  vL : Value bodyL
  vL = subst-preserves-Value (liftˢ σL)
    (renameᵗᵐ-preserves-Value (keep ηL) v)

  vR : Value bodyR
  vR = subst-preserves-Value (liftˢ σR)
    (renameᵗᵐ-preserves-Value (keep ηR) v′)

  module Clause {w′} (e : w′ ⊒ w) (s : ℕ) (le : sucℕ s ≤ n)
      (Xs : List (TyVar (ΔL w′))) (Ys : List (Wrap (ΔR w′)))
      (c₀ : Desc (ΔL w′) (ΔR w′)) (wf : WFDesc c₀) (T₀ : Ty (storeR w′))
      (eqT : repR Ys c₀ ≡ ιT w′ T₀) where

    ρ = ρL e
    ρs = ρS e
    ηL′ = ρ ∘↪ ηL
    ηR′ = ρs ∘↪ ηR
    T = repL Xs c₀
    δe = δ ↑ᴵ e
    fe = FundI-↑ f e
    sv = storeIF fe

    bL = renameᵗᵐ (keep ρ) bodyL
    bR = renameᵗᵐ (keep ρs) bodyR

    vbL : Value bL
    vbL = renameᵗᵐ-preserves-Value (keep ρ) vL

    vbR : Value bR
    vbR = renameᵗᵐ-preserves-Value (keep ρs) vR

    BtL = substᵗ (extsᵗ (δl δe)) A
    BtR = substᵗ (extsᵗ (σI sv)) B

    stepL : renameᵗᵐ ρ (Λ bodyL) ⦂∀ BtL [ T ]
      —→[ bind T ] bL ↑ 〖 zero , ⇑ᵗ T ↑ BtL 〗
    stepL = β-Λ vbL

    stepR : renameᵗᵐ ρs (Λ bodyR) ⦂∀ BtR [ T₀ ]
      —→[ bind T₀ ] bR ↑ 〖 zero , ⇑ᵗ T₀ ↑ BtR 〗
    stepR = β-Λ vbR

    -- β's tag: its entry, tagged by β′
    ρ₁ : ΔL w′ ↪ᵗ sucℕ (ΔL w′)
    ρ₁ = embedᶜˢ (bind T ∷ [])

    β′ˢ : TyVar (ΔRᴬ w′ T₀)
    β′ˢ = toRenameᵗ (ιᴾ (preᴬ w′ T₀)) zero

    E₁ : Entry (sucℕ (ΔL w′)) (ΔRᴬ w′ T₀)
    E₁ = seals zero (map (renameVar ρ₁) Xs)
      (rseal β′ˢ ∷ map (renameWrap (ρᴬ w′ T₀)) Ys)
      (renameDesc ρ₁ (ρᴬ w′ T₀) c₀)

    tg : Tag (sucℕ (ΔL w′)) (ΔRᴬ w′ T₀)
    tg = just β′ˢ , E₁

    module L = LamPair d s p w′ (FreshI-store d s _ (goodF fe) sv)
      (preI sv (`∀ B)) Xs Ys c₀ wf eqT tg

    w₁ = L.w₁
    e₁ = L.e₁

    -- the body's interpretation
    f₁ : FundI (pair Φ) w₁ (keep ηL′) (keep ηR′) L.δβ
    f₁ = FundI-pair (FundI-↑ fe e₁) (keep ηL′) (keep ηR′)
      (λ X → sym (trans (toRenameᵗ-∘ (ρL e₁) ηL′ X)
                   (embed-var T (toRenameᵗ ηL′ X))))
      (λ Y → sym (trans (toRenameᵗ-∘ (ρS e₁) ηR′ Y)
                   (embed-var T₀ (toRenameᵗ ηR′ Y))))
      E₁ refl refl rsealed

    σL₁ = λ x → ⇑ᵗᵐ (renameᵗᵐ ρ (σL x))
    σR₁ = λ x → ⇑ᵗᵐ (renameᵗᵐ ρs (σR x))

    renI : RenI (wk-pairᴿ {Ψ = Φ}) (δe ↑ᴵ e₁) L.δβ
    rl≡ renI X = refl
    rr≡ renI Y = refl
    rleaf renI X = ≈ˡ-refl

    -- the closing substitutions, after the allocations
    G₁ : 𝒢 d s γ′ w₁ L.δβ σL₁ σR₁
    G₁ {x} {p = q′} x∈′ with liftPair-∋ lp x∈′
    G₁ {x} {p = q′} x∈′ | A₀ , B₀ , q , x∈ , refl , refl with G x∈
    G₁ {x} {p = q′} x∈′ | A₀ , B₀ , q , x∈ , refl , refl
        | vl , vr , t , a =
      renameᵗᵐ-preserves-Value wk↪ᵗ (renameᵗᵐ-preserves-Value ρ vl) ,
      renameᵗᵐ-preserves-Value wk↪ᵗ (renameᵗᵐ-preserves-Value ρs vr) ,
      Typedᴿ-≡ (sym (substᵗ-rename (δr L.δβ) suc B₀))
        (subst (Typedᴿ w₁ _) (shift-term T₀ (renameᵗᵐ ρs (σR x)))
          (typed-↑ e₁ {δ = δe} B₀ (typed-↑ e {δ = δ} B₀ t))) ,
      subst (λ q₁ → 𝒱 d s q₁ w₁ L.δβ _ _) (⊑-unique _ q′)
        (to (𝒱-ren d s (wk-pairᴿ {Ψ = Φ}) q w₁ renI)
          (subst₂ (𝒱 d s q w₁ (δe ↑ᴵ e₁))
            (shift-term T (renameᵗᵐ ρ (σL x)))
            (shift-term T₀ (renameᵗᵐ ρs (σR x)))
            (𝒱-down d (≤-trans (n≤1+n s) le) q w₁
              (GoodI-↑ {δ = δe} (goodF fe) e₁)
              (𝒱-mono d n q e₁ (goodF fe) (𝒱-mono d n q e (goodF f) a)))))

    -- the bodies, by the premise
    inner : ℰ d s p w₁ L.δβ bL bR
    inner =
      ℰᵍ-≡ (sym (close-Λ ρ ηL σL V)) (sym (close-Λ ρs ηR σR V′))
        (run h d s w₁ (keep ηL′) (keep ηR′) L.δβ f₁ σL₁ σR₁ G₁)

    -- both type applications, then both reveals
    out : ℰ d (sucℕ s) p w′ (extPairI T (ιT w′ T₀) L.Lt δe)
      (renameᵗᵐ ρ (Λ bodyL) ⦂∀ BtL [ T ])
      (renameᵗᵐ ρs (Λ bodyR) ⦂∀ BtR [ T₀ ])
    out =
      anti₁₁ d p stepL stepR (stᴬ w′ T₀) (tagsLRT w′ T₀ tg)
        (okBindLRT w′ T T₀ tg) (L.lamPair inner)

  clause : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n
    → (cd : SDesc (ΔL w′) (ΔR w′)) → WFS cd
    → ∀ T₀ → rightTyS cd ≡ renameᵗ (toRenameᵗ (ιʷ w′)) T₀
    → ∀ B₀ → substᵗ (extsᵗ (δr (δ ↑ᴵ e))) B
        ≡ renameᵗ (toRenameᵗ (keep (ιʷ w′))) B₀
    → ℰ d n′ p w′ (extPairI (leftTyS cd) (rightTyS cd)
          (sem (leafBelowS d (≤′-refl {n′}) cd)) (δ ↑ᴵ e))
        (renameᵗᵐ (ρL e) (Λ bodyL)
          ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS cd ])
        (renameᵗᵐ (ρS e) (Λ bodyR) ⦂∀ B₀ [ T₀ ])
  clause e {zeroℕ} le cd wf T₀ eqT B₀ eqB = ℰ-zero d p _
  clause {w′} e {sucℕ s} le (sdesc Xs Ys c₀) wf T₀ eqT B₀ eqB =
    ℰ-pairI (sym eqT)
      (subst (λ X → ℰ d (sucℕ s) p w′ (extPairI (repL Xs c₀) (ιT w′ T₀)
                      (sem (leafBelowS d (≤′-refl {sucℕ s})
                        (sdesc Xs Ys c₀))) (δ ↑ᴵ e))
                      (renameᵗᵐ (ρL e) (Λ bodyL)
                        ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ repL Xs c₀ ])
                      (renameᵗᵐ (ρS e) (Λ bodyR) ⦂∀ X [ T₀ ]))
        (pre∀ B (preI C.sv (`∀ B)) eqB) C.out)
    where
    module C = Clause e s le Xs Ys c₀ wf T₀ eqT
