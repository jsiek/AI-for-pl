module proof.LR.CompatBase where

-- File Charter:
--   * What every compatibility lemma uses (notes/logrel-dgg.md, Section 7,
--     "Compatibility lemmas"):
--       - the fundamental lemma's interpretations are good (`goodF`) and
--         move to every future (`FundI-↑`);
--       - related closing substitutions move to futures and down in the
--         stage (`𝒢-mono`, `𝒢-down`), and extend by a related pair
--         (`𝒢-ext`);
--       - a closed right term is typed in the world's right store
--         (`closeTyped`), from the open typing and the typed values;
--       - the function clause as `𝒱` (`𝒱⇒`, `⇒𝒱`), the base type clause
--         (`𝒱ι`), which compute only at a known direction.

open import Data.Empty using (⊥; ⊥-elim)
import Data.Fin as Fin
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-refl)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Types
open import TyStore using (TyStore; _∋_⦂_; store-empty; store-lift;
  S-lift∋)
open import TermCtx using (TermCtx; renameCtx) renaming (_∋_⦂_ to _∋ᶜ_⦂_)
import TermCtx as TC
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import CastTerms using (Term; Subst; Value; renameᵗᵐ; _⊢_⦂_;
  ⟨_,_,_⟩)
open import Primitives using (Const)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst using (StoreRename; typing-renameᵗ;
  renameᵗᵐ-preserves-Value)
open import proof.TermInTermSubst using (SubstWf; typing-subst)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective;
  renameᵗ-injective)
open import proof.LR.CastSubst using (subst-varᵗ)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Desc using (SDesc; renameSDesc; renameTag;
  RSealed; rsealed)
open import proof.LR.WorldProps using (sdescOf-↑)
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Semantic
open import proof.LR.Monotone using (GoodI; GoodLeaf; good-syn; 𝒱-mono;
  𝒱-down)
open import proof.LR.InterpProps using (Typedᴿ-≡)
open import proof.LR.Expression using (Typedᴿ-mono)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- The fundamental lemma's interpretations
------------------------------------------------------------------------

goodF : ∀ {Φ : Corr Δ Δ′} {w ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL ηR δ → GoodI δ
goodF f X = subst GoodLeaf (sym (leaf≡ f X)) good-syn

-- the right store variable of Y, read in the scope, along an extension
ιη-↑ : ∀ {w w′ : World} (e : w′ ⊒ w) {Δ′} (ηR : Δ′ ↪ᵗ storeR w) Y
  → toRenameᵗ (ρR e) (toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y))
    ≡ toRenameᵗ (ιʷ w′) (toRenameᵗ (ρS e ∘↪ ηR) Y)
ιη-↑ {w′ = w′} e ηR Y =
  trans (coh e (toRenameᵗ ηR Y))
    (cong (toRenameᵗ (ιʷ w′)) (sym (toRenameᵗ-∘ (ρS e) ηR Y)))

-- renaming a sealed descriptor renames its right seal
RSealed-ren : ∀ {ΘL ΘR ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
    {c : SDesc ΘL ΘR} {T}
  → RSealed c T
  → RSealed (renameSDesc σL σR c) (renameᵗ (toRenameᵗ σR) T)
RSealed-ren σL σR rsealed = rsealed

-- a name's partner in a future
partner-↑ : ∀ {w w′ : World} (e : w′ ⊒ w) X {Y}
  → proj₁ (tag w X) ≡ just Y
  → proj₁ (tag w′ (toRenameᵗ (ρL e) X)) ≡ just (toRenameᵗ (ρR e) Y)
partner-↑ {w} e X {Y} h = trans (cong proj₁ (tags≡ e X)) (go (tag w X) h)
  where
  go : ∀ t → proj₁ t ≡ just Y
    → proj₁ (renameTag (ρL e) (ρR e) t) ≡ just (toRenameᵗ (ρR e) Y)
  go (just Y₁ , c) refl = refl
  go (nothing , c) ()

noPartner-↑ : ∀ {w w′ : World} (e : w′ ⊒ w) X
  → proj₁ (tag w X) ≡ nothing
  → proj₁ (tag w′ (toRenameᵗ (ρL e) X)) ≡ nothing
noPartner-↑ {w} e X h = trans (cong proj₁ (tags≡ e X)) (go (tag w X) h)
  where
  go : ∀ t → proj₁ t ≡ nothing
    → proj₁ (renameTag (ρL e) (ρR e) t) ≡ nothing
  go (just Y₁ , c) ()
  go (nothing , c) refl = refl

FundI-↑ : ∀ {Φ : Corr Δ Δ′} {w w′ : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL ηR δ → (e : w′ ⊒ w)
  → FundI Φ w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e)
δl≡ (FundI-↑ {ηL = ηL} f e) X =
  trans (cong (renameᵗ (toRenameᵗ (ρL e))) (δl≡ f X))
    (cong ＇_ (sym (toRenameᵗ-∘ (ρL e) ηL X)))
δr≡ (FundI-↑ {ηR = ηR} f e) Y =
  trans (cong (renameᵗ (toRenameᵗ (ρR e))) (δr≡ f Y))
    (cong ＇_ (ιη-↑ e ηR Y))
leaf≡ (FundI-↑ {ηL = ηL} f e) X =
  trans (cong (transportLeaf (ρL e) (ρR e)) (leaf≡ f X))
    (cong syn (sym (toRenameᵗ-∘ (ρL e) ηL X)))
tagP (FundI-↑ {w′ = w′} {ηL} {ηR} f e) {X} {Y} x =
  trans (cong (λ Z → proj₁ (tag w′ Z)) (toRenameᵗ-∘ (ρL e) ηL X))
    (trans (partner-↑ e (toRenameᵗ ηL X) (tagP f x))
      (cong just (ιη-↑ e ηR Y)))
tagO (FundI-↑ {w′ = w′} {ηL} f e) {X} o =
  trans (cong (λ Z → proj₁ (tag w′ Z)) (toRenameᵗ-∘ (ρL e) ηL X))
    (noPartner-↑ e (toRenameᵗ ηL X) (tagO f o))
rsealP (FundI-↑ {w′ = w′} {ηL} {ηR} f e) {X} {Y} x =
  subst₂ RSealed
    (sym (trans (cong (sdescOf w′) (toRenameᵗ-∘ (ρL e) ηL X))
      (sdescOf-↑ e (toRenameᵗ ηL X))))
    (cong ＇_ (ιη-↑ e ηR Y)) (RSealed-ren (ρL e) (ρR e) (rsealP f x))
noOrphan (FundI-↑ f e) = noOrphan f

-- one more variable, paired, read as the store variables of ηL₂ and ηR₂
-- at zero: the name's partner is the right one, which seals its values
FundI-pair : ∀ {Φ : Corr Δ Δ′} {w ηL₁ ηR₁} {δ₁ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL₁ ηR₁ δ₁
  → (ηL₂ : suc Δ ↪ᵗ ΔL w) (ηR₂ : suc Δ′ ↪ᵗ storeR w)
  → (∀ X → toRenameᵗ ηL₂ (Fin.suc X) ≡ toRenameᵗ ηL₁ X)
  → (∀ Y → toRenameᵗ ηR₂ (Fin.suc Y) ≡ toRenameᵗ ηR₁ Y)
  → proj₁ (tag w (toRenameᵗ ηL₂ Fin.zero))
    ≡ just (toRenameᵗ (ιʷ w) (toRenameᵗ ηR₂ Fin.zero))
  → RSealed (sdescOf w (toRenameᵗ ηL₂ Fin.zero))
      (＇ toRenameᵗ (ιʷ w) (toRenameᵗ ηR₂ Fin.zero))
  → FundI (pair Φ) w ηL₂ ηR₂
      (extPairI (＇ toRenameᵗ ηL₂ Fin.zero)
        (＇ toRenameᵗ (ιʷ w) (toRenameᵗ ηR₂ Fin.zero))
        (syn (toRenameᵗ ηL₂ Fin.zero)) δ₁)
δl≡ (FundI-pair f ηL₂ ηR₂ hL hR tE sE) Fin.zero = refl
δl≡ (FundI-pair f ηL₂ ηR₂ hL hR tE sE) (Fin.suc X) =
  trans (δl≡ f X) (cong ＇_ (sym (hL X)))
δr≡ (FundI-pair f ηL₂ ηR₂ hL hR tE sE) Fin.zero = refl
δr≡ (FundI-pair {w = w} f ηL₂ ηR₂ hL hR tE sE) (Fin.suc Y) =
  trans (δr≡ f Y) (cong (λ U → ＇ toRenameᵗ (ιʷ w) U) (sym (hR Y)))
leaf≡ (FundI-pair f ηL₂ ηR₂ hL hR tE sE) Fin.zero = refl
leaf≡ (FundI-pair f ηL₂ ηR₂ hL hR tE sE) (Fin.suc X) =
  trans (leaf≡ f X) (cong syn (sym (hL X)))
tagP (FundI-pair f ηL₂ ηR₂ hL hR tE sE) ↔-here = tE
tagP (FundI-pair {w = w} f ηL₂ ηR₂ hL hR tE sE) (↔-pair {X = X} {Y} x) =
  trans (cong (λ Z → proj₁ (tag w Z)) (hL X))
    (trans (tagP f x)
      (cong (λ U → just (toRenameᵗ (ιʷ w) U)) (sym (hR Y))))
tagO (FundI-pair {w = w} f ηL₂ ηR₂ hL hR tE sE) (only-pair {X = X} o) =
  trans (cong (λ Z → proj₁ (tag w Z)) (hL X)) (tagO f o)
rsealP (FundI-pair f ηL₂ ηR₂ hL hR tE sE) ↔-here = sE
rsealP (FundI-pair {w = w} f ηL₂ ηR₂ hL hR tE sE)
    (↔-pair {X = X} {Y} x) =
  subst₂ RSealed (cong (sdescOf w) (sym (hL X)))
    (cong (λ U → ＇ toRenameᵗ (ιʷ w) U) (sym (hR Y))) (rsealP f x)
noOrphan (FundI-pair f ηL₂ ηR₂ hL hR tE sE) (orph-pair o) =
  noOrphan f o

-- one more variable, left-only, read as the store variable of ηL₂ at
-- zero: the name has no partner
FundI-only : ∀ {Φ : Corr Δ Δ′} {w ηL₁ ηR} {δ₁ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL₁ ηR δ₁
  → (ηL₂ : suc Δ ↪ᵗ ΔL w)
  → (∀ X → toRenameᵗ ηL₂ (Fin.suc X) ≡ toRenameᵗ ηL₁ X)
  → proj₁ (tag w (toRenameᵗ ηL₂ Fin.zero)) ≡ nothing
  → FundI (only Φ) w ηL₂ ηR
      (extOnlyI (＇ toRenameᵗ ηL₂ Fin.zero)
        (syn (toRenameᵗ ηL₂ Fin.zero)) δ₁)
δl≡ (FundI-only f ηL₂ hL tE) Fin.zero = refl
δl≡ (FundI-only f ηL₂ hL tE) (Fin.suc X) =
  trans (δl≡ f X) (cong ＇_ (sym (hL X)))
δr≡ (FundI-only f ηL₂ hL tE) Y = δr≡ f Y
leaf≡ (FundI-only f ηL₂ hL tE) Fin.zero = refl
leaf≡ (FundI-only f ηL₂ hL tE) (Fin.suc X) =
  trans (leaf≡ f X) (cong syn (sym (hL X)))
tagP (FundI-only {w = w} f ηL₂ hL tE) (↔-only {X = X} x) =
  trans (cong (λ Z → proj₁ (tag w Z)) (hL X)) (tagP f x)
tagO (FundI-only f ηL₂ hL tE) only-here = tE
tagO (FundI-only {w = w} f ηL₂ hL tE) (only-only {X = X} o) =
  trans (cong (λ Z → proj₁ (tag w Z)) (hL X)) (tagO f o)
rsealP (FundI-only {w = w} f ηL₂ hL tE) (↔-only {X = X} x) =
  subst (λ Z → RSealed (sdescOf w Z) _) (sym (hL X)) (rsealP f x)
noOrphan (FundI-only f ηL₂ hL tE) (orph-only o) = noOrphan f o

------------------------------------------------------------------------
-- Related closing substitutions
------------------------------------------------------------------------

-- typing at a right type, along an extension
typed-↑ : ∀ {w w′ : World} (e : w′ ⊒ w) {Δ Δ′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (B : Ty Δ′) {V}
  → Typedᴿ w (substᵗ (δr δ) B) V
  → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) B) (renameᵗᵐ (ρS e) V)
typed-↑ e {δ = δ} B t =
  Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) B) (Typedᴿ-mono e t)

𝒢-mono : ∀ d n {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {w w′ : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {σL σR} → GoodI δ → (e : w′ ⊒ w)
  → 𝒢 d n γ w δ σL σR
  → 𝒢 d n γ w′ (δ ↑ᴵ e) (λ x → renameᵗᵐ (ρL e) (σL x))
      (λ x → renameᵗᵐ (ρS e) (σR x))
𝒢-mono d n {δ = δ} g e G {x} {A} {B} {p} x∈ with G x∈
𝒢-mono d n {δ = δ} g e G {x} {A} {B} {p} x∈ | vl , vr , t , r =
  renameᵗᵐ-preserves-Value (ρL e) vl , renameᵗᵐ-preserves-Value (ρS e) vr ,
  typed-↑ e {δ = δ} B t , 𝒱-mono d n p e g r

𝒢-down : ∀ d {n n′} → n′ ≤ n → ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ}
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {σL σR} → GoodI δ
  → 𝒢 d n γ w δ σL σR → 𝒢 d n′ γ w δ σL σR
𝒢-down d le g G {p = p} x∈ with G x∈
𝒢-down d le g G {p = p} x∈ | vl , vr , t , r =
  vl , vr , t , 𝒱-down d le p _ g r

------------------------------------------------------------------------
-- Typing the closed right term
------------------------------------------------------------------------

-- the right context of γ, at x
rightCtx-∋ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {x A B p}
  → γ ∋ᵖ x ⦂ ⟪ A , B , p ⟫ → rightCtx γ ∋ᶜ x ⦂ B
rightCtx-∋ Zᵖ = TC.Z
rightCtx-∋ (Sᵖ x∈) = TC.S (rightCtx-∋ x∈)

-- and its converse, after a renaming
rightCtx-∋⁻ : ∀ {Φ : Corr Δ Δ′} {Θ} (ρ : Δ′ ⇒ʳ Θ) (γ : PrecCtx Φ) {x T}
  → renameCtx ρ (rightCtx γ) ∋ᶜ x ⦂ T
  → Σ[ e ∈ PrecEntry Φ ] (γ ∋ᵖ x ⦂ e × T ≡ renameᵗ ρ (rightTy e))
rightCtx-∋⁻ ρ (e ∷ γ) TC.Z = e , Zᵖ , refl
rightCtx-∋⁻ ρ (e ∷ γ) (TC.S x∈) with rightCtx-∋⁻ ρ γ x∈
rightCtx-∋⁻ ρ (e ∷ γ) (TC.S x∈) | e′ , x∈′ , eq = e′ , Sᵖ x∈′ , eq

-- nothing is bound in Δ′'s store
lifts-empty : ∀ {Θ} {X : TyVar Θ} {A} → liftsᵗ Θ ∋ X ⦂ A → ⊥
lifts-empty {suc Θ} (S-lift∋ x∈ eq) = lifts-empty x∈

lifts-ren : ∀ {Θ Θ′} (ρ : Θ ⇒ʳ Θ′) (Σ : TyStore Θ′)
  → StoreRename ρ (liftsᵗ Θ) Σ
lifts-ren ρ Σ x∈ = ⊥-elim (lifts-empty x∈)

-- a right type read through the fundamental lemma's interpretation
δr-ty : ∀ {Φ : Corr Δ Δ′} {w ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL ηR δ → (B : Ty Δ′)
  → substᵗ (δr δ) B
    ≡ renameᵗ (toRenameᵗ (ιʷ w)) (renameᵗ (toRenameᵗ ηR) B)
δr-ty {w = w} {ηR = ηR} f B =
  trans (substᵗ-cong B (δr≡ f))
    (trans (subst-varᵗ (λ Y → toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y)) B)
      (sym (renameᵗ-comp (toRenameᵗ ηR) (toRenameᵗ (ιʷ w)) B)))

closeTyped : ∀ d n {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {w ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {σL σR} {M′ B}
  → ⟨ Δ′ , liftsᵗ Δ′ , rightCtx γ ⟩ ⊢ M′ ⦂ B
  → FundI Φ w ηL ηR δ → 𝒢 d n γ w δ σL σR
  → Typedᴿ w (substᵗ (δr δ) B) (close ηR σR M′)
closeTyped d n {γ = γ} {w} {ηR = ηR} {σR = σR} {B = B} t f G =
  typedᴿ (renameᵗ (toRenameᵗ ηR) B) (δr-ty f B)
    (typing-subst wf
      (typing-renameᵗ {rho = ηR} (lifts-ren (toRenameᵗ ηR) (ΣR w)) t))
  where
  wf : SubstWf (storeR w) (ΣR w) (renameCtx (toRenameᵗ ηR) (rightCtx γ))
    [] σR
  wf x∈ with rightCtx-∋⁻ (toRenameᵗ ηR) γ x∈
  wf x∈ | ⟪ A₀ , B₀ , p₀ ⟫ , y∈ , refl with G y∈
  wf x∈ | ⟪ A₀ , B₀ , p₀ ⟫ , y∈ , refl | vl , vr , typedᴿ T₀ eq t₀ , r =
    subst (λ T → ⟨ storeR w , ΣR w , [] ⟩ ⊢ σR _ ⦂ T)
      (renameᵗ-injective (toRenameᵗ-injective (ιʷ w))
        (trans (sym eq) (δr-ty f B₀)))
      t₀

------------------------------------------------------------------------
-- Clauses at a known direction
------------------------------------------------------------------------

𝒱⇒ : ∀ d n {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′)
    w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n (⇒⊑⇒ p q) w δ V V′ → funRel d n p q w δ V V′
𝒱⇒ ≺ n p q w r = r
𝒱⇒ ≻ n p q w r = r

⇒𝒱 : ∀ d n {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′)
    w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → funRel d n p q w δ V V′ → 𝒱 d n (⇒⊑⇒ p q) w δ V V′
⇒𝒱 ≺ n p q w r = r
⇒𝒱 ≻ n p q w r = r

𝒱ι : ∀ d n {Φ : Corr Δ Δ′} {ι} w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n (ι⊑ι {Φ = Φ} {ι = ι}) w δ V V′
  → Σ[ κ ∈ Const ] (V ≡ CastTerms.$ κ × V′ ≡ CastTerms.$ κ)
𝒱ι ≺ n w r = r
𝒱ι ≻ n w r = r

ι𝒱 : ∀ d n {Φ : Corr Δ Δ′} {ι} w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (κ : Const)
  → 𝒱 d n (ι⊑ι {Φ = Φ} {ι = ι}) w δ (CastTerms.$ κ) (CastTerms.$ κ)
ι𝒱 ≺ n w κ = κ , refl , refl
ι𝒱 ≻ n w κ = κ , refl , refl
