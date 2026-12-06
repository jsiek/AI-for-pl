{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Reveal (res : Resizing) where

-- File Charter:
--   * The one-sided (left) reveal and conceal lemmas of the
--     parametricity relation (notes/parametricity.md, Section 6).  The
--     interpretations ρI and ρO agree except at one position i, where ρI
--     reads the name α and ρO reads its representation type T
--     (`SetupL`); the kit `K` says how the relation at i reads sealed
--     values (`proof.Param.RevealKit`).
--   * `revL`: if V and V′ are related by ρI at B, then
--     `V ↑ 〖 α , T ↑ σL ρI B 〗` and V′ are related by ρO.
--     `concL`: if W and W′ are related by ρO at B, then
--     `W ↓ makeConceal α T (σL ρI B)` and W′ are related by ρI.
--     `revLℰ`, `concLℰ`: the same for expressions.
--   * Mutual induction on the stage, then the type.  At i the
--     conversion is `unseal`/`seal`; at another variable it is a
--     seal-free identity, removed by a step or absorbed by `Close`
--     (decision A′); at `⇒` the halves are used on the argument and the
--     result; at `∀` the left allocates a name β, the value's `∀` clause
--     is used at β with the relation `SealedL`, and the lemma is applied
--     twice, at i + 1 with K and at 0 with `kitSL`.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup; map)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency using (toRenameᵗ; id↪ᵗ)
open import Conversion
open import CastTerms hiding (subst)
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (ℰ-bind)
open import proof.Param.BindSide res
open import proof.Param.Compat res using (Cont-app₂)
open import proof.Param.RevealSyntax res
open import proof.Param.RevealKit res
open import proof.LR.ConvSyntax using (⟪_⟫↑; ⟪_⟫↓; ↑-pk; ↓-pk;
  〖〗-rename; makeConceal-rename; 〖〗-self; makeConceal-self;
  ext-injective)
open import proof.LR.Frame using (Frame; plug; reveal; conceal; app₂)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ m″ : ℕ

------------------------------------------------------------------------
-- The conversions
------------------------------------------------------------------------

cv : (ρ : Interp Δ m n) (α : Fin m) (T : Ty m) (B : Ty Δ)
  → Conv↑ m (substᵗ (σL ρ) B) (replaceTy α T (substᵗ (σL ρ) B))
cv ρ α T B = 〖 α , T ↑ substᵗ (σL ρ) B 〗

mc : (ρ : Interp Δ m n) (α : Fin m) (T : Ty m) (B : Ty Δ)
  → Conv↓ m (replaceTy α T (substᵗ (σL ρ) B)) (substᵗ (σL ρ) B)
mc ρ α T B = makeConceal α T (substᵗ (σL ρ) B)

cv-wk : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (α : Fin m) (T : Ty m)
  (B : Ty Δ)
  → ⟪ rename↑ (wkFin p) (cv ρ α T B) ⟫↑
    ≡ ⟪ cv (wkᴵ p q ρ) (wkFin p α) (wkTy p T) B ⟫↑
cv-wk p q ρ α T B =
  trans (〖〗-rename (wkFin p) (wkFin-inj p) α T (substᵗ (σL ρ) B))
    (cong (λ S → ⟪ 〖 wkFin p α , wkTy p T ↑ S 〗 ⟫↑)
      (sym (subst-wkL p q ρ B)))

mc-wk : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (α : Fin m) (T : Ty m)
  (B : Ty Δ)
  → ⟪ rename↓ (wkFin p) (mc ρ α T B) ⟫↓
    ≡ ⟪ mc (wkᴵ p q ρ) (wkFin p α) (wkTy p T) B ⟫↓
mc-wk p q ρ α T B =
  trans (makeConceal-rename (wkFin p) (wkFin-inj p) α T (substᵗ (σL ρ) B))
    (cong (λ S → ⟪ makeConceal (wkFin p α) (wkTy p T) S ⟫↓)
      (sym (subst-wkL p q ρ B)))

-- the interpretation under a ∀ whose variable is the newest name
exts-σ : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  (E : Entry (suc m′) n′) → entryL E ≡ ＇ zero → (C : Ty (suc Δ))
  → substᵗ (σL (E ∷ wkᴵ (≼-step p) q ρ)) C
    ≡ substᵗ (extsᵗ (σL (wkᴵ p q ρ))) C
exts-σ p q ρ E eE C = substᵗ-cong C pt
  where
  pt : ∀ X → σL (E ∷ wkᴵ (≼-step p) q ρ) X ≡ extsᵗ (σL (wkᴵ p q ρ)) X
  pt zero = eE
  pt (suc X) =
    trans (σL-wk (≼-step p) q ρ X)
      (trans (wkTy-step p (σL ρ X)) (cong ⇑ᵗ (sym (σL-wk p q ρ X))))

exts-wkL′ : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (C : Ty (suc Δ))
  → renameᵗ (extᵗ (wkFin p)) (substᵗ (extsᵗ (σL ρ)) C)
    ≡ substᵗ (extsᵗ (σL (wkᴵ p q ρ))) C
exts-wkL′ p q ρ C =
  trans (renameᵗ-subst (extᵗ (wkFin p)) (extsᵗ (σL ρ)) C)
    (substᵗ-cong C pt)
  where
  pt : ∀ X → renameᵗ (extᵗ (wkFin p)) (extsᵗ (σL ρ) X)
    ≡ extsᵗ (σL (wkᴵ p q ρ)) X
  pt zero = refl
  pt (suc X) =
    trans (renameᵗ-shift (wkFin p) (σL ρ X))
      (cong ⇑ᵗ (sym (σL-wk p q ρ X)))

cv-ext : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  (E : Entry (suc m′) n′) → entryL E ≡ ＇ zero → ∀ α T (C : Ty (suc Δ))
  → ⟪ rename↑ (extᵗ (wkFin p)) 〖 suc α , ⇑ᵗ T ↑ substᵗ (extsᵗ (σL ρ)) C 〗
    ⟫↑
    ≡ ⟪ cv (E ∷ wkᴵ (≼-step p) q ρ) (suc (wkFin p α)) (wkTy (≼-step p) T)
          C ⟫↑
cv-ext p q ρ E eE α T C =
  trans (〖〗-rename (extᵗ (wkFin p)) (ext-injective (wkFin-inj p))
          (suc α) (⇑ᵗ T) (substᵗ (extsᵗ (σL ρ)) C))
    (cong₂ (λ T′ S → ⟪ 〖 suc (wkFin p α) , T′ ↑ S 〗 ⟫↑)
      (trans (renameᵗ-shift (wkFin p) T) (sym (wkTy-step p T)))
      (sym (exts-wkL p q ρ E eE C)))

mc-ext : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  (E : Entry (suc m′) n′) → entryL E ≡ ＇ zero → ∀ α T (C : Ty (suc Δ))
  → ⟪ rename↓ (extᵗ (wkFin p))
        (makeConceal (suc α) (⇑ᵗ T) (substᵗ (extsᵗ (σL ρ)) C)) ⟫↓
    ≡ ⟪ mc (E ∷ wkᴵ (≼-step p) q ρ) (suc (wkFin p α)) (wkTy (≼-step p) T)
          C ⟫↓
mc-ext p q ρ E eE α T C =
  trans (makeConceal-rename (extᵗ (wkFin p)) (ext-injective (wkFin-inj p))
          (suc α) (⇑ᵗ T) (substᵗ (extsᵗ (σL ρ)) C))
    (cong₂ (λ T′ S → ⟪ makeConceal (suc (wkFin p α)) T′ S ⟫↓)
      (trans (renameᵗ-shift (wkFin p) T) (sym (wkTy-step p T)))
      (sym (exts-wkL p q ρ E eE C)))

∀-inj : ∀ {A B : Ty (suc m)} → `∀ A ≡ `∀ B → A ≡ B
∀-inj refl = refl

-- the annotation of a type application after one allocation
bind-ann : (p : m ≼ m′) (A : Ty m′) (X : Ty (suc m))
  → bind A ▷ᵇ renameᵗ (extᵗ (wkFin p)) X ≡ renameᵗ (extᵗ (wkFin (≼-step p))) X
bind-ann p A X =
  trans (renameᵗ-comp (extᵗ (wkFin p)) (extᵗ suc) X) (renameᵗ-cong X pt)
  where
  pt : ∀ Y → extᵗ suc (extᵗ (wkFin p) Y) ≡ extᵗ (wkFin (≼-step p)) Y
  pt zero = refl
  pt (suc Y) = refl

-- the right types of the two sides of a ∀ agree
σR-agree : (p : m ≼ m′) (p′ : m ≼ m″) (q : n ≼ n′) {ρI ρO : Interp Δ m n}
  → (∀ X → σR ρI X ≡ σR ρO X) → (C : Ty (suc Δ))
  → substᵗ (extsᵗ (σR (wkᴵ p q ρI))) C ≡ substᵗ (extsᵗ (σR (wkᴵ p′ q ρO))) C
σR-agree p p′ q {ρI} {ρO} sR C = substᵗ-cong C pt
  where
  pt : ∀ X → extsᵗ (σR (wkᴵ p q ρI)) X ≡ extsᵗ (σR (wkᴵ p′ q ρO)) X
  pt zero = refl
  pt (suc X) =
    cong ⇑ᵗ (trans (σR-wk p q ρI X)
      (trans (cong (wkTy q) (sR X)) (sym (σR-wk p′ q ρO X))))

------------------------------------------------------------------------
-- Steps
------------------------------------------------------------------------

reveal-∀-step : ∀ {V : Term m} {A : Ty m} {B C D : Ty (suc m)}
  {c : Conv↑ (suc m) C D}
  → Value V → D ≡ B
  → (V ↑ `∀↑ c) ⦂∀ B [ A ] —→[ bind A ]
      ((⇑ᵗᵐ V ⦂∀ bind A ▷ᵇ C [ ＇ zero ]) ↑ c ↑ 〖 zero , ⇑ᵗ A ↑ B 〗)
reveal-∀-step v refl = β-reveal-∀ v

conceal-∀-step : ∀ {V : Term m} {A : Ty m} {B C D : Ty (suc m)}
  {c : Conv↓ (suc m) C D}
  → Value V → D ≡ B
  → (V ↓ `∀↓ c) ⦂∀ B [ A ] —→[ bind A ]
      (⇑ᵗᵐ V ⦂∀ bind A ▷ᵇ C [ ＇ zero ] ↓ c ↑ 〖 zero , ⇑ᵗ A ↑ B 〗)
conceal-∀-step v refl = β-conceal-∀ v

sealed-value : ∀ {U : Term m} {α T} → Value (U ↓ seal α T) → Value U
sealed-value (v ↓ r) = v

------------------------------------------------------------------------
-- The relation at variables and base types
------------------------------------------------------------------------

𝒱-lookup : ∀ k {w : World k m n} {Δ′} (ρ : Interp Δ m n)
  (ρ′ : Interp Δ′ m n) X Y {V V′}
  → lookup ρ X ≡ lookup ρ′ Y → 𝒱 k w ρ (＇ X) V V′ → 𝒱 k w ρ′ (＇ Y) V V′
𝒱-lookup k {w} ρ ρ′ X Y {V} {V′} eq h =
  fromVar k ρ′ Y (substₚ (λ E → VarRel k w E V V′) eq (toVar k ρ X h))

𝒱-base : ∀ k {w : World k m n} {Δ′} {ρ : Interp Δ m n}
  {ρ′ : Interp Δ′ m n} ι {V V′}
  → 𝒱 k w ρ (‵ ι) V V′ → 𝒱 k w ρ′ (‵ ι) V V′
𝒱-base zero ι h = tt
𝒱-base (suc k) ι (h₀ , h) = 𝒱-base k ι h₀ , h

𝒱-★ : ∀ k {w : World k m n} {Δ′} {ρ : Interp Δ m n}
  {ρ′ : Interp Δ′ m n} {V V′}
  → 𝒱 k w ρ ★ V V′ → 𝒱 k w ρ′ ★ V V′
𝒱-★ zero h = tt
𝒱-★ (suc k) (h₀ , h) = 𝒱-★ k h₀ , h

-- a left value wrapped in an identity step at a variable
𝒱-wrapL : ∀ k {w : World k m n} (ρ : Interp Δ m n) X {V W V′}
  → IdStep (σL ρ X) V W → 𝒱 k w ρ (＇ X) V V′ → 𝒱 k w ρ (＇ X) W V′
𝒱-wrapL k ρ X st h =
  fromVar k ρ X (VarRel-wrapL k (lookup ρ X) st (toVar k ρ X h))

-- an identity left step at a variable
idStepL : ∀ k {w : World k m n} (ρ : Interp Δ m n) A {V V′ V₁}
  → V —→ V₁ → Value V₁ → Value V′ → 𝒱 k w ρ A V₁ V′
  → ℰ k w ρ A V V′
idStepL zero ρ A s v₁ v′ h = tt
idStepL (suc k) ρ A s v₁ v′ h =
  ℰ-antiL k (pure-step s) (ℰ-val k v₁ v′ (𝒱-down A h))

revOther : ∀ k {w : World k m n} (ρ : Interp Δ m n) X {α : Fin m}
  (T : Ty m) {S V V′}
  → σL ρ X ≡ S → α ∉ᵗ S → Value V → Value V′ → 𝒱 k w ρ (＇ X) V V′
  → ℰ k w ρ (＇ X) (V ↑ 〖 α , T ↑ S 〗) V′
revOther k ρ X {α} T {＇ Y} eS (∉-var ne) v v′ h with α ≟ Y
revOther k ρ X {α} T {＇ .α} eS (∉-var ne) v v′ h | yes refl =
  absurdₚ (≢ᶠ→≢ ne refl)
revOther k ρ X {α} T {＇ Y} eS (∉-var ne) v v′ h | no ne′ =
  idStepL k ρ (＇ X) (id-reveal v) v v′ h
revOther k ρ X T eS ∉-base v v′ h = idStepL k ρ (＇ X) (id-reveal v) v v′ h
revOther k ρ X T eS ∉-star v v′ h = idStepL k ρ (＇ X) (id-reveal v) v v′ h
revOther k ρ X {α} T eS (∉-fun a b) v v′ h =
  ℰ-val k (v ↑ fun) v′
    (𝒱-wrapL k ρ X (id-↦↑ (sym eS) (sf↓ α T a) (sf↑ α T b)) h)
revOther k ρ X {α} T eS (∉-all a) v v′ h =
  ℰ-val k (v ↑ all) v′
    (𝒱-wrapL k ρ X (id-∀↑ (sym eS) (sf↑ (suc α) (⇑ᵗ T) a)) h)

concOther : ∀ k {w : World k m n} (ρ : Interp Δ m n) X {α : Fin m}
  (T : Ty m) {S V V′}
  → σL ρ X ≡ S → α ∉ᵗ S → Value V → Value V′ → 𝒱 k w ρ (＇ X) V V′
  → ℰ k w ρ (＇ X) (V ↓ makeConceal α T S) V′
concOther k ρ X {α} T {＇ Y} eS (∉-var ne) v v′ h with α ≟ Y
concOther k ρ X {α} T {＇ .α} eS (∉-var ne) v v′ h | yes refl =
  absurdₚ (≢ᶠ→≢ ne refl)
concOther k ρ X {α} T {＇ Y} eS (∉-var ne) v v′ h | no ne′ =
  idStepL k ρ (＇ X) (id-conceal v) v v′ h
concOther k ρ X T eS ∉-base v v′ h =
  idStepL k ρ (＇ X) (id-conceal v) v v′ h
concOther k ρ X T eS ∉-star v v′ h =
  idStepL k ρ (＇ X) (id-conceal v) v v′ h
concOther k ρ X {α} T eS (∉-fun a b) v v′ h =
  ℰ-val k (v ↓ fun) v′
    (𝒱-wrapL k ρ X (id-↦↓ (trans (replaceTy-∉ T (∉-fun a b)) (sym eS))
      (sf↑ α T a) (sf↓ α T b)) h)
concOther k ρ X {α} T eS (∉-all a) v v′ h =
  ℰ-val k (v ↓ all) v′
    (𝒱-wrapL k ρ X (id-∀↓ (trans (replaceTy-∉ T (∉-all a)) (sym eS))
      (sf↓ (suc α) (⇑ᵗ T) a)) h)

------------------------------------------------------------------------
-- Setups
------------------------------------------------------------------------

-- a new entry in front
SetupL-cons : ∀ {ρI ρO : Interp Δ m n} {i α T}
  → SetupL ρI ρO i α T → (E : Entry m n) → α ∉ᵗ entryL E
  → SetupL (E ∷ ρI) (E ∷ ρO) (suc i) α T
SetupL-cons s E f = record
  { atI = atI s
  ; atO = atO s
  ; sameR = sR
  ; other = oth
  ; freshT = freshT s
  ; fresh = fr
  }
  where
  sR : ∀ X → σR (E ∷ _) X ≡ σR (E ∷ _) X
  sR zero = refl
  sR (suc X) = sameR s X
  oth : ∀ X → X ≢ suc _ → lookup (E ∷ _) X ≡ lookup (E ∷ _) X
  oth zero ne = refl
  oth (suc X) ne = other s X (λ eq → ne (cong suc eq))
  fr : ∀ X → X ≢ suc _ → _ ∉ᵗ σL (E ∷ _) X
  fr zero ne = f
  fr (suc X) ne = fresh s X (λ eq → ne (cong suc eq))

-- a left name allocated at the newest position, read at position 0
SetupL-new : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  (EI EO : Entry (suc m′) n′) → entryL EI ≡ ＇ zero
  → entryR EI ≡ entryR EO → zero ∉ᵗ entryL EO
  → SetupL (EI ∷ wkᴵ (≼-step p) q ρ) (EO ∷ wkᴵ (≼-step p) q ρ) zero zero
      (entryL EO)
SetupL-new p q ρ EI EO eI eR f = record
  { atI = eI
  ; atO = refl
  ; sameR = sR
  ; other = oth
  ; freshT = f
  ; fresh = fr
  }
  where
  sR : ∀ X → σR (EI ∷ wkᴵ (≼-step p) q ρ) X ≡ σR (EO ∷ wkᴵ (≼-step p) q ρ) X
  sR zero = eR
  sR (suc X) = refl
  oth : ∀ X → X ≢ zero
    → lookup (EI ∷ wkᴵ (≼-step p) q ρ) X ≡ lookup (EO ∷ wkᴵ (≼-step p) q ρ) X
  oth zero ne = ⊥-elim (ne refl)
  oth (suc X) ne = refl
  fr : ∀ X → X ≢ zero → zero ∉ᵗ σL (EI ∷ wkᴵ (≼-step p) q ρ) X
  fr zero ne = ⊥-elim (ne refl)
  fr (suc X) ne =
    subst (zero ∉ᵗ_) (sym (σL-wk (≼-step p) q ρ X)) (∉-step p (σL ρ X))

sp-wk′ : (K : KitL) {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
  {ρI ρO : Interp Δ m n} {i : Fin Δ} {α : Fin m} {T : Ty m}
  → Sp K k w α T (lookup ρI i) (lookup ρO i)
  → Sp K k w′ (wkFin (leL e) α) (wkTy (leL e) T) (lookup (ρI ↑ᴵ e) i)
      (lookup (ρO ↑ᴵ e) i)
sp-wk′ K e {ρI} {ρO} {i} sp =
  subst₂ (Sp K _ _ _ _) (sym (lookup-map i _ ρI)) (sym (lookup-map i _ ρO))
    (sp-wk K e sp)

------------------------------------------------------------------------
-- The lemma
------------------------------------------------------------------------

-- the entry a left name allocated at the instance T₂ reads with
NewL : (T₂ : Ty m′) (T₂′ : Ty n′) (R₂ : SemRel) → Kripke R₂
  → Entry (suc m′) n′
NewL {m′} T₂ T₂′ R₂ κ₂ =
  sem (＇ zero) T₂′ (SealedL m′ (wkTy (≼-step ≼-refl) T₂) R₂)
    (SealedL-kripke m′ (wkTy (≼-step ≼-refl) T₂) κ₂)

spNew : ∀ {k} {w : World k (suc m′) n′} (T₂ : Ty m′) (T₂′ : Ty n′)
  (R₂ : SemRel) (κ₂ : Kripke R₂)
  → Sp kitSL k w zero (wkTy (≼-step ≼-refl) T₂) (NewL T₂ T₂′ R₂ κ₂)
      (sem (wkTy (≼-step ≼-refl) T₂) T₂′ R₂ κ₂)
spNew T₂ T₂′ R₂ κ₂ =
  spsl (wkTy (≼-step ≼-refl) T₂) ≼-refl R₂ κ₂ T₂′
    (sym (wkTy-refl (wkTy (≼-step ≼-refl) T₂))) refl refl

-- the interpretation after a left allocation at the instance T₂
stepNew : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (T₂ : Ty m′)
  (T₂′ : Ty n′) (R₂ : SemRel) (κ₂ : Kripke R₂)
  → sem (wkTy (≼-step ≼-refl) T₂) T₂′ R₂ κ₂ ∷ wkᴵ (≼-step p) q ρ
    ≡ stepᴵ (bind T₂) (wkᴵ p q ρ ,ᴵ sem T₂ T₂′ R₂ κ₂)
stepNew p q ρ T₂ T₂′ R₂ κ₂ =
  cong₂ _∷_ (cong (λ X → sem (wkTy (≼-step ≼-refl) T₂) X R₂ κ₂)
              (sym (wkTy-refl T₂′)))
    (sym (wkᴵ-trans p (≼-step ≼-refl) q ≼-refl ρ))

annL : {ρI ρO : Interp Δ m n} {i : Fin Δ} {α : Fin m} {T : Ty m}
  → SetupL ρI ρO i α T → (p : m ≼ m′) (q : n ≼ n′) (C : Ty (suc Δ))
  → renameᵗ (extᵗ (wkFin p))
      (replaceTy (suc α) (⇑ᵗ T) (substᵗ (extsᵗ (σL ρI)) C))
    ≡ substᵗ (extsᵗ (σL (wkᴵ p q ρO))) C
annL {ρO = ρO} s p q C =
  trans (cong (renameᵗ (extᵗ (wkFin p))) (∀-inj (SetupL-subst s (`∀ C))))
    (exts-wkL′ p q ρO C)

mutual
  revL : (K : KitL) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) {V : Term m} {V′ : Term n} → Value V → Value V′
    → 𝒱 k w ρI B V V′ → ℰ k w ρO B (V ↑ cv ρI α T B) V′
  revL K k {i = i} s sp (＇ X) v v′ h with X ≟ i
  revL K zero s sp (＇ X) v v′ h | yes refl = tt
  revL K (suc k) {w = w} {ρI} {ρO} {α = α} {T} s sp (＇ X) {V} {V′} v v′ h
    | yes refl = goal (unsealV K k sp (toVar (suc k) ρI X h))
    where
    goal : ∃ₚ[ U ∈ Term _ ] (V ≐ U ↓ seal α T
             ∧ VarRel k ⌊ w ⌋ (lookup ρO X) U V′)
      → ℰ (suc k) w ρO (＇ X) (V ↑ cv ρI α T (＇ X)) V′
    goal (U , (refl , r)) =
      ℰ-cong refl (sym (↑-pk (〖〗-self α T (atI s)))) refl
        (ℰ-antiL k (pure-step (conceal-reveal (sealed-value v)))
          (ℰ-val k (sealed-value v) v′ (fromVar k ρO X r)))
  revL K k {ρI = ρI} {ρO} {i} {α} {T} s sp (＇ X) v v′ h | no ne =
    revOther k ρO X T (sym (cong entryL (other s X ne))) (fresh s X ne)
      v v′ (𝒱-lookup k ρI ρO X X (other s X ne) h)
  revL K k {ρO = ρO} s sp (‵ ι) v v′ h =
    idStepL k ρO (‵ ι) (id-reveal v) v v′ (𝒱-base k ι h)
  revL K k {ρO = ρO} s sp ★ v v′ h =
    idStepL k ρO ★ (id-reveal v) v v′ (𝒱-★ k h)
  revL K k s sp (A ⇒ C) v v′ h =
    ℰ-val k (v ↑ fun) v′ (revL⇒ K k s sp A C v v′ h)
  revL K k s sp (`∀ C) v v′ h =
    ℰ-val k (v ↑ all) v′ (revL∀ K k s sp C v v′ h)

  concL : (K : KitL) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) {W : Term m} {W′ : Term n} → Value W → Value W′
    → 𝒱 k w ρO B W W′ → ℰ k w ρI B (W ↓ mc ρI α T B) W′
  concL K k {i = i} s sp (＇ X) v v′ h with X ≟ i
  concL K k {w = w} {ρI} {ρO} {α = α} {T} s sp (＇ X) {W} {W′} v v′ h
    | yes refl =
    ℰ-cong refl (sym (↓-pk (makeConceal-self α T (atI s)))) refl
      (ℰ-val k (v ↓ seal) v′
        (fromVar k ρI X (sealV K k sp (toVar k ρO X h))))
  concL K k {ρI = ρI} {ρO} {i} {α} {T} s sp (＇ X) v v′ h | no ne =
    concOther k ρI X T refl (fresh s X ne) v v′
      (𝒱-lookup k ρO ρI X X (sym (other s X ne)) h)
  concL K k {ρI = ρI} s sp (‵ ι) v v′ h =
    idStepL k ρI (‵ ι) (id-conceal v) v v′ (𝒱-base k ι h)
  concL K k {ρI = ρI} s sp ★ v v′ h =
    idStepL k ρI ★ (id-conceal v) v v′ (𝒱-★ k h)
  concL K k s sp (A ⇒ C) v v′ h =
    ℰ-val k (v ↓ fun) v′ (concL⇒ K k s sp A C v v′ h)
  concL K k s sp (`∀ C) v v′ h =
    ℰ-val k (v ↓ all) v′ (concL∀ K k s sp C v v′ h)

  revL⇒ : (K : KitL) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (A C : Ty Δ) {V : Term m} {V′ : Term n} → Value V → Value V′
    → 𝒱 k w ρI (A ⇒ C) V V′
    → 𝒱 k w ρO (A ⇒ C) (V ↑ (mc ρI α T A ↦↑ cv ρI α T C)) V′
  revL⇒ K zero s sp A C v v′ h = tt
  revL⇒ K (suc k) {w = w} {ρI} {ρO} {i} {α} {T} s sp A C {V} {V′} v v′
      (h₀ , hf) =
    revL⇒ K k s (sp-down K sp) A C v v′ h₀ , up (λ {m′} {n′} → fun′ {m′} {n′})
    where
    fun′ : ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
      (W : Term m′) (W′ : Term n′) → Value W → Value W′
      → 𝒱 (suc k) w′ (ρO ↑ᴵ e) A W W′
      → ℰ (suc k) w′ (ρO ↑ᴵ e) C
          (wkTm (leL e) (V ↑ (mc ρI α T A ↦↑ cv ρI α T C)) · W)
          (wkTm (leR e) V′ · W′)
    fun′ w′ e W W′ u u′ hW =
      ℰ-antiL k (pure-step (β-reveal-⇒ wv u))
        (ℰ-cong refl eqT refl (revLℰ K k s′ sp′ C inner))
      where
      p = leL e
      q = leR e
      wv = renameᵗᵐ-preserves-Value (emb p) v
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      s′ = SetupL-wk p q s
      sp′ = sp-wk′ K ⌊ e ⌋ᵉ {ρI} {ρO} {i} (sp-down K sp)
      inner : ℰ k ⌊ w′ ⌋ (ρI ↑ᴵ e) C
        (wkTm p V · (W ↓ mc (ρI ↑ᴵ e) (wkFin p α) (wkTy p T) A))
        (wkTm q V′ · W′)
      inner =
        ℰ-bind k (app₂ (wkTm p V) wv) (app₂ (wkTm q V′) wv′)
          (concL K k s′ sp′ A u u′ (𝒱-down A hW))
          (Cont-app₂ k ⌊ w′ ⌋ (ρI ↑ᴵ e) wv wv′
            (𝒱-down (A ⇒ C) (mono𝒱 (suc k) e ρI (A ⇒ C) (h₀ , hf))))
      eqT : (wkTm p V · (W ↓ mc (ρI ↑ᴵ e) (wkFin p α) (wkTy p T) A))
              ↑ cv (ρI ↑ᴵ e) (wkFin p α) (wkTy p T) C
          ≡ (wkTm p V · (W ↓ rename↓ (wkFin p) (mc ρI α T A)))
              ↑ rename↑ (wkFin p) (cv ρI α T C)
      eqT =
        trans (cong (λ Z → (wkTm p V · Z) ↑ cv (ρI ↑ᴵ e) (wkFin p α)
                                                (wkTy p T) C)
                (↓-pk (sym (mc-wk p q ρI α T A))))
          (↑-pk (sym (cv-wk p q ρI α T C)))

  concL⇒ : (K : KitL) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (A C : Ty Δ) {W : Term m} {W′ : Term n} → Value W → Value W′
    → 𝒱 k w ρO (A ⇒ C) W W′
    → 𝒱 k w ρI (A ⇒ C) (W ↓ (cv ρI α T A ↦↓ mc ρI α T C)) W′
  concL⇒ K zero s sp A C v v′ h = tt
  concL⇒ K (suc k) {w = w} {ρI} {ρO} {i} {α} {T} s sp A C {W} {W′} v v′
      (h₀ , hf) =
    concL⇒ K k s (sp-down K sp) A C v v′ h₀ , up (λ {m′} {n′} → fun′ {m′} {n′})
    where
    fun′ : ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
      (X : Term m′) (X′ : Term n′) → Value X → Value X′
      → 𝒱 (suc k) w′ (ρI ↑ᴵ e) A X X′
      → ℰ (suc k) w′ (ρI ↑ᴵ e) C
          (wkTm (leL e) (W ↓ (cv ρI α T A ↦↓ mc ρI α T C)) · X)
          (wkTm (leR e) W′ · X′)
    fun′ w′ e X X′ u u′ hX =
      ℰ-antiL k (pure-step (β-conceal-⇒ wv u))
        (ℰ-cong refl eqT refl (concLℰ K k s′ sp′ C inner))
      where
      p = leL e
      q = leR e
      wv = renameᵗᵐ-preserves-Value (emb p) v
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      s′ = SetupL-wk p q s
      sp′ = sp-wk′ K ⌊ e ⌋ᵉ {ρI} {ρO} {i} (sp-down K sp)
      inner : ℰ k ⌊ w′ ⌋ (ρO ↑ᴵ e) C
        (wkTm p W · (X ↑ cv (ρI ↑ᴵ e) (wkFin p α) (wkTy p T) A))
        (wkTm q W′ · X′)
      inner =
        ℰ-bind k (app₂ (wkTm p W) wv) (app₂ (wkTm q W′) wv′)
          (revL K k s′ sp′ A u u′ (𝒱-down A hX))
          (Cont-app₂ k ⌊ w′ ⌋ (ρO ↑ᴵ e) wv wv′
            (𝒱-down (A ⇒ C) (mono𝒱 (suc k) e ρO (A ⇒ C) (h₀ , hf))))
      eqT : (wkTm p W · (X ↑ cv (ρI ↑ᴵ e) (wkFin p α) (wkTy p T) A))
              ↓ mc (ρI ↑ᴵ e) (wkFin p α) (wkTy p T) C
          ≡ (wkTm p W · (X ↑ rename↑ (wkFin p) (cv ρI α T A)))
              ↓ rename↓ (wkFin p) (mc ρI α T C)
      eqT =
        trans (cong (λ Z → (wkTm p W · Z) ↓ mc (ρI ↑ᴵ e) (wkFin p α)
                                                (wkTy p T) C)
                (↑-pk (sym (cv-wk p q ρI α T A))))
          (↓-pk (sym (mc-wk p q ρI α T C)))

  revL∀ : (K : KitL) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (C : Ty (suc Δ)) {V : Term m} {V′ : Term n} → Value V → Value V′
    → 𝒱 k w ρI (`∀ C) V V′
    → 𝒱 k w ρO (`∀ C)
        (V ↑ `∀↑ 〖 suc α , ⇑ᵗ T ↑ substᵗ (extsᵗ (σL ρI)) C 〗) V′
  revL∀ K zero s sp C v v′ h = tt
  revL∀ K (suc zero) s sp C v v′ (h₀ , hf) =
    tt , up (λ {m′} {n′} w′ e T₂ T₂′ R₂ κ₂ →
      ℰ-antiL zero
        (reveal-∀-step (renameᵗᵐ-preserves-Value (emb (leL e)) v)
          (annL s (leL e) (leR e) C))
        tt)
  revL∀ K (suc (suc k)) {w = w} {ρI} {ρO} {i} {α} {T} s sp C {V} {V′}
      v v′ (h₀ , hf) =
    revL∀ K (suc k) s (sp-down K sp) C v v′ h₀
    , up (λ {m′} {n′} → all′ {m′} {n′})
    where
    c = 〖 suc α , ⇑ᵗ T ↑ substᵗ (extsᵗ (σL ρI)) C 〗
    all′ : ∀ {m′ n′} (w′ : World (suc (suc k)) m′ n′) (e : w′ ⊒ w)
      (T₂ : Ty m′) (T₂′ : Ty n′) (R₂ : SemRel) (κ₂ : Kripke R₂)
      → ℰ (suc (suc k)) w′ (ρO ↑ᴵ e ,ᴵ sem T₂ T₂′ R₂ κ₂) C
          (wkTm (leL e) (V ↑ `∀↑ c)
            ⦂∀ substᵗ (extsᵗ (σL (ρO ↑ᴵ e))) C [ T₂ ])
          (wkTm (leR e) V′ ⦂∀ substᵗ (extsᵗ (σR (ρO ↑ᴵ e))) C [ T₂′ ])
    all′ {m′} {n′} w′ e T₂ T₂′ R₂ κ₂ =
      ℰ-antiL (suc k) (reveal-∀-step wv (annL s p q C))
        (ℰ-cong (stepNew p q ρO T₂ T₂′ R₂ κ₂) eqL eqR outer)
      where
      p = leL e
      q = leR e
      wv = renameᵗᵐ-preserves-Value (emb p) v
      w₁ = allocL ⌊ w′ ⌋
      e₁ : w₁ ⊒ ⌊ w ⌋
      e₁ = ⊒-trans ⊒-allocL ⌊ e ⌋ᵉ
      T₁ = wkTy (≼-step ≼-refl) T₂
      Em = NewL T₂ T₂′ R₂ κ₂
      Eo = sem T₁ T₂′ R₂ κ₂
      ρI₁ = wkᴵ (≼-step p) q ρI
      ρO₁ = wkᴵ (≼-step p) q ρO
      -- the value's ∀ clause at the new name
      h₃ : ℰ (suc k) w₁ (Em ∷ ρI₁) C
             (wkTm (≼-step p) V ⦂∀ substᵗ (extsᵗ (σL ρI₁)) C [ ＇ zero ])
             (wkTm q V′ ⦂∀ substᵗ (extsᵗ (σR ρI₁)) C [ T₂′ ])
      h₃ = down (snd h₀) w₁ e₁ (＇ zero) T₂′ _ (SealedL-kripke m′ T₁ κ₂)
      -- the inner reveal, at i + 1
      inner : ℰ (suc k) w₁ (Em ∷ ρO₁) C
        ((wkTm (≼-step p) V ⦂∀ substᵗ (extsᵗ (σL ρI₁)) C [ ＇ zero ])
          ↑ cv (Em ∷ ρI₁) (suc (wkFin p α)) (wkTy (≼-step p) T) C)
        (wkTm q V′ ⦂∀ substᵗ (extsᵗ (σR ρI₁)) C [ T₂′ ])
      inner =
        revLℰ K (suc k)
          (SetupL-cons (SetupL-wk (≼-step p) q s) Em
            (∉-var fin-suc≢zero))
          (sp-wk′ K e₁ {ρI} {ρO} {i} (sp-down K sp)) C h₃
      -- the outer reveal of the new name, at 0
      outer : ℰ (suc k) w₁ (Eo ∷ ρO₁) C
        (((wkTm (≼-step p) V ⦂∀ substᵗ (extsᵗ (σL ρI₁)) C [ ＇ zero ])
          ↑ cv (Em ∷ ρI₁) (suc (wkFin p α)) (wkTy (≼-step p) T) C)
          ↑ cv (Em ∷ ρO₁) zero T₁ C)
        (wkTm q V′ ⦂∀ substᵗ (extsᵗ (σR ρI₁)) C [ T₂′ ])
      outer =
        revLℰ kitSL (suc k)
          (SetupL-new p q ρO Em Eo refl refl (∉-step ≼-refl T₂))
          (spNew T₂ T₂′ R₂ κ₂) C inner
      eqL : ((wkTm (≼-step p) V ⦂∀ substᵗ (extsᵗ (σL ρI₁)) C [ ＇ zero ])
              ↑ cv (Em ∷ ρI₁) (suc (wkFin p α)) (wkTy (≼-step p) T) C)
              ↑ cv (Em ∷ ρO₁) zero T₁ C
          ≡ ((⇑ᵗᵐ (wkTm p V) ⦂∀ bind T₂ ▷ᵇ
                renameᵗ (extᵗ (wkFin p)) (substᵗ (extsᵗ (σL ρI)) C)
                [ ＇ zero ])
              ↑ rename↑ (extᵗ (wkFin p)) c)
              ↑ 〖 zero , ⇑ᵗ T₂ ↑ substᵗ (extsᵗ (σL (ρO ↑ᴵ e))) C 〗
      eqL =
        trans (cong (λ M → (M ↑ cv (Em ∷ ρI₁) (suc (wkFin p α))
                                  (wkTy (≼-step p) T) C)
                           ↑ cv (Em ∷ ρO₁) zero T₁ C)
                (cong₂ (λ M B → M ⦂∀ B [ ＇ zero ])
                  (sym (wkTm-trans p (≼-step ≼-refl) V))
                  (sym (trans (bind-ann p T₂ _)
                    (exts-wkL′ (≼-step p) q ρI C)))))
          (trans (cong (λ Y → Y ↑ cv (Em ∷ ρO₁) zero T₁ C)
                   (↑-pk (sym (cv-ext p q ρI Em refl α T C))))
            (↑-pk (cong₂ (λ T′ S → ⟪ 〖 zero , T′ ↑ S 〗 ⟫↑)
              (wkTy-s T₂) (exts-σ p q ρO Em refl C))))
      eqR : wkTm q V′ ⦂∀ substᵗ (extsᵗ (σR ρI₁)) C [ T₂′ ]
          ≡ wkTm q V′ ⦂∀ substᵗ (extsᵗ (σR (ρO ↑ᴵ e))) C [ T₂′ ]
      eqR = cong (λ B → wkTm q V′ ⦂∀ B [ T₂′ ])
              (σR-agree (≼-step p) p q {ρI} {ρO} (sameR s) C)

  concL∀ : (K : KitL) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (C : Ty (suc Δ)) {W : Term m} {W′ : Term n} → Value W → Value W′
    → 𝒱 k w ρO (`∀ C) W W′
    → 𝒱 k w ρI (`∀ C)
        (W ↓ `∀↓ makeConceal (suc α) (⇑ᵗ T) (substᵗ (extsᵗ (σL ρI)) C)) W′
  concL∀ K zero s sp C v v′ h = tt
  concL∀ K (suc zero) {ρI = ρI} s sp C v v′ (h₀ , hf) =
    tt , up (λ {m′} {n′} w′ e T₂ T₂′ R₂ κ₂ →
      ℰ-antiL zero
        (conceal-∀-step (renameᵗᵐ-preserves-Value (emb (leL e)) v)
          (exts-wkL′ (leL e) (leR e) ρI C))
        tt)
  concL∀ K (suc (suc k)) {w = w} {ρI} {ρO} {i} {α} {T} s sp C {W} {W′}
      v v′ (h₀ , hf) =
    concL∀ K (suc k) s (sp-down K sp) C v v′ h₀
    , up (λ {m′} {n′} → all′ {m′} {n′})
    where
    d = makeConceal (suc α) (⇑ᵗ T) (substᵗ (extsᵗ (σL ρI)) C)
    all′ : ∀ {m′ n′} (w′ : World (suc (suc k)) m′ n′) (e : w′ ⊒ w)
      (T₂ : Ty m′) (T₂′ : Ty n′) (R₂ : SemRel) (κ₂ : Kripke R₂)
      → ℰ (suc (suc k)) w′ (ρI ↑ᴵ e ,ᴵ sem T₂ T₂′ R₂ κ₂) C
          (wkTm (leL e) (W ↓ `∀↓ d)
            ⦂∀ substᵗ (extsᵗ (σL (ρI ↑ᴵ e))) C [ T₂ ])
          (wkTm (leR e) W′ ⦂∀ substᵗ (extsᵗ (σR (ρI ↑ᴵ e))) C [ T₂′ ])
    all′ {m′} {n′} w′ e T₂ T₂′ R₂ κ₂ =
      ℰ-antiL (suc k) (conceal-∀-step wv (exts-wkL′ p q ρI C))
        (ℰ-cong (stepNew p q ρI T₂ T₂′ R₂ κ₂) eqL eqR outer)
      where
      p = leL e
      q = leR e
      wv = renameᵗᵐ-preserves-Value (emb p) v
      w₁ = allocL ⌊ w′ ⌋
      e₁ : w₁ ⊒ ⌊ w ⌋
      e₁ = ⊒-trans ⊒-allocL ⌊ e ⌋ᵉ
      T₁ = wkTy (≼-step ≼-refl) T₂
      Em = NewL T₂ T₂′ R₂ κ₂
      Eo = sem T₁ T₂′ R₂ κ₂
      ρI₁ = wkᴵ (≼-step p) q ρI
      ρO₁ = wkᴵ (≼-step p) q ρO
      h₃ : ℰ (suc k) w₁ (Em ∷ ρO₁) C
             (wkTm (≼-step p) W ⦂∀ substᵗ (extsᵗ (σL ρO₁)) C [ ＇ zero ])
             (wkTm q W′ ⦂∀ substᵗ (extsᵗ (σR ρO₁)) C [ T₂′ ])
      h₃ = down (snd h₀) w₁ e₁ (＇ zero) T₂′ _ (SealedL-kripke m′ T₁ κ₂)
      inner : ℰ (suc k) w₁ (Em ∷ ρI₁) C
        ((wkTm (≼-step p) W ⦂∀ substᵗ (extsᵗ (σL ρO₁)) C [ ＇ zero ])
          ↓ mc (Em ∷ ρI₁) (suc (wkFin p α)) (wkTy (≼-step p) T) C)
        (wkTm q W′ ⦂∀ substᵗ (extsᵗ (σR ρO₁)) C [ T₂′ ])
      inner =
        concLℰ K (suc k)
          (SetupL-cons (SetupL-wk (≼-step p) q s) Em
            (∉-var fin-suc≢zero))
          (sp-wk′ K e₁ {ρI} {ρO} {i} (sp-down K sp)) C h₃
      outer : ℰ (suc k) w₁ (Eo ∷ ρI₁) C
        (((wkTm (≼-step p) W ⦂∀ substᵗ (extsᵗ (σL ρO₁)) C [ ＇ zero ])
          ↓ mc (Em ∷ ρI₁) (suc (wkFin p α)) (wkTy (≼-step p) T) C)
          ↑ cv (Em ∷ ρI₁) zero T₁ C)
        (wkTm q W′ ⦂∀ substᵗ (extsᵗ (σR ρO₁)) C [ T₂′ ])
      outer =
        revLℰ kitSL (suc k)
          (SetupL-new p q ρI Em Eo refl refl (∉-step ≼-refl T₂))
          (spNew T₂ T₂′ R₂ κ₂) C inner
      eqL : ((wkTm (≼-step p) W ⦂∀ substᵗ (extsᵗ (σL ρO₁)) C [ ＇ zero ])
              ↓ mc (Em ∷ ρI₁) (suc (wkFin p α)) (wkTy (≼-step p) T) C)
              ↑ cv (Em ∷ ρI₁) zero T₁ C
          ≡ ((⇑ᵗᵐ (wkTm p W) ⦂∀ bind T₂ ▷ᵇ
                renameᵗ (extᵗ (wkFin p))
                  (replaceTy (suc α) (⇑ᵗ T) (substᵗ (extsᵗ (σL ρI)) C))
                [ ＇ zero ])
              ↓ rename↓ (extᵗ (wkFin p)) d)
              ↑ 〖 zero , ⇑ᵗ T₂ ↑ substᵗ (extsᵗ (σL (ρI ↑ᴵ e))) C 〗
      eqL =
        trans (cong (λ M → (M ↓ mc (Em ∷ ρI₁) (suc (wkFin p α))
                                  (wkTy (≼-step p) T) C)
                           ↑ cv (Em ∷ ρI₁) zero T₁ C)
                (cong₂ (λ M B → M ⦂∀ B [ ＇ zero ])
                  (sym (wkTm-trans p (≼-step ≼-refl) W))
                  (sym (trans (bind-ann p T₂ _)
                    (trans (cong (renameᵗ (extᵗ (wkFin (≼-step p))))
                             (∀-inj (SetupL-subst s (`∀ C))))
                      (exts-wkL′ (≼-step p) q ρO C))))))
          (trans (cong (λ Y → Y ↑ cv (Em ∷ ρI₁) zero T₁ C)
                   (↓-pk (sym (mc-ext p q ρI Em refl α T C))))
            (↑-pk (cong₂ (λ T′ S → ⟪ 〖 zero , T′ ↑ S 〗 ⟫↑)
              (wkTy-s T₂) (exts-σ p q ρI Em refl C))))
      eqR : wkTm q W′ ⦂∀ substᵗ (extsᵗ (σR ρO₁)) C [ T₂′ ]
          ≡ wkTm q W′ ⦂∀ substᵗ (extsᵗ (σR (ρI ↑ᴵ e))) C [ T₂′ ]
      eqR = cong (λ B → wkTm q W′ ⦂∀ B [ T₂′ ])
              (σR-agree (≼-step p) p q {ρO} {ρI}
                (λ X → sym (sameR s X)) C)

  -- the reveal as a frame, in every future world
  contRev : (K : KitL) → ∀ k {m n} {w : World k m n}
    {ρI ρO : Interp Δ m n} {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) → ContL k w ρI B ρO B (reveal (cv ρI α T B))
  contRev K zero s sp B = tt
  contRev K (suc k) {ρI = ρI} {ρO} {i} {α} {T} s sp B =
    up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
         ℰ-cong refl (↑-pk (sym (cv-wk (leL e) (leR e) ρI α T B))) refl
           (revL K (suc k) (SetupL-wk (leL e) (leR e) s)
             (sp-wk′ K e {ρI} {ρO} {i} sp)
             B v v′ h))
    , contRev K k s (sp-down K sp) B

  contConc : (K : KitL) → ∀ k {m n} {w : World k m n}
    {ρI ρO : Interp Δ m n} {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) → ContL k w ρO B ρI B (conceal (mc ρI α T B))
  contConc K zero s sp B = tt
  contConc K (suc k) {ρI = ρI} {ρO} {i} {α} {T} s sp B =
    up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
         ℰ-cong refl (↓-pk (sym (mc-wk (leL e) (leR e) ρI α T B))) refl
           (concL K (suc k) (SetupL-wk (leL e) (leR e) s)
             (sp-wk′ K e {ρI} {ρO} {i} sp)
             B v v′ h))
    , contConc K k s (sp-down K sp) B

  revLℰ : (K : KitL) → ∀ k {m n} {w : World k m n}
    {ρI ρO : Interp Δ m n} {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) {M : Term m} {M′ : Term n}
    → ℰ k w ρI B M M′ → ℰ k w ρO B (M ↑ cv ρI α T B) M′
  revLℰ K k {ρI = ρI} {α = α} {T} s sp B h =
    ℰ-bindL k (reveal (cv ρI α T B)) h (contRev K k s sp B)

  concLℰ : (K : KitL) → ∀ k {m n} {w : World k m n}
    {ρI ρO : Interp Δ m n} {i : Fin Δ} {α : Fin m} {T : Ty m}
    → SetupL ρI ρO i α T → Sp K k w α T (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) {M : Term m} {M′ : Term n}
    → ℰ k w ρO B M M′ → ℰ k w ρI B (M ↓ mc ρI α T B) M′
  concLℰ K k {ρI = ρI} {α = α} {T} s sp B h =
    ℰ-bindL k (conceal (mc ρI α T B)) h (contConc K k s sp B)
