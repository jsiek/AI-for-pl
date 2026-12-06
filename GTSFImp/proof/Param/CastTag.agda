{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastTag (res : Resizing) where

-- File Charter:
--   * The cases `c !` and `？ c` of the parametricity cast lemma
--     (notes/parametricity.md, Section 8, step 5).
--   * At a variable ground `X` the cast is `id X` and the closings put
--     the name's injection or projection there (`Reads`, `Tag`):
--     `nameTo𝒱`, `nameFromℰ`.
--   * At a ground without variables (`ι`, `★ ⇒ ★`, `∀ ★`), either the
--     cast's other type is the ground, and the cast is its identity
--     (`self⇒`, ...), so the cast is an injection (a value, `tag𝒱⇒`, ...)
--     or a projection (`untag⇒`, ...); or it is not, and then neither
--     side's closed type is the ground (`srcNe⇒`, `tgtNe⇒`, ...: no
--     variable whose mode is not `X∼X` is read as `★`, `NoStar`), so
--     both sides take the `ground` or `expand` step and the lemma at c
--     applies.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; sym; trans)
open import Relation.Nullary using (yes; no)

open import Types
open import Primitives using (Const; constTy)
open import Consistency
open import CastTerms hiding (subst)
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (Cont; ℰ-bind)
open import proof.Param.Ren res using (𝒱-ren; mkPt)
open import proof.Param.CastVar res
open import proof.LR.Frame using (cast)
open import proof.LR.CastSubst using (≅ᶜ-⟨⟩)

open Resizing.Resizing res
open SubstEnv∼

private
  variable
    Δ Θ k m n : ℕ

------------------------------------------------------------------------
-- No variable of a mode other than X∼X is read as ★
------------------------------------------------------------------------

NoStar : (Δ ⇒ˢ Θ) → Env∼ Δ → Set
NoStar τ μ = ∀ X → μ ‼ X ≢ X∼X → τ X ≢ ★

module _ {μ : Env∼ Δ} {w : World k m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
    (r : Reads w ρ sL sR) where

  noStarL : NoStar τL μ
  noStarL X ne e
      with trans (sym e) (trans (eqL r X) (cong entryL (tlook (tags r X ne))))
  noStarL X ne e | ()

  noStarR : NoStar τR μ
  noStarR X ne e
      with trans (sym e) (trans (eqR r X) (cong entryR (tlook (tags r X ne))))
  noStarR X ne e | ()

ren★ : ∀ {π : Δ ⇒ʳ Θ} (T : Ty Δ) → renameᵗ π T ≡ ★ → T ≡ ★
ren★ ★ e = refl
ren★ (＇ X) ()
ren★ (‵ ι) ()
ren★ (A ⇒ B) ()
ren★ (`∀ A) ()

NoStar-ext : ∀ {τ : Δ ⇒ˢ Θ} {μ : Env∼ Δ} → NoStar τ μ
  → NoStar (extsᵗ τ) (extᵐ μ)
NoStar-ext ns zero ne e = ne refl
NoStar-ext {τ = τ} ns (suc X) ne e = ns X ne (ren★ (τ X) e)

NoStar-flip : ∀ {τ : Δ ⇒ˢ Θ} {μ : Env∼ Δ} → NoStar τ μ → NoStar τ (flipᵐ μ)
NoStar-flip {μ = μ} ns X ne =
  ns X (λ e → ne (trans (flipᵐ-‼ μ X) (cong flipVar∼ e)))

clash★ : ∀ {a v : Var∼} → a ≡ v → v ≢ X∼X → a ≢ X∼X
clash★ e v≢ e′ = v≢ (trans (sym e) e′)

-- a variable cast into or out of ★ has a mode other than X∼X
var★-mode : ∀ {μ : Env∼ Δ} {X} → μ ⊢ ＇ X ∼ ★ → μ ‼ X ≢ X∼X
var★-mode (_! ⦃ G∼★ = X∼★ᵍ e ⦄ (id (＇ _))) = clash★ e (λ ())
var★-mode (_! ⦃ G∼★ = X∼★ᶜ e ⦄ (id (＇ _))) = clash★ e (λ ())
var★-mode (_! ⦃ Gᵍ = ★⇒★ ⦄ c) =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-fun nonstar-⇒)
var★-mode (_! ⦃ Gᵍ = ‵ ι ⦄ c) =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-base nonstar-ι)
var★-mode (_! ⦃ Gᵍ = ∀★ ⦄ c) =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-all nonstar-∀)

★var-mode : ∀ {μ : Env∼ Δ} {X} → μ ⊢ ★ ∼ ＇ X → μ ‼ X ≢ X∼X
★var-mode (？_ ⦃ ★∼G = ★∼Xᵍ e ⦄ (id (＇ _))) = clash★ e (λ ())
★var-mode (？_ ⦃ ★∼G = ★∼Xᶜ e ⦄ (id (＇ _))) = clash★ e (λ ())
★var-mode (？_ ⦃ Gᵍ = ★⇒★ ⦄ c) =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-fun nonstar-⇒)
★var-mode (？_ ⦃ Gᵍ = ‵ ι ⦄ c) =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-base nonstar-ι)
★var-mode (？_ ⦃ Gᵍ = ∀★ ⦄ c) =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-all nonstar-∀)

-- a type cast into ★ that a closing reads as ★ is ★
star-src : ∀ {μ : Env∼ Δ} {τ : Δ ⇒ˢ Θ} {A} → μ ⊢ A ∼ ★ → NoStar τ μ
  → substᵗ τ A ≡ ★ → A ≡ ★
star-src {A = ★} c ns e = refl
star-src {A = ＇ X} c ns e = ⊥-elim (ns X (var★-mode c) e)
star-src {A = ‵ ι} c ns ()
star-src {A = A ⇒ B} c ns ()
star-src {A = `∀ A} c ns ()

star-tgt : ∀ {μ : Env∼ Δ} {τ : Δ ⇒ˢ Θ} {B} → μ ⊢ ★ ∼ B → NoStar τ μ
  → substᵗ τ B ≡ ★ → B ≡ ★
star-tgt {B = ★} c ns e = refl
star-tgt {B = ＇ X} c ns e = ⊥-elim (ns X (★var-mode c) e)
star-tgt {B = ‵ ι} c ns ()
star-tgt {B = A ⇒ B} c ns ()
star-tgt {B = `∀ A} c ns ()

nonvar★ : ∀ {σ : Δ ⇒ˢ Θ} {A} → NonVar A → substᵗ σ A ≡ ★ → A ≡ ★
nonvar★ nonvar-star e = refl
nonvar★ nonvar-base ()
nonvar★ nonvar-fun ()
nonvar★ nonvar-all ()

------------------------------------------------------------------------
-- Casts at a ground without variables
------------------------------------------------------------------------

idStar : ∀ {μ : Env∼ Δ} (c : μ ⊢ ★ ∼ ★) → c ≡ id ★
idStar (id ★) = refl
idStar (_! c ⦃ Ans = () ⦄)
idStar (？_ c ⦃ Bns = () ⦄)

selfι : ∀ {μ : Env∼ Δ} {ι} (c : μ ⊢ ‵ ι ∼ ‵ ι) → c ≡ id (‵ ι)
selfι (id (‵ ι)) = refl

self⇒ : ∀ {μ : Env∼ Δ} (c : μ ⊢ ★ ⇒ ★ ∼ ★ ⇒ ★) → c ≡ id ★ ↦ id ★
self⇒ (c ↦ d) with idStar c | idStar d
self⇒ (c ↦ d) | refl | refl = refl

self∀ : ∀ {μ : Env∼ Δ} (c : μ ⊢ `∀ ★ ∼ `∀ ★) → c ≡ ∀ᶜ (id ★)
self∀ (∀ᶜ c) with idStar c
self∀ (∀ᶜ c) | refl = refl
self∀ (inst_ ⦃ z∈A = () ⦄ c ne)
self∀ (gen_ ⦃ z∈B = () ⦄ c ne)

module _ {μ : Env∼ Δ} {τ : Δ ⇒ˢ Θ} (ns : NoStar τ μ) where

  srcNeι : ∀ {A ι} → (c : μ ⊢ A ∼ ‵ ι) → A ≢ ‵ ι → NonStar A
    → substᵗ τ A ≢ ‵ ι
  srcNeι (id (‵ ι)) ne a = λ _ → ne refl
  srcNeι (？ c) ne ()
  srcNeι (inst_ c ne′) ne a = λ ()

  srcNe⇒ : ∀ {A} → (c : μ ⊢ A ∼ ★ ⇒ ★) → A ≢ ★ ⇒ ★ → NonStar A
    → substᵗ τ A ≢ ★ ⇒ ★
  srcNe⇒ (c ↦ d) ne a e
      with star-tgt c (NoStar-flip {τ = τ} {μ = μ} ns) (cong dom e)
    | star-src d ns (cong cod e)
    where
    dom cod : Ty Θ → Ty Θ
    dom (A ⇒ B) = A
    dom T = T
    cod (A ⇒ B) = B
    cod T = T
  srcNe⇒ (c ↦ d) ne a e | refl | refl = ne refl
  srcNe⇒ (？ c) ne ()
  srcNe⇒ (inst_ c ne′) ne a = λ ()

  srcNe∀ : ∀ {A} → (c : μ ⊢ A ∼ `∀ ★) → A ≢ `∀ ★ → NonStar A
    → substᵗ τ A ≢ `∀ ★
  srcNe∀ (∀ᶜ c) ne a e
      with star-src c (NoStar-ext {τ = τ} {μ = μ} ns) (cong body e)
    where
    body : Ty Θ → Ty (suc Θ)
    body (`∀ A) = A
    body T = ★
  srcNe∀ (∀ᶜ c) ne a e | refl = ne refl
  srcNe∀ (？ c) ne ()
  srcNe∀ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c ne′) ne a e
      with nonvar★ {σ = extsᵗ τ} Anv (cong body e)
    where
    body : Ty Θ → Ty (suc Θ)
    body (`∀ A) = A
    body T = ★
  srcNe∀ (inst_ ⦃ Anv ⦄ ⦃ () ⦄ c ne′) ne a e | refl
  srcNe∀ bot-elim ne a = λ ()

  tgtNeι : ∀ {B ι} → (c : μ ⊢ ‵ ι ∼ B) → ‵ ι ≢ B → NonStar B
    → ‵ ι ≢ substᵗ τ B
  tgtNeι (id (‵ ι)) ne b = λ _ → ne refl
  tgtNeι (c !) ne ()
  tgtNeι (gen_ c ne′) ne b = λ ()

  tgtNe⇒ : ∀ {B} → (c : μ ⊢ ★ ⇒ ★ ∼ B) → ★ ⇒ ★ ≢ B → NonStar B
    → ★ ⇒ ★ ≢ substᵗ τ B
  tgtNe⇒ (c ↦ d) ne b e
      with star-src c (NoStar-flip {τ = τ} {μ = μ} ns)
        (sym (cong dom e))
    | star-tgt d ns (sym (cong cod e))
    where
    dom cod : Ty Θ → Ty Θ
    dom (A ⇒ B) = A
    dom T = T
    cod (A ⇒ B) = B
    cod T = T
  tgtNe⇒ (c ↦ d) ne b e | refl | refl = ne refl
  tgtNe⇒ (c !) ne ()
  tgtNe⇒ (gen_ c ne′) ne b = λ ()

  tgtNe∀ : ∀ {B} → (c : μ ⊢ `∀ ★ ∼ B) → `∀ ★ ≢ B → NonStar B
    → `∀ ★ ≢ substᵗ τ B
  tgtNe∀ (∀ᶜ c) ne b e
      with star-tgt c (NoStar-ext {τ = τ} {μ = μ} ns) (sym (cong body e))
    where
    body : Ty Θ → Ty (suc Θ)
    body (`∀ A) = A
    body T = ★
  tgtNe∀ (∀ᶜ c) ne b e | refl = ne refl
  tgtNe∀ (c !) ne ()
  tgtNe∀ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c ne′) ne b e
      with nonvar★ {σ = extsᵗ τ} Bnv (sym (cong body e))
    where
    body : Ty Θ → Ty (suc Θ)
    body (`∀ A) = A
    body T = ★
  tgtNe∀ (gen_ ⦃ Bnv ⦄ ⦃ () ⦄ c ne′) ne b e | refl
  tgtNe∀ bot-intro ne b = λ ()

------------------------------------------------------------------------
-- Injections and projections at a ground without variables
------------------------------------------------------------------------

-- 𝒱 at a closed type does not read the interpretation
closed : ∀ k {w : World k m n} {ρ : Interp Δ m n} (A : Ty 0) {V V′}
  → 𝒱 k w ρ (renameᵗ (λ ()) A) V V′ → 𝒱 k w ∅ᴵ A V V′
closed k A h = snd (𝒱-ren k (λ ()) (mkPt (λ ())) A) h

open-closed : ∀ k {w : World k m n} {ρ : Interp Δ m n} (A : Ty 0) {V V′}
  → 𝒱 k w ∅ᴵ A V V′ → 𝒱 k w ρ (renameᵗ (λ ()) A) V V′
open-closed k A h = fst (𝒱-ren k (λ ()) (mkPt (λ ())) A) h

𝒱-$ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {ι} {κ : Const}
  → constTy {0} κ ≐ ‵ ι → 𝒱 k w ρ (‵ ι) ($ κ) ($ κ)
𝒱-$ zero t = tt
𝒱-$ (suc k) {κ = κ} t = 𝒱-$ k t , (κ , (refl , (refl , t)))

-- the injection at ι, ★ ⇒ ★, ∀ ★
tagι : ∀ {μ : Env∼ m} {ι} → μ ⊢ ‵ ι ∼ ★
tagι {ι = ι} = _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (id (‵ ι)) ⦃ Ans = nonstar-ι ⦄

tag⇒ : ∀ {μ : Env∼ m} → μ ⊢ ★ ⇒ ★ ∼ ★
tag⇒ = _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★) ⦃ Ans = nonstar-⇒ ⦄

tag∀ : ∀ {μ : Env∼ m} → μ ⊢ `∀ ★ ∼ ★
tag∀ = _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★)) ⦃ Ans = nonstar-∀ ⦄

tag𝒱ι : ∀ k {w : World k m n} {ρ : Interp Δ m n} {ι} {μL μR} {V V′}
  → 𝒱 k w ρ (‵ ι) V V′
  → 𝒱 k w ρ ★ (V ⟨ tagι {μ = μL} {ι = ι} ⟩) (V′ ⟨ tagι {μ = μR} {ι = ι} ⟩)
tag𝒱ι zero h = tt
tag𝒱ι (suc k) {ι = ι} (h₀ , (κ , (refl , (refl , t)))) =
  tag𝒱ι k h₀
  , (inj-view (‵ ι) ι∼★ nonstar-ι ($ κ) refl
    , (inj-view (‵ ι) ι∼★ nonstar-ι ($ κ) refl
      , (refl , (κ , (refl , (refl , t))))))

tag𝒱⇒ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR} {V V′}
  → 𝒱 k w ρ (★ ⇒ ★) V V′
  → 𝒱 k w ρ ★ (V ⟨ tag⇒ {μ = μL} ⟩) (V′ ⟨ tag⇒ {μ = μR} ⟩)
tag𝒱⇒ zero h = tt
tag𝒱⇒ (suc k) {V = V} {V′} (h₀ , hf) =
  tag𝒱⇒ k h₀
  , (inj-view ★⇒★ ⇒∼★ nonstar-⇒ V refl
    , (inj-view ★⇒★ ⇒∼★ nonstar-⇒ V′ refl , closed k (★ ⇒ ★) h₀))

tag𝒱∀ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR} {V V′}
  → 𝒱 k w ρ (`∀ ★) V V′
  → 𝒱 k w ρ ★ (V ⟨ tag∀ {μ = μL} ⟩) (V′ ⟨ tag∀ {μ = μR} ⟩)
tag𝒱∀ zero h = tt
tag𝒱∀ (suc k) {V = V} {V′} (h₀ , hf) =
  tag𝒱∀ k h₀
  , (inj-view ∀★ ∀∼★ nonstar-∀ V refl
    , (inj-view ∀★ ∀∼★ nonstar-∀ V′ refl , closed k (`∀ ★) h₀))

tagContι : ∀ k {w : World k m n} {ρ : Interp Δ m n} {ι} {μL μR}
  → Cont k w ρ (‵ ι) ★ (cast (tagι {μ = μL} {ι = ι}))
      (cast (tagι {μ = μR} {ι = ι}))
tagContι zero = tt
tagContι (suc k) =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ h →
       ℰ-val (suc k) (u 《 inj ⦃ Gns = nonstar-ι ⦄ 》)
         (u′ 《 inj ⦃ Gns = nonstar-ι ⦄ 》) (tag𝒱ι (suc k) h))
  , tagContι k

tagCont⇒ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR}
  → Cont k w ρ (★ ⇒ ★) ★ (cast (tag⇒ {μ = μL})) (cast (tag⇒ {μ = μR}))
tagCont⇒ zero = tt
tagCont⇒ (suc k) =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ h →
       ℰ-val (suc k) (u 《 inj ⦃ Gns = nonstar-⇒ ⦄ 》)
         (u′ 《 inj ⦃ Gns = nonstar-⇒ ⦄ 》) (tag𝒱⇒ (suc k) h))
  , tagCont⇒ k

tagCont∀ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR}
  → Cont k w ρ (`∀ ★) ★ (cast (tag∀ {μ = μL})) (cast (tag∀ {μ = μR}))
tagCont∀ zero = tt
tagCont∀ (suc k) =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ h →
       ℰ-val (suc k) (u 《 inj ⦃ Gns = nonstar-∀ ⦄ 》)
         (u′ 《 inj ⦃ Gns = nonstar-∀ ⦄ 》) (tag𝒱∀ (suc k) h))
  , tagCont∀ k

-- the grounds of two related injections agree
data SameG {m n} : ∀ {G : Ty m} {G′ : Ty n} → Ground G → Ground G′
    → Set where
  sι : ∀ {ι ι′} → SameG (‵ ι) (‵ ι′)
  s⇒ : SameG ★⇒★ ★⇒★
  s∀ : SameG ∀★ ∀★
  s＇ : ∀ {b b′} → SameG (＇ b) (＇ b′)

sameG : ∀ {k} {w : World (suc k) m n} {G : Ty m} {G′ : Ty n}
  (g : Ground G) (g′ : Ground G′) {W W′}
  → payload k w g g′ W W′ → SameG g g′
sameG (‵ ι) (‵ ι′) p = sι
sameG (‵ ι) ★⇒★ p = ⊥ₚ-elim p
sameG (‵ ι) ∀★ p = ⊥ₚ-elim p
sameG (‵ ι) (＇ b′) p = ⊥ₚ-elim p
sameG ★⇒★ (‵ ι′) p = ⊥ₚ-elim p
sameG ★⇒★ ★⇒★ p = s⇒
sameG ★⇒★ ∀★ p = ⊥ₚ-elim p
sameG ★⇒★ (＇ b′) p = ⊥ₚ-elim p
sameG ∀★ (‵ ι′) p = ⊥ₚ-elim p
sameG ∀★ ★⇒★ p = ⊥ₚ-elim p
sameG ∀★ ∀★ p = s∀
sameG ∀★ (＇ b′) p = ⊥ₚ-elim p
sameG (＇ b) (‵ ι′) p = ⊥ₚ-elim p
sameG (＇ b) ★⇒★ p = ⊥ₚ-elim p
sameG (＇ b) ∀★ p = ⊥ₚ-elim p
sameG (＇ b) (＇ b′) p = s＇

-- the projections at ι, ★ ⇒ ★, ∀ ★
prjι : ∀ {μ : Env∼ m} {ι} → μ ⊢ ★ ∼ ‵ ι
prjι {ι = ι} = ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (id (‵ ι)) ⦃ Bns = nonstar-ι ⦄

prj⇒ : ∀ {μ : Env∼ m} → μ ⊢ ★ ∼ ★ ⇒ ★
prj⇒ = ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (id ★ ↦ id ★) ⦃ Bns = nonstar-⇒ ⦄

prj∀ : ∀ {μ : Env∼ m} → μ ⊢ ★ ∼ `∀ ★
prj∀ = ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (∀ᶜ (id ★)) ⦃ Bns = nonstar-∀ ⦄

-- both sides untag
untagBoth : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A}
  {G : Ty m} {G′ : Ty n} ⦃ Gᵍ : Ground G ⦄ ⦃ Gᵍ′ : Ground G′ ⦄
  {μ ν : Env∼ m} {μ′ ν′ : Env∼ n}
  (gi : μ ⊢ G ∼★) (g : ν ⊢★∼ G) (gi′ : μ′ ⊢ G′ ∼★) (g′ : ν′ ⊢★∼ G′)
  ⦃ Gns : NonStar G ⦄ ⦃ Gns′ : NonStar G′ ⦄
  {W : Term m} {W′ : Term n} → Value W → Value W′
  → 𝒱 k ⌊ w ⌋ ρ A W W′
  → ℰ (suc k) w ρ A
      (W ⟨ _! ⦃ G∼★ = gi ⦄ (idᵍ Gᵍ) ⟩ ⟨ ？_ ⦃ ★∼G = g ⦄ (idᵍ Gᵍ) ⟩)
      (W′ ⟨ _! ⦃ G∼★ = gi′ ⦄ (idᵍ Gᵍ′) ⟩ ⟨ ？_ ⦃ ★∼G = g′ ⦄ (idᵍ Gᵍ′) ⟩)
untagBoth k {ρ = ρ} gi g gi′ g′ v v′ h =
  ℰ-antiL k (pure-step (tag-untag ⦃ G∼★ = gi ⦄ ⦃ ★∼G = g ⦄ v))
    (ℰ-antiR k ⊒-refl
      (↠-step (pure-step (tag-untag ⦃ G∼★ = gi′ ⦄ ⦃ ★∼G = g′ ⦄ v′)) ↠-refl)
      (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl (ℰ-val k v v′ h)))

untag⇒ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR} {V V′}
  → Value V → Value V′ → 𝒱 k w ρ ★ V V′
  → ℰ k w ρ (★ ⇒ ★) (V ⟨ prj⇒ {μ = μL} ⟩) (V′ ⟨ prj⇒ {μ = μR} ⟩)
untag⇒ zero v v′ h = tt
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view Gi gi a W refl , (inj-view Gi′ gi′ a′ W′ refl , p)))
    with sameG Gi Gi′ p
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ★⇒★ gi nonstar-⇒ W refl
      , (inj-view ★⇒★ gi′ nonstar-⇒ W′ refl , p)))
    | s⇒ = untagBoth k gi ★∼⇒ gi′ ★∼⇒ v v′ (open-closed k (★ ⇒ ★) p)
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι) gi nonstar-ι W refl
      , (inj-view (‵ ι′) gi′ nonstar-ι W′ refl , p)))
    | sι = bad k gi ★∼⇒ gi′ ★∼⇒ v v′ (λ ()) (λ ())
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ∀★ gi nonstar-∀ W refl
      , (inj-view ∀★ gi′ nonstar-∀ W′ refl , p)))
    | s∀ = bad k gi ★∼⇒ gi′ ★∼⇒ v v′ (λ ()) (λ ())
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ = bad k gi ★∼⇒ gi′ ★∼⇒ v v′ (λ ()) (λ ())

untag∀ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR} {V V′}
  → Value V → Value V′ → 𝒱 k w ρ ★ V V′
  → ℰ k w ρ (`∀ ★) (V ⟨ prj∀ {μ = μL} ⟩) (V′ ⟨ prj∀ {μ = μR} ⟩)
untag∀ zero v v′ h = tt
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view Gi gi a W refl , (inj-view Gi′ gi′ a′ W′ refl , p)))
    with sameG Gi Gi′ p
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ∀★ gi nonstar-∀ W refl
      , (inj-view ∀★ gi′ nonstar-∀ W′ refl , p)))
    | s∀ = untagBoth k gi ★∼∀ gi′ ★∼∀ v v′ (open-closed k (`∀ ★) p)
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι) gi nonstar-ι W refl
      , (inj-view (‵ ι′) gi′ nonstar-ι W′ refl , p)))
    | sι = bad k gi ★∼∀ gi′ ★∼∀ v v′ (λ ()) (λ ())
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ★⇒★ gi nonstar-⇒ W refl
      , (inj-view ★⇒★ gi′ nonstar-⇒ W′ refl , p)))
    | s⇒ = bad k gi ★∼∀ gi′ ★∼∀ v v′ (λ ()) (λ ())
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ = bad k gi ★∼∀ gi′ ★∼∀ v v′ (λ ()) (λ ())

untagι : ∀ k {w : World k m n} {ρ : Interp Δ m n} {ι} {μL μR} {V V′}
  → Value V → Value V′ → 𝒱 k w ρ ★ V V′
  → ℰ k w ρ (‵ ι) (V ⟨ prjι {μ = μL} {ι = ι} ⟩) (V′ ⟨ prjι {μ = μR} {ι = ι} ⟩)
untagι zero v v′ h = tt
untagι (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view Gi gi a W refl , (inj-view Gi′ gi′ a′ W′ refl , p)))
    with sameG Gi Gi′ p
untagι (suc k) {ι = ι} (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι₁) gi nonstar-ι W refl
      , (inj-view (‵ ι₁′) gi′ nonstar-ι W′ refl
        , (refl , (κ , (refl , (refl , t)))))))
    | sι with ι₁ ≟Base ι
untagι (suc k) {ι = ι} (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι₁) gi nonstar-ι W refl
      , (inj-view (‵ ι₁′) gi′ nonstar-ι W′ refl
        , (refl , (κ , (refl , (refl , t)))))))
    | sι | yes refl = untagBoth k gi ★∼ι gi′ ★∼ι v v′ (𝒱-$ k t)
untagι (suc k) {ι = ι} (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι₁) gi nonstar-ι W refl
      , (inj-view (‵ ι₁′) gi′ nonstar-ι W′ refl
        , (refl , (κ , (refl , (refl , t)))))))
    | sι | no ne =
  bad k gi ★∼ι gi′ ★∼ι v v′ (λ { refl → ne refl }) (λ { refl → ne refl })
untagι (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ★⇒★ gi nonstar-⇒ W refl
      , (inj-view ★⇒★ gi′ nonstar-⇒ W′ refl , p)))
    | s⇒ = bad k gi ★∼ι gi′ ★∼ι v v′ (λ ()) (λ ())
untagι (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ∀★ gi nonstar-∀ W refl
      , (inj-view ∀★ gi′ nonstar-∀ W′ refl , p)))
    | s∀ = bad k gi ★∼ι gi′ ★∼ι v v′ (λ ()) (λ ())
untagι (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ = bad k gi ★∼ι gi′ ★∼ι v v′ (λ ()) (λ ())
