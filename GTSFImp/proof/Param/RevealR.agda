{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.RevealR (res : Resizing) where

-- File Charter:
--   * The one-sided right reveal and conceal lemmas of the
--     parametricity relation (notes/parametricity.md, Section 6), the
--     mirror image of `proof.Param.Reveal`: ρI reads position i on the
--     right as the name α′, ρO as its representation type T′
--     (`SetupR`), and the kit `KitR` says how the relation at i reads
--     right sealed values.
--   * `revR`: if V and V′ are related by ρI at B, then V and
--     `V′ ↑ 〖 α′ , T′ ↑ σR ρI B 〗` are related by ρO.  `concR`: if W and
--     W′ are related by ρO, then W and `W′ ↓ makeConceal α′ T′ (σR ρI B)`
--     are related by ρI.  `revRℰ`, `concRℰ`: the same for expressions.
--   * Right steps are free, so the kit unseals and seals at the same
--     stage, and the induction is on the stage, then the type, with no
--     stage lost at `⇒` or `∀`.  At `∀` the right allocates β′, the
--     value's `∀` clause is used at β′ with `SealedR`, and the lemma is
--     applied at i + 1 with the kit, then at 0 with `kitSR`.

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
open import proof.Param.RevealKit res using (VarRel; toVar; fromVar;
  VarRel-wrapR; ≡→≐)
open import proof.Param.Reveal res using (∀-inj; bind-ann; reveal-∀-step;
  conceal-∀-step; sealed-value; 𝒱-lookup; 𝒱-base; 𝒱-★)
open import proof.LR.ConvSyntax using (⟪_⟫↑; ⟪_⟫↓; ↑-pk; ↓-pk;
  〖〗-rename; makeConceal-rename; 〖〗-self; makeConceal-self;
  ext-injective)
open import proof.LR.Frame using (Frame; plug; reveal; conceal; app₂)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ n″ n₀ : ℕ

------------------------------------------------------------------------
-- The shape of a right reveal
------------------------------------------------------------------------

record SetupR (ρI ρO : Interp Δ m n) (i : Fin Δ) (α′ : Fin n) (T′ : Ty n)
    : Set₁ where
  field
    atI : σR ρI i ≡ ＇ α′
    atO : σR ρO i ≡ T′
    sameL : ∀ X → σL ρI X ≡ σL ρO X
    other : ∀ X → X ≢ i → lookup ρI X ≡ lookup ρO X
    freshT : α′ ∉ᵗ T′
    fresh : ∀ X → X ≢ i → α′ ∉ᵗ σR ρI X

open SetupR public

SetupR-wk : (p : m ≼ m′) (q : n ≼ n′) {ρI ρO : Interp Δ m n} {i : Fin Δ}
  {α′ : Fin n} {T′ : Ty n} → SetupR ρI ρO i α′ T′
  → SetupR (wkᴵ p q ρI) (wkᴵ p q ρO) i (wkFin q α′) (wkTy q T′)
SetupR-wk p q {ρI} {ρO} {i} {α′} {T′} s = record
  { atI = trans (σR-wk p q ρI i) (cong (wkTy q) (atI s))
  ; atO = trans (σR-wk p q ρO i) (cong (wkTy q) (atO s))
  ; sameL = λ X → trans (σL-wk p q ρI X)
      (trans (cong (wkTy p) (sameL s X)) (sym (σL-wk p q ρO X)))
  ; other = λ X ne → lookup-wk p q {ρI} {ρO} X (other s X ne)
  ; freshT = rename-∉ (wkFin q) (wkFin-inj q) (freshT s)
  ; fresh = λ X ne → subst (wkFin q α′ ∉ᵗ_) (sym (σR-wk p q ρI X))
      (rename-∉ (wkFin q) (wkFin-inj q) (fresh s X ne))
  }

SetupR-subst : {ρI ρO : Interp Δ m n} {i : Fin Δ} {α′ : Fin n}
  {T′ : Ty n} → SetupR ρI ρO i α′ T′
  → ∀ B → replaceTy α′ T′ (substᵗ (σR ρI) B) ≡ substᵗ (σR ρO) B
SetupR-subst {ρI = ρI} {ρO} {i} s =
  replace-subst (σR ρI) (σR ρO) i (atI s) (atO s)
    (λ X ne → cong entryR (other s X ne)) (fresh s)

SetupR-cons : ∀ {ρI ρO : Interp Δ m n} {i α′ T′}
  → SetupR ρI ρO i α′ T′ → (E : Entry m n) → α′ ∉ᵗ entryR E
  → SetupR (E ∷ ρI) (E ∷ ρO) (suc i) α′ T′
SetupR-cons s E f = record
  { atI = atI s
  ; atO = atO s
  ; sameL = sL
  ; other = oth
  ; freshT = freshT s
  ; fresh = fr
  }
  where
  sL : ∀ X → σL (E ∷ _) X ≡ σL (E ∷ _) X
  sL zero = refl
  sL (suc X) = sameL s X
  oth : ∀ X → X ≢ suc _ → lookup (E ∷ _) X ≡ lookup (E ∷ _) X
  oth zero ne = refl
  oth (suc X) ne = other s X (λ eq → ne (cong suc eq))
  fr : ∀ X → X ≢ suc _ → _ ∉ᵗ σR (E ∷ _) X
  fr zero ne = f
  fr (suc X) ne = fresh s X (λ eq → ne (cong suc eq))

SetupR-new : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  (EI EO : Entry m′ (suc n′)) → entryR EI ≡ ＇ zero
  → entryL EI ≡ entryL EO → zero ∉ᵗ entryR EO
  → SetupR (EI ∷ wkᴵ p (≼-step q) ρ) (EO ∷ wkᴵ p (≼-step q) ρ) zero zero
      (entryR EO)
SetupR-new p q ρ EI EO eI eL f = record
  { atI = eI
  ; atO = refl
  ; sameL = sL
  ; other = oth
  ; freshT = f
  ; fresh = fr
  }
  where
  sL : ∀ X → σL (EI ∷ wkᴵ p (≼-step q) ρ) X ≡ σL (EO ∷ wkᴵ p (≼-step q) ρ) X
  sL zero = eL
  sL (suc X) = refl
  oth : ∀ X → X ≢ zero
    → lookup (EI ∷ wkᴵ p (≼-step q) ρ) X ≡ lookup (EO ∷ wkᴵ p (≼-step q) ρ) X
  oth zero ne = ⊥-elim (ne refl)
  oth (suc X) ne = refl
  fr : ∀ X → X ≢ zero → zero ∉ᵗ σR (EI ∷ wkᴵ p (≼-step q) ρ) X
  fr zero ne = ⊥-elim (ne refl)
  fr (suc X) ne =
    subst (zero ∉ᵗ_) (sym (σR-wk p (≼-step q) ρ X)) (∉-step q (σR ρ X))

------------------------------------------------------------------------
-- The kit
------------------------------------------------------------------------

record KitR : Set₂ where
  field
    Sp : ∀ k {m n} → World k m n → Fin n → Ty n → Entry m n → Entry m n
      → Set₁
    sp-down : ∀ {k m n} {w : World (suc k) m n} {α′ T′ EI EO}
      → Sp (suc k) w α′ T′ EI EO → Sp k ⌊ w ⌋ α′ T′ EI EO
    sp-wk : ∀ {k m n m′ n′} {w : World k m n} {w′ : World k m′ n′}
      (e : w′ ⊒ w) {α′ T′ EI EO}
      → Sp k w α′ T′ EI EO
      → Sp k w′ (wkFin (leR e) α′) (wkTy (leR e) T′)
          (wkEntry (leL e) (leR e) EI) (wkEntry (leL e) (leR e) EO)
    sp-unseal : ∀ {k m n} {w : World (suc k) m n} {α′ T′ EI EO V V′}
      → Sp (suc k) w α′ T′ EI EO → var k w EI V V′
      → ∃ₚ[ U′ ∈ Term n ] (V′ ≐ U′ ↓ seal α′ T′ ∧ var k w EO V U′)
    sp-seal : ∀ {k m n} {w : World (suc k) m n} {α′ T′ EI EO W W′}
      → Sp (suc k) w α′ T′ EI EO → var k w EO W W′
      → var k w EI W (W′ ↓ seal α′ T′)

open KitR public

module _ (K : KitR) where

  unsealVR : ∀ k {w : World (suc k) m n} {α′ T′ EI EO V V′}
    → Sp K (suc k) w α′ T′ EI EO → VarRel (suc k) w EI V V′
    → ∃ₚ[ U′ ∈ Term n ] (V′ ≐ U′ ↓ seal α′ T′
        ∧ VarRel (suc k) w EO V U′)
  unsealVR zero sp (h₀ , h) with sp-unseal K sp h
  unsealVR zero sp (h₀ , h) | U′ , (eq , t) = U′ , (eq , (tt , t))
  unsealVR (suc k) sp (h₀ , h) with sp-unseal K sp h
                                  | unsealVR k (sp-down K sp) h₀
  unsealVR (suc k) sp (h₀ , h) | U′ , (refl , t) | U₁′ , (refl , l) =
    U′ , (refl , (l , t))

  sealVR : ∀ k {w : World k m n} {α′ T′ EI EO W W′}
    → Sp K k w α′ T′ EI EO → VarRel k w EO W W′
    → VarRel k w EI W (W′ ↓ seal α′ T′)
  sealVR zero sp h = tt
  sealVR (suc k) sp (h₀ , h) = sealVR k (sp-down K sp) h₀ , sp-seal K sp h

------------------------------------------------------------------------
-- A name of the right side alone
------------------------------------------------------------------------

-- sealed at the right name of level ℓ′, at the type T₀′ weakened;
-- payloads related at the same stage
SealedR : ℕ → Ty n₀ → SemRel → SemRel
SealedR ℓ′ T₀′ R zero w S A′ V V′ = ⊤ₚ
SealedR {n₀} ℓ′ T₀′ R (suc k) {m} {n} w S A′ V V′ =
  ∃ₚ[ β′ ∈ Fin n ] ∃ₚ[ q ∈ n₀ ≼ n ] ∃ₚ[ U′ ∈ Term n ]
    (lvl n β′ ≐ ℓ′ ∧ A′ ≐ ＇ β′ ∧ V′ ≐ U′ ↓ seal β′ (wkTy q T₀′)
     ∧ Close S (wkTy q T₀′) (R (suc k) w S (wkTy q T₀′)) V U′)

Close-ty : ∀ {P : Ty n → Term m → Term n → Prop} {S : Ty m} {T T₁ : Ty n}
  {V U}
  → T ≡ T₁ → Close S T (P T) V U → Close S T₁ (P T₁) V U
Close-ty refl h = h

SealedR-kripke : ∀ ℓ′ (T₀′ : Ty n₀) {R : SemRel} → Kripke R
  → Kripke (SealedR ℓ′ T₀′ R)
SealedR-kripke ℓ′ T₀′ κ zero e h = tt
SealedR-kripke ℓ′ T₀′ {R} κ (suc k) {w′ = w′} e
    (β′ , (q , (U′ , (l , (refl , (refl , t)))))) =
  wkFin (leR e) β′ , (≼-trans q (leR e) , (wkTm (leR e) U′ ,
    (≡-≐ (lvl-wk (leR e) β′) l , (refl ,
      (≡→≐ (cong (λ X → wkTm (leR e) U′ ↓ seal (wkFin (leR e) β′) X)
        (wkTy-trans q (leR e) T₀′)) ,
       Close-ty {P = λ X → R (suc k) w′ _ X} (wkTy-trans q (leR e) T₀′)
         (Close-wk e κ t))))))

record SpSR (k : ℕ) {m n : ℕ} (w : World k m n) (β′ : Fin n) (T′ : Ty n)
    (EI EO : Entry m n) : Set₁ where
  constructor spsr
  field
    {n₀′} : ℕ
    T₀′ : Ty n₀′
    q : n₀′ ≼ n
    R : SemRel
    κR : Kripke R
    S : Ty m
    eqT : T′ ≡ wkTy q T₀′
    eqI : EI ≡ sem S (＇ β′) (SealedR (lvl n β′) T₀′ R)
                (SealedR-kripke (lvl n β′) T₀′ κR)
    eqO : EO ≡ sem S T′ R κR

unsealSR : ∀ {k} {w : World (suc k) m n} {β′ : Fin n} (T₀′ : Ty n₀)
  (q : n₀ ≼ n) {R : SemRel} {S : Ty m} {V V′}
  → Close S (＇ β′) (SealedR (lvl n β′) T₀′ R (suc k) w S (＇ β′)) V V′
  → ∃ₚ[ U′ ∈ Term n ] (V′ ≐ U′ ↓ seal β′ (wkTy q T₀′)
      ∧ Close S (wkTy q T₀′) (R (suc k) w S (wkTy q T₀′)) V U′)
unsealSR T₀′ q (base (β′ , (q₁ , (U′ , (l , (refl , (refl , t)))))))
  with ≼-unique q₁ q
unsealSR T₀′ q (base (β′ , (q₁ , (U′ , (l , (refl , (refl , t)))))))
  | refl = U′ , (refl , t)
unsealSR {k = k} {w = w} T₀′ q {R = R} (wrapL st h)
  with unsealSR {k = k} {w = w} T₀′ q {R = R} h
unsealSR {k = k} {w = w} T₀′ q {R = R} (wrapL st h) | U′ , (eq , t) =
  U′ , (eq , wrapL st t)
unsealSR T₀′ q (wrapR (id-↦ () rc rd) h)
unsealSR T₀′ q (wrapR (id-∀ () rc) h)
unsealSR T₀′ q (wrapR (id-↦↑ () c d) h)
unsealSR T₀′ q (wrapR (id-∀↑ () c) h)
unsealSR T₀′ q (wrapR (id-↦↓ () c d) h)
unsealSR T₀′ q (wrapR (id-∀↓ () c) h)

kitSR : KitR
kitSR = record
  { Sp = SpSR
  ; sp-down = λ s → spsr (SpSR.T₀′ s) (SpSR.q s) (SpSR.R s) (SpSR.κR s)
      (SpSR.S s) (SpSR.eqT s) (SpSR.eqI s) (SpSR.eqO s)
  ; sp-wk = wk
  ; sp-unseal = unsealK
  ; sp-seal = sealS
  }
  where
  wk : ∀ {k m n m′ n′} {w : World k m n} {w′ : World k m′ n′}
    (e : w′ ⊒ w) {α′ T′ EI EO}
    → SpSR k w α′ T′ EI EO
    → SpSR k w′ (wkFin (leR e) α′) (wkTy (leR e) T′)
        (wkEntry (leL e) (leR e) EI) (wkEntry (leL e) (leR e) EO)
  wk e {α′} (spsr T₀′ q R κR S refl refl refl) =
    spsr T₀′ (≼-trans q (leR e)) R κR (wkTy (leL e) S)
      (wkTy-trans q (leR e) T₀′)
      (cong (λ ℓ → sem (wkTy (leL e) S) (＇ wkFin (leR e) α′)
                     (SealedR ℓ T₀′ R) (SealedR-kripke ℓ T₀′ κR))
        (sym (lvl-wk (leR e) α′)))
      refl

  unsealK : ∀ {k m n} {w : World (suc k) m n} {α′ T′ EI EO V V′}
    → SpSR (suc k) w α′ T′ EI EO → var k w EI V V′
    → ∃ₚ[ U′ ∈ Term n ] (V′ ≐ U′ ↓ seal α′ T′ ∧ var k w EO V U′)
  unsealK {k = k} {w = w} (spsr T₀′ q R κR S refl refl refl) h =
    unsealSR {k = k} {w = w} T₀′ q {R = R} h

  sealS : ∀ {k m n} {w : World (suc k) m n} {α′ T′ EI EO W W′}
    → SpSR (suc k) w α′ T′ EI EO → var k w EO W W′
    → var k w EI W (W′ ↓ seal α′ T′)
  sealS {α′ = α′} {W′ = W′} (spsr T₀′ q R κR S refl refl refl) h =
    base (α′ , (q , (W′ , (refl , (refl , (refl , h))))))

------------------------------------------------------------------------
-- Conversions and helpers
------------------------------------------------------------------------

cvR : (ρ : Interp Δ m n) (α′ : Fin n) (T′ : Ty n) (B : Ty Δ)
  → Conv↑ n (substᵗ (σR ρ) B) (replaceTy α′ T′ (substᵗ (σR ρ) B))
cvR ρ α′ T′ B = 〖 α′ , T′ ↑ substᵗ (σR ρ) B 〗

mcR : (ρ : Interp Δ m n) (α′ : Fin n) (T′ : Ty n) (B : Ty Δ)
  → Conv↓ n (replaceTy α′ T′ (substᵗ (σR ρ) B)) (substᵗ (σR ρ) B)
mcR ρ α′ T′ B = makeConceal α′ T′ (substᵗ (σR ρ) B)

cvR-wk : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (α′ : Fin n)
  (T′ : Ty n) (B : Ty Δ)
  → ⟪ rename↑ (wkFin q) (cvR ρ α′ T′ B) ⟫↑
    ≡ ⟪ cvR (wkᴵ p q ρ) (wkFin q α′) (wkTy q T′) B ⟫↑
cvR-wk p q ρ α′ T′ B =
  trans (〖〗-rename (wkFin q) (wkFin-inj q) α′ T′ (substᵗ (σR ρ) B))
    (cong (λ S → ⟪ 〖 wkFin q α′ , wkTy q T′ ↑ S 〗 ⟫↑)
      (sym (subst-wkR p q ρ B)))

mcR-wk : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (α′ : Fin n)
  (T′ : Ty n) (B : Ty Δ)
  → ⟪ rename↓ (wkFin q) (mcR ρ α′ T′ B) ⟫↓
    ≡ ⟪ mcR (wkᴵ p q ρ) (wkFin q α′) (wkTy q T′) B ⟫↓
mcR-wk p q ρ α′ T′ B =
  trans (makeConceal-rename (wkFin q) (wkFin-inj q) α′ T′
          (substᵗ (σR ρ) B))
    (cong (λ S → ⟪ makeConceal (wkFin q α′) (wkTy q T′) S ⟫↓)
      (sym (subst-wkR p q ρ B)))

exts-σR : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  (E : Entry m′ (suc n′)) → entryR E ≡ ＇ zero → (C : Ty (suc Δ))
  → substᵗ (σR (E ∷ wkᴵ p (≼-step q) ρ)) C
    ≡ substᵗ (extsᵗ (σR (wkᴵ p q ρ))) C
exts-σR p q ρ E eE C = substᵗ-cong C pt
  where
  pt : ∀ X → σR (E ∷ wkᴵ p (≼-step q) ρ) X ≡ extsᵗ (σR (wkᴵ p q ρ)) X
  pt zero = eE
  pt (suc X) =
    trans (σR-wk p (≼-step q) ρ X)
      (trans (wkTy-step q (σR ρ X)) (cong ⇑ᵗ (sym (σR-wk p q ρ X))))

exts-wkR′ : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (C : Ty (suc Δ))
  → renameᵗ (extᵗ (wkFin q)) (substᵗ (extsᵗ (σR ρ)) C)
    ≡ substᵗ (extsᵗ (σR (wkᴵ p q ρ))) C
exts-wkR′ p q ρ C =
  trans (renameᵗ-subst (extᵗ (wkFin q)) (extsᵗ (σR ρ)) C)
    (substᵗ-cong C pt)
  where
  pt : ∀ X → renameᵗ (extᵗ (wkFin q)) (extsᵗ (σR ρ) X)
    ≡ extsᵗ (σR (wkᴵ p q ρ)) X
  pt zero = refl
  pt (suc X) =
    trans (renameᵗ-shift (wkFin q) (σR ρ X))
      (cong ⇑ᵗ (sym (σR-wk p q ρ X)))

cvR-ext : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  (E : Entry m′ (suc n′)) → entryR E ≡ ＇ zero → ∀ α′ T′ (C : Ty (suc Δ))
  → ⟪ rename↑ (extᵗ (wkFin q))
        〖 suc α′ , ⇑ᵗ T′ ↑ substᵗ (extsᵗ (σR ρ)) C 〗 ⟫↑
    ≡ ⟪ cvR (E ∷ wkᴵ p (≼-step q) ρ) (suc (wkFin q α′))
          (wkTy (≼-step q) T′) C ⟫↑
cvR-ext p q ρ E eE α′ T′ C =
  trans (〖〗-rename (extᵗ (wkFin q)) (ext-injective (wkFin-inj q))
          (suc α′) (⇑ᵗ T′) (substᵗ (extsᵗ (σR ρ)) C))
    (cong₂ (λ T₁ S → ⟪ 〖 suc (wkFin q α′) , T₁ ↑ S 〗 ⟫↑)
      (trans (renameᵗ-shift (wkFin q) T′) (sym (wkTy-step q T′)))
      (sym (exts-wkR p q ρ E eE C)))

mcR-ext : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  (E : Entry m′ (suc n′)) → entryR E ≡ ＇ zero → ∀ α′ T′ (C : Ty (suc Δ))
  → ⟪ rename↓ (extᵗ (wkFin q))
        (makeConceal (suc α′) (⇑ᵗ T′) (substᵗ (extsᵗ (σR ρ)) C)) ⟫↓
    ≡ ⟪ mcR (E ∷ wkᴵ p (≼-step q) ρ) (suc (wkFin q α′))
          (wkTy (≼-step q) T′) C ⟫↓
mcR-ext p q ρ E eE α′ T′ C =
  trans (makeConceal-rename (extᵗ (wkFin q)) (ext-injective (wkFin-inj q))
          (suc α′) (⇑ᵗ T′) (substᵗ (extsᵗ (σR ρ)) C))
    (cong₂ (λ T₁ S → ⟪ makeConceal (suc (wkFin q α′)) T₁ S ⟫↓)
      (trans (renameᵗ-shift (wkFin q) T′) (sym (wkTy-step q T′)))
      (sym (exts-wkR p q ρ E eE C)))

σL-agree : (p : m ≼ m′) (q : n ≼ n′) (q′ : n ≼ n″) {ρI ρO : Interp Δ m n}
  → (∀ X → σL ρI X ≡ σL ρO X) → (C : Ty (suc Δ))
  → substᵗ (extsᵗ (σL (wkᴵ p q ρI))) C ≡ substᵗ (extsᵗ (σL (wkᴵ p q′ ρO))) C
σL-agree p q q′ {ρI} {ρO} sL C = substᵗ-cong C pt
  where
  pt : ∀ X → extsᵗ (σL (wkᴵ p q ρI)) X ≡ extsᵗ (σL (wkᴵ p q′ ρO)) X
  pt zero = refl
  pt (suc X) =
    cong ⇑ᵗ (trans (σL-wk p q ρI X)
      (trans (cong (wkTy p) (sL X)) (sym (σL-wk p q′ ρO X))))

annR : {ρI ρO : Interp Δ m n} {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
  → SetupR ρI ρO i α′ T′ → (p : m ≼ m′) (q : n ≼ n′) (C : Ty (suc Δ))
  → renameᵗ (extᵗ (wkFin q))
      (replaceTy (suc α′) (⇑ᵗ T′) (substᵗ (extsᵗ (σR ρI)) C))
    ≡ substᵗ (extsᵗ (σR (wkᴵ p q ρO))) C
annR {ρO = ρO} s p q C =
  trans (cong (renameᵗ (extᵗ (wkFin q))) (∀-inj (SetupR-subst s (`∀ C))))
    (exts-wkR′ p q ρO C)

-- an identity right step
idStepR : ∀ k {w : World k m n} (ρ : Interp Δ m n) A {V V′ V₁′}
  → V′ —→ V₁′ → Value V → Value V₁′ → 𝒱 k w ρ A V V₁′
  → ℰ k w ρ A V V′
idStepR k ρ A s v v₁′ h =
  ℰ-antiR k ⊒-refl (↠-step (pure-step s) ↠-refl)
    (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl (ℰ-val k v v₁′ h))

𝒱-wrapR : ∀ k {w : World k m n} (ρ : Interp Δ m n) X {V V′ W′}
  → IdStep (σR ρ X) V′ W′ → 𝒱 k w ρ (＇ X) V V′ → 𝒱 k w ρ (＇ X) V W′
𝒱-wrapR k ρ X st h =
  fromVar k ρ X (VarRel-wrapR k (lookup ρ X) st (toVar k ρ X h))

revOtherR : ∀ k {w : World k m n} (ρ : Interp Δ m n) X {α′ : Fin n}
  (T′ : Ty n) {S V V′}
  → σR ρ X ≡ S → α′ ∉ᵗ S → Value V → Value V′ → 𝒱 k w ρ (＇ X) V V′
  → ℰ k w ρ (＇ X) V (V′ ↑ 〖 α′ , T′ ↑ S 〗)
revOtherR k ρ X {α′} T′ {＇ Y} eS (∉-var ne) v v′ h with α′ ≟ Y
revOtherR k ρ X {α′} T′ {＇ .α′} eS (∉-var ne) v v′ h | yes refl =
  absurdₚ (≢ᶠ→≢ ne refl)
revOtherR k ρ X {α′} T′ {＇ Y} eS (∉-var ne) v v′ h | no ne′ =
  idStepR k ρ (＇ X) (id-reveal v′) v v′ h
revOtherR k ρ X T′ eS ∉-base v v′ h =
  idStepR k ρ (＇ X) (id-reveal v′) v v′ h
revOtherR k ρ X T′ eS ∉-star v v′ h =
  idStepR k ρ (＇ X) (id-reveal v′) v v′ h
revOtherR k ρ X {α′} T′ eS (∉-fun a b) v v′ h =
  ℰ-val k v (v′ ↑ fun)
    (𝒱-wrapR k ρ X (id-↦↑ (sym eS) (sf↓ α′ T′ a) (sf↑ α′ T′ b)) h)
revOtherR k ρ X {α′} T′ eS (∉-all a) v v′ h =
  ℰ-val k v (v′ ↑ all)
    (𝒱-wrapR k ρ X (id-∀↑ (sym eS) (sf↑ (suc α′) (⇑ᵗ T′) a)) h)

concOtherR : ∀ k {w : World k m n} (ρ : Interp Δ m n) X {α′ : Fin n}
  (T′ : Ty n) {S V V′}
  → σR ρ X ≡ S → α′ ∉ᵗ S → Value V → Value V′ → 𝒱 k w ρ (＇ X) V V′
  → ℰ k w ρ (＇ X) V (V′ ↓ makeConceal α′ T′ S)
concOtherR k ρ X {α′} T′ {＇ Y} eS (∉-var ne) v v′ h with α′ ≟ Y
concOtherR k ρ X {α′} T′ {＇ .α′} eS (∉-var ne) v v′ h | yes refl =
  absurdₚ (≢ᶠ→≢ ne refl)
concOtherR k ρ X {α′} T′ {＇ Y} eS (∉-var ne) v v′ h | no ne′ =
  idStepR k ρ (＇ X) (id-conceal v′) v v′ h
concOtherR k ρ X T′ eS ∉-base v v′ h =
  idStepR k ρ (＇ X) (id-conceal v′) v v′ h
concOtherR k ρ X T′ eS ∉-star v v′ h =
  idStepR k ρ (＇ X) (id-conceal v′) v v′ h
concOtherR k ρ X {α′} T′ eS (∉-fun a b) v v′ h =
  ℰ-val k v (v′ ↓ fun)
    (𝒱-wrapR k ρ X (id-↦↓ (trans (replaceTy-∉ T′ (∉-fun a b)) (sym eS))
      (sf↑ α′ T′ a) (sf↓ α′ T′ b)) h)
concOtherR k ρ X {α′} T′ eS (∉-all a) v v′ h =
  ℰ-val k v (v′ ↓ all)
    (𝒱-wrapR k ρ X (id-∀↓ (trans (replaceTy-∉ T′ (∉-all a)) (sym eS))
      (sf↓ (suc α′) (⇑ᵗ T′) a)) h)

spR-wk′ : (K : KitR) {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
  {ρI ρO : Interp Δ m n} {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
  → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
  → Sp K k w′ (wkFin (leR e) α′) (wkTy (leR e) T′) (lookup (ρI ↑ᴵ e) i)
      (lookup (ρO ↑ᴵ e) i)
spR-wk′ K e {ρI} {ρO} {i} sp =
  subst₂ (Sp K _ _ _ _) (sym (lookup-map i _ ρI)) (sym (lookup-map i _ ρO))
    (sp-wk K e sp)

-- the entry a right name allocated at the instance T₂′ reads with
NewR : (T₂ : Ty m′) (T₂′ : Ty n′) (R₂ : SemRel) → Kripke R₂
  → Entry m′ (suc n′)
NewR {n′ = n′} T₂ T₂′ R₂ κ₂ =
  sem T₂ (＇ zero) (SealedR n′ (wkTy (≼-step ≼-refl) T₂′) R₂)
    (SealedR-kripke n′ (wkTy (≼-step ≼-refl) T₂′) κ₂)

spNewR : ∀ {k} {w : World k m′ (suc n′)} (T₂ : Ty m′) (T₂′ : Ty n′)
  (R₂ : SemRel) (κ₂ : Kripke R₂)
  → Sp kitSR k w zero (wkTy (≼-step ≼-refl) T₂′) (NewR T₂ T₂′ R₂ κ₂)
      (sem T₂ (wkTy (≼-step ≼-refl) T₂′) R₂ κ₂)
spNewR T₂ T₂′ R₂ κ₂ =
  spsr (wkTy (≼-step ≼-refl) T₂′) ≼-refl R₂ κ₂ T₂
    (sym (wkTy-refl (wkTy (≼-step ≼-refl) T₂′))) refl refl

-- the interpretation after a right allocation at the instance T₂′
stepNewR : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (T₂ : Ty m′)
  (T₂′ : Ty n′) (R₂ : SemRel) (κ₂ : Kripke R₂)
  → sem T₂ (wkTy (≼-step ≼-refl) T₂′) R₂ κ₂ ∷ wkᴵ p (≼-step q) ρ
    ≡ wkᴵ ≼-refl (≼-step ≼-refl) (wkᴵ p q ρ ,ᴵ sem T₂ T₂′ R₂ κ₂)
stepNewR p q ρ T₂ T₂′ R₂ κ₂ =
  cong₂ _∷_ (cong (λ X → sem X (wkTy (≼-step ≼-refl) T₂′) R₂ κ₂)
              (sym (wkTy-refl T₂)))
    (sym (wkᴵ-trans p ≼-refl q (≼-step ≼-refl) ρ))

------------------------------------------------------------------------
-- The lemma
------------------------------------------------------------------------

mutual
  revR : (K : KitR) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) {V : Term m} {V′ : Term n} → Value V → Value V′
    → 𝒱 k w ρI B V V′ → ℰ k w ρO B V (V′ ↑ cvR ρI α′ T′ B)
  revR K k {i = i} s sp (＇ X) v v′ h with X ≟ i
  revR K zero s sp (＇ X) v v′ h | yes refl = tt
  revR K (suc k) {w = w} {ρI} {ρO} {α′ = α′} {T′} s sp (＇ X) {V} {V′}
      v v′ h
    | yes refl = goal (unsealVR K k sp (toVar (suc k) ρI X h))
    where
    goal : ∃ₚ[ U′ ∈ Term _ ] (V′ ≐ U′ ↓ seal α′ T′
             ∧ VarRel (suc k) w (lookup ρO X) V U′)
      → ℰ (suc k) w ρO (＇ X) V (V′ ↑ cvR ρI α′ T′ (＇ X))
    goal (U′ , (refl , r)) =
      ℰ-cong refl refl (sym (↑-pk (〖〗-self α′ T′ (atI s))))
        (idStepR (suc k) ρO (＇ X) (conceal-reveal (sealed-value v′)) v
          (sealed-value v′) (fromVar (suc k) ρO X r))
  revR K k {ρI = ρI} {ρO} {i} s sp (＇ X) v v′ h | no ne =
    revOtherR k ρO X _ (sym (cong entryR (other s X ne))) (fresh s X ne)
      v v′ (𝒱-lookup k ρI ρO X X (other s X ne) h)
  revR K k {ρO = ρO} s sp (‵ ι) v v′ h =
    idStepR k ρO (‵ ι) (id-reveal v′) v v′ (𝒱-base k ι h)
  revR K k {ρO = ρO} s sp ★ v v′ h =
    idStepR k ρO ★ (id-reveal v′) v v′ (𝒱-★ k h)
  revR K k s sp (A ⇒ C) v v′ h =
    ℰ-val k v (v′ ↑ fun) (revR⇒ K k s sp A C v v′ h)
  revR K k s sp (`∀ C) v v′ h =
    ℰ-val k v (v′ ↑ all) (revR∀ K k s sp C v v′ h)

  concR : (K : KitR) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) {W : Term m} {W′ : Term n} → Value W → Value W′
    → 𝒱 k w ρO B W W′ → ℰ k w ρI B W (W′ ↓ mcR ρI α′ T′ B)
  concR K k {i = i} s sp (＇ X) v v′ h with X ≟ i
  concR K k {w = w} {ρI} {ρO} {α′ = α′} {T′} s sp (＇ X) v v′ h
    | yes refl =
    ℰ-cong refl refl (sym (↓-pk (makeConceal-self α′ T′ (atI s))))
      (ℰ-val k v (v′ ↓ seal)
        (fromVar k ρI X (sealVR K k sp (toVar k ρO X h))))
  concR K k {ρI = ρI} {ρO} {i} s sp (＇ X) v v′ h | no ne =
    concOtherR k ρI X _ refl (fresh s X ne) v v′
      (𝒱-lookup k ρO ρI X X (sym (other s X ne)) h)
  concR K k {ρI = ρI} s sp (‵ ι) v v′ h =
    idStepR k ρI (‵ ι) (id-conceal v′) v v′ (𝒱-base k ι h)
  concR K k {ρI = ρI} s sp ★ v v′ h =
    idStepR k ρI ★ (id-conceal v′) v v′ (𝒱-★ k h)
  concR K k s sp (A ⇒ C) v v′ h =
    ℰ-val k v (v′ ↓ fun) (concR⇒ K k s sp A C v v′ h)
  concR K k s sp (`∀ C) v v′ h =
    ℰ-val k v (v′ ↓ all) (concR∀ K k s sp C v v′ h)

  revR⇒ : (K : KitR) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (A C : Ty Δ) {V : Term m} {V′ : Term n} → Value V → Value V′
    → 𝒱 k w ρI (A ⇒ C) V V′
    → 𝒱 k w ρO (A ⇒ C) V (V′ ↑ (mcR ρI α′ T′ A ↦↑ cvR ρI α′ T′ C))
  revR⇒ K zero s sp A C v v′ h = tt
  revR⇒ K (suc k) {w = w} {ρI} {ρO} {i} {α′} {T′} s sp A C {V} {V′} v v′
      (h₀ , hf) =
    revR⇒ K k s (sp-down K sp) A C v v′ h₀
    , up (λ {m₁} {n₁} → fun′ {m₁} {n₁})
    where
    fun′ : ∀ {m₁ n₁} (w′ : World (suc k) m₁ n₁) (e : w′ ⊒ w)
      (W : Term m₁) (W′ : Term n₁) → Value W → Value W′
      → 𝒱 (suc k) w′ (ρO ↑ᴵ e) A W W′
      → ℰ (suc k) w′ (ρO ↑ᴵ e) C (wkTm (leL e) V · W)
          (wkTm (leR e) (V′ ↑ (mcR ρI α′ T′ A ↦↑ cvR ρI α′ T′ C)) · W′)
    fun′ w′ e W W′ u u′ hW =
      ℰ-antiR (suc k) ⊒-refl (↠-step (pure-step (β-reveal-⇒ wv′ u′)) ↠-refl)
        (ℰ-cong (sym (wkᴵ-refl _)) refl eqT (revRℰ K (suc k) s′ sp′ C inner))
      where
      p = leL e
      q = leR e
      wv = renameᵗᵐ-preserves-Value (emb p) v
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      s′ = SetupR-wk p q s
      sp′ = spR-wk′ K e {ρI} {ρO} {i} sp
      inner : ℰ (suc k) w′ (ρI ↑ᴵ e) C (wkTm p V · W)
        (wkTm q V′ · (W′ ↓ mcR (ρI ↑ᴵ e) (wkFin q α′) (wkTy q T′) A))
      inner =
        ℰ-bind (suc k) (app₂ (wkTm p V) wv) (app₂ (wkTm q V′) wv′)
          (concR K (suc k) s′ sp′ A u u′ hW)
          (Cont-app₂ (suc k) w′ (ρI ↑ᴵ e) wv wv′
            (mono𝒱 (suc k) e ρI (A ⇒ C) (h₀ , hf)))
      eqT : (wkTm q V′ · (W′ ↓ mcR (ρI ↑ᴵ e) (wkFin q α′) (wkTy q T′) A))
              ↑ cvR (ρI ↑ᴵ e) (wkFin q α′) (wkTy q T′) C
          ≡ (wkTm q V′ · (W′ ↓ rename↓ (wkFin q) (mcR ρI α′ T′ A)))
              ↑ rename↑ (wkFin q) (cvR ρI α′ T′ C)
      eqT =
        trans (cong (λ Z → (wkTm q V′ · Z) ↑ cvR (ρI ↑ᴵ e) (wkFin q α′)
                                                (wkTy q T′) C)
                (↓-pk (sym (mcR-wk p q ρI α′ T′ A))))
          (↑-pk (sym (cvR-wk p q ρI α′ T′ C)))

  concR⇒ : (K : KitR) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (A C : Ty Δ) {W : Term m} {W′ : Term n} → Value W → Value W′
    → 𝒱 k w ρO (A ⇒ C) W W′
    → 𝒱 k w ρI (A ⇒ C) W (W′ ↓ (cvR ρI α′ T′ A ↦↓ mcR ρI α′ T′ C))
  concR⇒ K zero s sp A C v v′ h = tt
  concR⇒ K (suc k) {w = w} {ρI} {ρO} {i} {α′} {T′} s sp A C {W} {W′}
      v v′ (h₀ , hf) =
    concR⇒ K k s (sp-down K sp) A C v v′ h₀
    , up (λ {m₁} {n₁} → fun′ {m₁} {n₁})
    where
    fun′ : ∀ {m₁ n₁} (w′ : World (suc k) m₁ n₁) (e : w′ ⊒ w)
      (X : Term m₁) (X′ : Term n₁) → Value X → Value X′
      → 𝒱 (suc k) w′ (ρI ↑ᴵ e) A X X′
      → ℰ (suc k) w′ (ρI ↑ᴵ e) C (wkTm (leL e) W · X)
          (wkTm (leR e) (W′ ↓ (cvR ρI α′ T′ A ↦↓ mcR ρI α′ T′ C)) · X′)
    fun′ w′ e X X′ u u′ hX =
      ℰ-antiR (suc k) ⊒-refl
        (↠-step (pure-step (β-conceal-⇒ wv′ u′)) ↠-refl)
        (ℰ-cong (sym (wkᴵ-refl _)) refl eqT
          (concRℰ K (suc k) s′ sp′ C inner))
      where
      p = leL e
      q = leR e
      wv = renameᵗᵐ-preserves-Value (emb p) v
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      s′ = SetupR-wk p q s
      sp′ = spR-wk′ K e {ρI} {ρO} {i} sp
      inner : ℰ (suc k) w′ (ρO ↑ᴵ e) C (wkTm p W · X)
        (wkTm q W′ · (X′ ↑ cvR (ρI ↑ᴵ e) (wkFin q α′) (wkTy q T′) A))
      inner =
        ℰ-bind (suc k) (app₂ (wkTm p W) wv) (app₂ (wkTm q W′) wv′)
          (revR K (suc k) s′ sp′ A u u′ hX)
          (Cont-app₂ (suc k) w′ (ρO ↑ᴵ e) wv wv′
            (mono𝒱 (suc k) e ρO (A ⇒ C) (h₀ , hf)))
      eqT : (wkTm q W′ · (X′ ↑ cvR (ρI ↑ᴵ e) (wkFin q α′) (wkTy q T′) A))
              ↓ mcR (ρI ↑ᴵ e) (wkFin q α′) (wkTy q T′) C
          ≡ (wkTm q W′ · (X′ ↑ rename↑ (wkFin q) (cvR ρI α′ T′ A)))
              ↓ rename↓ (wkFin q) (mcR ρI α′ T′ C)
      eqT =
        trans (cong (λ Z → (wkTm q W′ · Z) ↓ mcR (ρI ↑ᴵ e) (wkFin q α′)
                                                 (wkTy q T′) C)
                (↑-pk (sym (cvR-wk p q ρI α′ T′ A))))
          (↓-pk (sym (mcR-wk p q ρI α′ T′ C)))

  revR∀ : (K : KitR) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (C : Ty (suc Δ)) {V : Term m} {V′ : Term n} → Value V → Value V′
    → 𝒱 k w ρI (`∀ C) V V′
    → 𝒱 k w ρO (`∀ C) V
        (V′ ↑ `∀↑ 〖 suc α′ , ⇑ᵗ T′ ↑ substᵗ (extsᵗ (σR ρI)) C 〗)
  revR∀ K zero s sp C v v′ h = tt
  revR∀ K (suc k) {w = w} {ρI} {ρO} {i} {α′} {T′} s sp C {V} {V′}
      v v′ (h₀ , hf) =
    revR∀ K k s (sp-down K sp) C v v′ h₀
    , up (λ {m₁} {n₁} → all′ {m₁} {n₁})
    where
    c = 〖 suc α′ , ⇑ᵗ T′ ↑ substᵗ (extsᵗ (σR ρI)) C 〗
    all′ : ∀ {m₁ n₁} (w′ : World (suc k) m₁ n₁) (e : w′ ⊒ w)
      (T₂ : Ty m₁) (T₂′ : Ty n₁) (R₂ : SemRel) (κ₂ : Kripke R₂)
      → ℰ (suc k) w′ (ρO ↑ᴵ e ,ᴵ sem T₂ T₂′ R₂ κ₂) C
          (wkTm (leL e) V ⦂∀ substᵗ (extsᵗ (σL (ρO ↑ᴵ e))) C [ T₂ ])
          (wkTm (leR e) (V′ ↑ `∀↑ c)
            ⦂∀ substᵗ (extsᵗ (σR (ρO ↑ᴵ e))) C [ T₂′ ])
    all′ {m₁} {n₁} w′ e T₂ T₂′ R₂ κ₂ =
      ℰ-antiR (suc k) ⊒-allocR
        (↠-step (reveal-∀-step wv′ (annR s p q C)) ↠-refl)
        (ℰ-cong (stepNewR p q ρO T₂ T₂′ R₂ κ₂) eqL eqR outer)
      where
      p = leL e
      q = leR e
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      w₁ = allocR w′
      e₁ : w₁ ⊒ w
      e₁ = ⊒-trans ⊒-allocR e
      T₁′ = wkTy (≼-step ≼-refl) T₂′
      Em = NewR T₂ T₂′ R₂ κ₂
      Eo = sem T₂ T₁′ R₂ κ₂
      ρI₁ = wkᴵ p (≼-step q) ρI
      ρO₁ = wkᴵ p (≼-step q) ρO
      h₃ : ℰ (suc k) w₁ (Em ∷ ρI₁) C
             (wkTm p V ⦂∀ substᵗ (extsᵗ (σL ρI₁)) C [ T₂ ])
             (wkTm (≼-step q) V′ ⦂∀ substᵗ (extsᵗ (σR ρI₁)) C [ ＇ zero ])
      h₃ = down hf w₁ e₁ T₂ (＇ zero) _ (SealedR-kripke n₁ T₁′ κ₂)
      inner : ℰ (suc k) w₁ (Em ∷ ρO₁) C
        (wkTm p V ⦂∀ substᵗ (extsᵗ (σL ρI₁)) C [ T₂ ])
        ((wkTm (≼-step q) V′ ⦂∀ substᵗ (extsᵗ (σR ρI₁)) C [ ＇ zero ])
          ↑ cvR (Em ∷ ρI₁) (suc (wkFin q α′)) (wkTy (≼-step q) T′) C)
      inner =
        revRℰ K (suc k)
          (SetupR-cons (SetupR-wk p (≼-step q) s) Em
            (∉-var fin-suc≢zero))
          (spR-wk′ K e₁ {ρI} {ρO} {i} sp) C h₃
      outer : ℰ (suc k) w₁ (Eo ∷ ρO₁) C
        (wkTm p V ⦂∀ substᵗ (extsᵗ (σL ρI₁)) C [ T₂ ])
        (((wkTm (≼-step q) V′ ⦂∀ substᵗ (extsᵗ (σR ρI₁)) C [ ＇ zero ])
          ↑ cvR (Em ∷ ρI₁) (suc (wkFin q α′)) (wkTy (≼-step q) T′) C)
          ↑ cvR (Em ∷ ρO₁) zero T₁′ C)
      outer =
        revRℰ kitSR (suc k)
          (SetupR-new p q ρO Em Eo refl refl (∉-step ≼-refl T₂′))
          (spNewR T₂ T₂′ R₂ κ₂) C inner
      eqL : wkTm p V ⦂∀ substᵗ (extsᵗ (σL ρI₁)) C [ T₂ ]
          ≡ wkTm p V ⦂∀ substᵗ (extsᵗ (σL (ρO ↑ᴵ e))) C [ T₂ ]
      eqL = cong (λ B → wkTm p V ⦂∀ B [ T₂ ])
              (σL-agree p (≼-step q) q {ρI} {ρO} (sameL s) C)
      eqR : ((wkTm (≼-step q) V′ ⦂∀ substᵗ (extsᵗ (σR ρI₁)) C [ ＇ zero ])
              ↑ cvR (Em ∷ ρI₁) (suc (wkFin q α′)) (wkTy (≼-step q) T′) C)
              ↑ cvR (Em ∷ ρO₁) zero T₁′ C
          ≡ ((⇑ᵗᵐ (wkTm q V′) ⦂∀ bind T₂′ ▷ᵇ
                renameᵗ (extᵗ (wkFin q)) (substᵗ (extsᵗ (σR ρI)) C)
                [ ＇ zero ])
              ↑ rename↑ (extᵗ (wkFin q)) c)
              ↑ 〖 zero , ⇑ᵗ T₂′ ↑ substᵗ (extsᵗ (σR (ρO ↑ᴵ e))) C 〗
      eqR =
        trans (cong (λ M → (M ↑ cvR (Em ∷ ρI₁) (suc (wkFin q α′))
                                   (wkTy (≼-step q) T′) C)
                           ↑ cvR (Em ∷ ρO₁) zero T₁′ C)
                (cong₂ (λ M B → M ⦂∀ B [ ＇ zero ])
                  (sym (wkTm-trans q (≼-step ≼-refl) V′))
                  (sym (trans (bind-ann q T₂′ _)
                    (exts-wkR′ p (≼-step q) ρI C)))))
          (trans (cong (λ Y → Y ↑ cvR (Em ∷ ρO₁) zero T₁′ C)
                   (↑-pk (sym (cvR-ext p q ρI Em refl α′ T′ C))))
            (↑-pk (cong₂ (λ T₃ S → ⟪ 〖 zero , T₃ ↑ S 〗 ⟫↑)
              (wkTy-s T₂′) (exts-σR p q ρO Em refl C))))

  concR∀ : (K : KitR) → ∀ k {m n} {w : World k m n} {ρI ρO : Interp Δ m n}
    {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (C : Ty (suc Δ)) {W : Term m} {W′ : Term n} → Value W → Value W′
    → 𝒱 k w ρO (`∀ C) W W′
    → 𝒱 k w ρI (`∀ C) W
        (W′ ↓ `∀↓ makeConceal (suc α′) (⇑ᵗ T′) (substᵗ (extsᵗ (σR ρI)) C))
  concR∀ K zero s sp C v v′ h = tt
  concR∀ K (suc k) {w = w} {ρI} {ρO} {i} {α′} {T′} s sp C {W} {W′}
      v v′ (h₀ , hf) =
    concR∀ K k s (sp-down K sp) C v v′ h₀
    , up (λ {m₁} {n₁} → all′ {m₁} {n₁})
    where
    d = makeConceal (suc α′) (⇑ᵗ T′) (substᵗ (extsᵗ (σR ρI)) C)
    all′ : ∀ {m₁ n₁} (w′ : World (suc k) m₁ n₁) (e : w′ ⊒ w)
      (T₂ : Ty m₁) (T₂′ : Ty n₁) (R₂ : SemRel) (κ₂ : Kripke R₂)
      → ℰ (suc k) w′ (ρI ↑ᴵ e ,ᴵ sem T₂ T₂′ R₂ κ₂) C
          (wkTm (leL e) W ⦂∀ substᵗ (extsᵗ (σL (ρI ↑ᴵ e))) C [ T₂ ])
          (wkTm (leR e) (W′ ↓ `∀↓ d)
            ⦂∀ substᵗ (extsᵗ (σR (ρI ↑ᴵ e))) C [ T₂′ ])
    all′ {m₁} {n₁} w′ e T₂ T₂′ R₂ κ₂ =
      ℰ-antiR (suc k) ⊒-allocR
        (↠-step (conceal-∀-step wv′ (exts-wkR′ p q ρI C)) ↠-refl)
        (ℰ-cong (stepNewR p q ρI T₂ T₂′ R₂ κ₂) eqL eqR outer)
      where
      p = leL e
      q = leR e
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      w₁ = allocR w′
      e₁ : w₁ ⊒ w
      e₁ = ⊒-trans ⊒-allocR e
      T₁′ = wkTy (≼-step ≼-refl) T₂′
      Em = NewR T₂ T₂′ R₂ κ₂
      Eo = sem T₂ T₁′ R₂ κ₂
      ρI₁ = wkᴵ p (≼-step q) ρI
      ρO₁ = wkᴵ p (≼-step q) ρO
      h₃ : ℰ (suc k) w₁ (Em ∷ ρO₁) C
             (wkTm p W ⦂∀ substᵗ (extsᵗ (σL ρO₁)) C [ T₂ ])
             (wkTm (≼-step q) W′ ⦂∀ substᵗ (extsᵗ (σR ρO₁)) C [ ＇ zero ])
      h₃ = down hf w₁ e₁ T₂ (＇ zero) _ (SealedR-kripke n₁ T₁′ κ₂)
      inner : ℰ (suc k) w₁ (Em ∷ ρI₁) C
        (wkTm p W ⦂∀ substᵗ (extsᵗ (σL ρO₁)) C [ T₂ ])
        ((wkTm (≼-step q) W′ ⦂∀ substᵗ (extsᵗ (σR ρO₁)) C [ ＇ zero ])
          ↓ mcR (Em ∷ ρI₁) (suc (wkFin q α′)) (wkTy (≼-step q) T′) C)
      inner =
        concRℰ K (suc k)
          (SetupR-cons (SetupR-wk p (≼-step q) s) Em
            (∉-var fin-suc≢zero))
          (spR-wk′ K e₁ {ρI} {ρO} {i} sp) C h₃
      outer : ℰ (suc k) w₁ (Eo ∷ ρI₁) C
        (wkTm p W ⦂∀ substᵗ (extsᵗ (σL ρO₁)) C [ T₂ ])
        (((wkTm (≼-step q) W′ ⦂∀ substᵗ (extsᵗ (σR ρO₁)) C [ ＇ zero ])
          ↓ mcR (Em ∷ ρI₁) (suc (wkFin q α′)) (wkTy (≼-step q) T′) C)
          ↑ cvR (Em ∷ ρI₁) zero T₁′ C)
      outer =
        revRℰ kitSR (suc k)
          (SetupR-new p q ρI Em Eo refl refl (∉-step ≼-refl T₂′))
          (spNewR T₂ T₂′ R₂ κ₂) C inner
      eqL : wkTm p W ⦂∀ substᵗ (extsᵗ (σL ρO₁)) C [ T₂ ]
          ≡ wkTm p W ⦂∀ substᵗ (extsᵗ (σL (ρI ↑ᴵ e))) C [ T₂ ]
      eqL = cong (λ B → wkTm p W ⦂∀ B [ T₂ ])
              (σL-agree p (≼-step q) q {ρO} {ρI}
                (λ X → sym (sameL s X)) C)
      eqR : ((wkTm (≼-step q) W′ ⦂∀ substᵗ (extsᵗ (σR ρO₁)) C [ ＇ zero ])
              ↓ mcR (Em ∷ ρI₁) (suc (wkFin q α′)) (wkTy (≼-step q) T′) C)
              ↑ cvR (Em ∷ ρI₁) zero T₁′ C
          ≡ ((⇑ᵗᵐ (wkTm q W′) ⦂∀ bind T₂′ ▷ᵇ
                renameᵗ (extᵗ (wkFin q))
                  (replaceTy (suc α′) (⇑ᵗ T′) (substᵗ (extsᵗ (σR ρI)) C))
                [ ＇ zero ])
              ↓ rename↓ (extᵗ (wkFin q)) d)
              ↑ 〖 zero , ⇑ᵗ T₂′ ↑ substᵗ (extsᵗ (σR (ρI ↑ᴵ e))) C 〗
      eqR =
        trans (cong (λ M → (M ↓ mcR (Em ∷ ρI₁) (suc (wkFin q α′))
                                   (wkTy (≼-step q) T′) C)
                           ↑ cvR (Em ∷ ρI₁) zero T₁′ C)
                (cong₂ (λ M B → M ⦂∀ B [ ＇ zero ])
                  (sym (wkTm-trans q (≼-step ≼-refl) W′))
                  (sym (trans (bind-ann q T₂′ _)
                    (trans (cong (renameᵗ (extᵗ (wkFin (≼-step q))))
                             (∀-inj (SetupR-subst s (`∀ C))))
                      (exts-wkR′ p (≼-step q) ρO C))))))
          (trans (cong (λ Y → Y ↑ cvR (Em ∷ ρI₁) zero T₁′ C)
                   (↓-pk (sym (mcR-ext p q ρI Em refl α′ T′ C))))
            (↑-pk (cong₂ (λ T₃ S → ⟪ 〖 zero , T₃ ↑ S 〗 ⟫↑)
              (wkTy-s T₂′) (exts-σR p q ρI Em refl C))))

  contRevR : (K : KitR) → ∀ k {m n} {w : World k m n}
    {ρI ρO : Interp Δ m n} {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) → ContR k w ρI B ρO B (reveal (cvR ρI α′ T′ B))
  contRevR K zero s sp B = tt
  contRevR K (suc k) {ρI = ρI} {ρO} {i} {α′} {T′} s sp B =
    up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
         ℰ-cong refl refl
           (↑-pk (sym (cvR-wk (leL e) (leR e) ρI α′ T′ B)))
           (revR K (suc k) (SetupR-wk (leL e) (leR e) s)
             (spR-wk′ K e {ρI} {ρO} {i} sp) B v v′ h))
    , contRevR K k s (sp-down K sp) B

  contConcR : (K : KitR) → ∀ k {m n} {w : World k m n}
    {ρI ρO : Interp Δ m n} {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) → ContR k w ρO B ρI B (conceal (mcR ρI α′ T′ B))
  contConcR K zero s sp B = tt
  contConcR K (suc k) {ρI = ρI} {ρO} {i} {α′} {T′} s sp B =
    up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
         ℰ-cong refl refl
           (↓-pk (sym (mcR-wk (leL e) (leR e) ρI α′ T′ B)))
           (concR K (suc k) (SetupR-wk (leL e) (leR e) s)
             (spR-wk′ K e {ρI} {ρO} {i} sp) B v v′ h))
    , contConcR K k s (sp-down K sp) B

  revRℰ : (K : KitR) → ∀ k {m n} {w : World k m n}
    {ρI ρO : Interp Δ m n} {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) {M : Term m} {M′ : Term n}
    → ℰ k w ρI B M M′ → ℰ k w ρO B M (M′ ↑ cvR ρI α′ T′ B)
  revRℰ K k {ρI = ρI} {α′ = α′} {T′} s sp B h =
    ℰ-bindR k (reveal (cvR ρI α′ T′ B)) h (contRevR K k s sp B)

  concRℰ : (K : KitR) → ∀ k {m n} {w : World k m n}
    {ρI ρO : Interp Δ m n} {i : Fin Δ} {α′ : Fin n} {T′ : Ty n}
    → SetupR ρI ρO i α′ T′ → Sp K k w α′ T′ (lookup ρI i) (lookup ρO i)
    → (B : Ty Δ) {M : Term m} {M′ : Term n}
    → ℰ k w ρO B M M′ → ℰ k w ρI B M (M′ ↓ mcR ρI α′ T′ B)
  concRℰ K k {ρI = ρI} {α′ = α′} {T′} s sp B h =
    ℰ-bindR k (conceal (mcR ρI α′ T′ B)) h (contConcR K k s sp B)
