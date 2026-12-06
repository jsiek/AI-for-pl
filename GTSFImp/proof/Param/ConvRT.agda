{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.ConvRT (res : Resizing) where

-- File Charter:
--   * The conversion lemma for runtime stores (notes/merged-relation.md,
--     Section 16.2, repair (R2); Section 17): a conversion typed in a
--     store Σ whose bound names are paired with their bindings
--     (`Bound`), closed by the name embeddings, relates the conversions
--     of related values (`convRT↑`, `convRT↓`).
--   * By mutual induction on the conversion's typing:
--     `unseal` reads the name's pair (`Sealed-use`, the pair's `use`)
--     and takes `conceal-reveal` on both sides; `seal` makes it
--     (`Sealed-make`, the pair's `make`); `id` is one identity step;
--     `↦` applies by `β-reveal-⇒`/`β-conceal-⇒` and binds the argument's
--     opposite conversion and the result's (`Cont` in every future
--     world, `contConv↑`, `contConv↓`); `∀` allocates a name pair on
--     both sides at the instantiation, uses the value's `∀` clause at the
--     pair, binds the body's conversion under one more name
--     (`Bound-lift`), and reveals the pair (`rev2ℰ`), as `compat-Λ`.

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; _∷_; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst)

open import Types
open import TyStore
open import Consistency using (_↪ᵗ_; keep; toRenameᵗ)
open import Conversion
open import CastTerms hiding (subst)
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (ℰ-bind; Cont; Cont-cong; wkF)
open import proof.Param.Pairs res
open import proof.Param.Compat res using (nameE; ρᴺ; ρᴺ-↑; Cont-app₂)
open import proof.Param.CompatTyAbs res using (P1; ρᴺ-keep; annBody;
  annBodyR)
open import proof.Param.CompatTyApp res using (substᴺL; substᴺR; extsᴺL;
  extsᴺR)
open import proof.Param.RevealSyntax res using (∉-step; σL-wk; σR-wk;
  wkTy-s)
open import proof.Param.Reveal res using (exts-wkL′; reveal-∀-step;
  conceal-∀-step)
open import proof.Param.RevealR res using (exts-wkR′)
open import proof.Param.RevealPair res using (rev2ℰ)
open import proof.Param.Bound res
open import proof.LR.Frame using (Frame; plug; app₂; reveal; conceal)
open import proof.DGG.CenterRename using (_∘↪_)
open import proof.TermRename using (_≈↑_; _≈↓_; rename↑-∘; rename↓-∘;
  rename↑-cong; rename↓-cong; ↑-cong; ↓-cong; toRenameᵗ-∘′)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

------------------------------------------------------------------------
-- Syntax
------------------------------------------------------------------------

-- weakening a closed conversion closes it by the weakened names
wk↑ : ∀ {m′} (p : m ≼ m′) (η : Δ ↪ᵗ m) {A B} (c : Conv↑ Δ A B)
  → rename↑ (wkFin p) (rename↑ (toRenameᵗ η) c)
    ≈↑ rename↑ (toRenameᵗ (emb p ∘↪ η)) c
wk↑ p η c = rename↑-∘ (toRenameᵗ-∘′ (emb p) η) c

wk↓ : ∀ {m′} (p : m ≼ m′) (η : Δ ↪ᵗ m) {A B} (c : Conv↓ Δ A B)
  → rename↓ (wkFin p) (rename↓ (toRenameᵗ η) c)
    ≈↓ rename↓ (toRenameᵗ (emb p ∘↪ η)) c
wk↓ p η c = rename↓-∘ (toRenameᵗ-∘′ (emb p) η) c

keep-ext : (η : Δ ↪ᵗ m) → ∀ X → toRenameᵗ (keep η) X ≡ extᵗ (toRenameᵗ η) X
keep-ext η zero = refl
keep-ext η (suc X) = refl

frame↑ : ∀ {A B C D} {c₁ : Conv↑ m A B} {c₂ : Conv↑ m C D} → c₁ ≈↑ c₂
  → ∀ {m′} (p : m ≼ m′) N
  → plug (wkF p (reveal c₁)) N ≡ plug (wkF p (reveal c₂)) N
frame↑ refl p N = refl

frame↓ : ∀ {A B C D} {c₁ : Conv↓ m A B} {c₂ : Conv↓ m C D} → c₁ ≈↓ c₂
  → ∀ {m′} (p : m ≼ m′) N
  → plug (wkF p (conceal c₁)) N ≡ plug (wkF p (conceal c₂)) N
frame↓ refl p N = refl

-- the seal's type is the binding, closed
eqTL : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) (R : Ty Δ)
  → wkTy ≼-refl (substᵗ (σL (ρᴺ ηL ηR)) R) ≡ renameᵗ (toRenameᵗ ηL) R
eqTL ηL ηR R = trans (wkTy-refl _) (substᴺL ηL ηR R)

eqTR : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) (R : Ty Δ)
  → wkTy ≼-refl (substᵗ (σR (ρᴺ ηL ηR)) R) ≡ renameᵗ (toRenameᵗ ηR) R
eqTR ηL ηR R = trans (wkTy-refl _) (substᴺR ηL ηR R)

-- the annotation of a ∀ instance is the conversion's target
annL : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) (B : Ty (suc Δ))
  → renameᵗ (extᵗ (toRenameᵗ ηL)) B ≡ substᵗ (extsᵗ (σL (ρᴺ ηL ηR))) B
annL ηL ηR B =
  trans (sym (renameᵗ-cong B (keep-ext ηL))) (sym (extsᴺL ηL ηR B))

annR : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) (B : Ty (suc Δ))
  → renameᵗ (extᵗ (toRenameᵗ ηR)) B ≡ substᵗ (extsᵗ (σR (ρᴺ ηL ηR))) B
annR ηL ηR B =
  trans (sym (renameᵗ-cong B (keep-ext ηR))) (sym (extsᴺR ηL ηR B))

-- the body of a ∀ instance, after the allocation
annIn : (q : m ≼ suc m) (η : Δ ↪ᵗ m) (A : Ty (suc Δ))
  → renameᵗ (extᵗ (wkFin q)) (renameᵗ (toRenameᵗ (keep η)) A)
    ≡ renameᵗ (extᵗ suc) (renameᵗ (extᵗ (toRenameᵗ η)) A)
annIn q η A =
  trans (renameᵗ-comp _ _ A)
    (trans (renameᵗ-cong A pt) (sym (renameᵗ-comp _ _ A)))
  where
  pt : ∀ X → extᵗ (wkFin q) (toRenameᵗ (keep η) X)
    ≡ extᵗ suc (extᵗ (toRenameᵗ η) X)
  pt zero = refl
  pt (suc X) = cong suc (wkFin-1 q (toRenameᵗ η X))

cr : ∀ {U : Term m} {α : Fin m} {T T′ : Ty m} → T ≡ T′ → Value U
  → (U ↓ seal α T) ↑ unseal α T′ —→ U
cr refl u = conceal-reveal u

------------------------------------------------------------------------
-- Steps on both sides
------------------------------------------------------------------------

step2 : ∀ k {w : World (suc k) m n} (ρ : Interp Δ m n) A
  {M V : Term m} {M′ V′ : Term n}
  → M —→ V → M′ —→ V′ → ℰ k ⌊ w ⌋ ρ A V V′ → ℰ (suc k) w ρ A M M′
step2 k ρ A s s′ h =
  ℰ-antiL k (pure-step s)
    (ℰ-antiR k ⊒-refl (↠-step (pure-step s′) ↠-refl)
      (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl h))

stepℰ : ∀ k {w : World k m n} (ρ : Interp Δ m n) A
  {M V : Term m} {M′ V′ : Term n}
  → M —→ V → M′ —→ V′ → Value V → Value V′ → 𝒱 k w ρ A V V′
  → ℰ k w ρ A M M′
stepℰ zero ρ A s s′ v v′ h = tt
stepℰ (suc k) ρ A s s′ v v′ h = step2 k ρ A s s′ (ℰ-val k v v′ (𝒱-down A h))

-- at stage 1, a term that is neither a value nor blame is related to
-- anything
ℰ1 : ∀ {w : World 1 m n} {ρ : Interp Δ m n} {A} {M : Term m}
  {M′ : Term n} → (Value M → ⊥ₚ) → (M ≡ blame → ⊥ₚ) → ℰ 1 w ρ A M M′
ℰ1 nv nb = (λ v → ⊥ₚ-elim′ (nv v)) , ((λ eq → ⊥ₚ-elim′ (nb eq))
  , (λ χ M₁ s → tt))
  where
  ⊥ₚ-elim′ : ∀ {ℓ} {P : Prop ℓ} → ⊥ₚ → P
  ⊥ₚ-elim′ ()

------------------------------------------------------------------------
-- Reading and making a bound name's seal
------------------------------------------------------------------------

unsealGo : ∀ j {m n} {w : World (suc (suc j)) m n} {ηL : Δ ↪ᵗ m}
  {ηR : Δ ↪ᵗ n} {αL αR} {R : Ty Δ}
  (b : BoundAt w (ρᴺ ηL ηR) αL αR R) {V V′}
  → ∃ₚ[ s ∈ SealAt αL V ] ∃ₚ[ s′ ∈ SealAt αR V′ ]
      S b (suc j) ⌊ w ⌋ (T s) (T s′) (U s) (U s′)
  → ℰ (suc (suc j)) w (ρᴺ ηL ηR) R
      (V ↑ unseal αL (renameᵗ (toRenameᵗ ηL) R))
      (V′ ↑ unseal αR (renameᵗ (toRenameᵗ ηR) R))
unsealGo j {ηL = ηL} {ηR} {R = R} b
    (seal-view T₁ U₁ refl , (seal-view T₁′ U₁′ refl , s))
  with use b j _ ≼-refl ≼-refl s
unsealGo j {ηL = ηL} {ηR} {R = R} b
    (seal-view T₁ U₁ refl , (seal-view T₁′ U₁′ refl , s))
  | (refl , refl) , ((∣ u ∣ , ∣ u′ ∣) , hU) =
  step2 (suc j) (ρᴺ ηL ηR) R (cr (eqTL ηL ηR R) u) (cr (eqTR ηL ηR R) u′)
    (ℰ-val (suc j) u u′ (𝒱-cong (wkᴵ-refl _) refl refl hU))

unsealℰ : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
  {Σ : TyStore Δ} {X R} → Σ ∋ X ⦂ R → Bound w ηL ηR Σ
  → ∀ {V V′} → 𝒱 k w (ρᴺ ηL ηR) (＇ X) V V′
  → ℰ k w (ρᴺ ηL ηR) R
      (V ↑ unseal (toRenameᵗ ηL X) (renameᵗ (toRenameᵗ ηL) R))
      (V′ ↑ unseal (toRenameᵗ ηR X) (renameᵗ (toRenameᵗ ηR) R))
unsealℰ zero x bd h = tt
unsealℰ (suc zero) x bd h = ℰ1 (λ { (v ↑ ()) }) (λ ())
unsealℰ (suc (suc j)) {w = w} {X = X} x bd {V} {V′} h
  with Close-var (substₚ (λ E → var (suc j) w E V V′)
         (lookup∘tabulate _ X) (snd h))
unsealℰ (suc (suc j)) {w = w} {X = X} x bd {V} {V′} h
  | α , (α′ , (l , (l′ , (refl , (refl , sd))))) =
  unsealGo j (bd x)
    (Sealed-use {S = S (bd x)} {κ = κS (bd x)} (pin (bd x)) sd)

seal𝒱 : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
  {Σ : TyStore Δ} {X R} → Σ ∋ X ⦂ R → Bound w ηL ηR Σ
  → ∀ {V V′} → Value V → Value V′ → 𝒱 k w (ρᴺ ηL ηR) R V V′
  → 𝒱 k w (ρᴺ ηL ηR) (＇ X)
      (V ↓ seal (toRenameᵗ ηL X) (renameᵗ (toRenameᵗ ηL) R))
      (V′ ↓ seal (toRenameᵗ ηR X) (renameᵗ (toRenameᵗ ηR) R))
seal𝒱 zero x bd v v′ h = tt
seal𝒱 (suc k) {w = w} {ηL} {ηR} {X = X} {R} x bd {V} {V′} v v′ h =
  seal𝒱 k x (Bound-⌊⌋ bd) v v′ (𝒱-down R h)
  , substₚ (λ E → var k w E _ _) (sym (lookup∘tabulate _ X))
      (base (_ , (_ , (refl , (refl , (refl , (refl ,
        Sealed-make {S = S b} {κ = κS b} (pin b)
          (subst₂ₚ (λ T₀ T₀′ → S b k ⌊ w ⌋ T₀ T₀′ V V′)
            (eqTL ηL ηR R) (eqTR ηL ηR R)
            (make b k ⌊ w ⌋ ≼-refl ≼-refl v v′
              (𝒱-cong (sym (wkᴵ-refl _)) refl refl (𝒱-down R h)))))))))))
  where
  b = bd x

------------------------------------------------------------------------
-- The ∀ clause of a ∀ conversion, at one instance
------------------------------------------------------------------------

-- the value's ∀ clause, below its stage
instV : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A V V′}
  → 𝒱 (suc k) w ρ (`∀ A) V V′
  → ∀ {m′ n′} (w₂ : World k m′ n′) (e : w₂ ⊒ ⌊ w ⌋) (T : Ty m′)
    (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
  → ℰ k w₂ (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) A
      (wkTm (leL e) V ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) A [ T ])
      (wkTm (leR e) V′ ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) A [ T′ ])
instV zero h w₂ e T T′ R κ = tt
instV (suc j) {A = A} h w₂ e T T′ R κ =
  down (snd (𝒱-down (`∀ A) h)) w₂ e T T′ R κ

-- both sides allocate a name for the instance; the body, in the frames
-- FL, FR, is related under the new name pair, then revealed
instGen : ∀ k {m n} {w : World (suc k) m n} {ηL : Δ ↪ᵗ m}
  {ηR : Δ ↪ᵗ n} {A B : Ty (suc Δ)} {V : Term m} {V′ : Term n}
  (T : Ty m) (T′ : Ty n) (R : SemRel) (κ : Kripke R)
  (FL : Frame (suc m)) (FR : Frame (suc n)) {ML : Term m} {MR : Term n}
  → ML —→[ bind T ]
      plug FL (⇑ᵗᵐ V ⦂∀ bind T ▷ᵇ renameᵗ (extᵗ (toRenameᵗ ηL)) A
                 [ ＇ zero ])
        ↑ 〖 zero , ⇑ᵗ T ↑ substᵗ (extsᵗ (σL (ρᴺ ηL ηR))) B 〗
  → MR —→[ bind T′ ]
      plug FR (⇑ᵗᵐ V′ ⦂∀ bind T′ ▷ᵇ renameᵗ (extᵗ (toRenameᵗ ηR)) A
                 [ ＇ zero ])
        ↑ 〖 zero , ⇑ᵗ T′ ↑ substᵗ (extsᵗ (σR (ρᴺ ηL ηR))) B 〗
  → (∀ {w₂ : World k (suc m) (suc n)} → w₂ ⊒ ⌊ w ⌋
     → Cont k w₂ (ρᴺ (keep ηL) (keep ηR)) A B FL FR)
  → 𝒱 (suc k) w (ρᴺ ηL ηR) (`∀ A) V V′
  → ℰ (suc k) w (ρᴺ ηL ηR ,ᴵ sem T T′ R κ) B ML MR
instGen k {m} {n} {w} {ηL} {ηR} {A} {B} {V} {V′} T T′ R κ FL FR sL sR ct h =
  ℰ-antiL k sL
    (ℰ-antiR k e₁ (↠-step sR ↠-refl)
      (ℰ-cong eqρ
        (cong₂ (λ S₀ C → bodyL ↑ 〖 zero , S₀ ↑ C 〗)
          (wkTy-s T) (annBody ρ B))
        (cong₂ (λ S₀ C → bodyR ↑ 〖 zero , S₀ ↑ C 〗)
          (wkTy-s T′) (annBodyR ρ B))
        (rev2ℰ {w = w₂} ρr P1 P1 κ here (∉-step ≼-refl T)
          (∉-step ≼-refl T′) fL fR B body)))
  where
  ρ = ρᴺ ηL ηR
  bodyL = plug FL (⇑ᵗᵐ V ⦂∀ bind T ▷ᵇ renameᵗ (extᵗ (toRenameᵗ ηL)) A
                     [ ＇ zero ])
  bodyR = plug FR (⇑ᵗᵐ V′ ⦂∀ bind T′ ▷ᵇ renameᵗ (extᵗ (toRenameᵗ ηR)) A
                     [ ＇ zero ])

  -- the world after both allocations, with the new names paired
  w₀ : World k (suc m) n
  w₀ = allocL ⌊ w ⌋
  r : Rel k
  r = restrictS (PairRel T T′ R) (PairRel-kripke T T′ κ) k
  w₂ : World k (suc m) (suc n)
  w₂ = pairW (allocR w₀) zero zero r (fresh-new ⌊ w ⌋)
  e₁ : w₂ ⊒ w₀
  e₁ = ⊒-trans (⊒-pair {α = zero} {α′ = zero}) ⊒-allocR
  e₃ : w₂ ⊒ ⌊ w ⌋
  e₃ = ⊒-trans e₁ ⊒-allocL

  ρr : Interp _ (suc m) (suc n)
  ρr = wkᴵ P1 P1 ρ

  eqρ : sem (wkTy P1 T) (wkTy P1 T′) R κ ∷ ρr
    ≡ stepᴵ (bind T) (ρ ,ᴵ sem T T′ R κ) ↑ᴵ e₁
  eqρ = sym (trans (wkᴵ-trans P1 (leL e₁) ≼-refl (leR e₁) ρT)
    (wkᴵ-≡ (≼-trans P1 (leL e₁)) P1 (≼-trans ≼-refl (leR e₁)) P1 ρT))
    where
    ρT = sem T T′ R κ ∷ ρ

  fL : ∀ X → zero ∉ᵗ σL ρr X
  fL X = subst (zero ∉ᵗ_) (sym (σL-wk P1 P1 ρ X)) (∉-step ≼-refl (σL ρ X))

  fR : ∀ X → zero ∉ᵗ σR ρr X
  fR X = subst (zero ∉ᵗ_) (sym (σR-wk P1 P1 ρ X)) (∉-step ≼-refl (σR ρ X))

  eqK : ρ ↑ᴵ e₃ ,ᴵ nameE zero zero ≡ ρᴺ (keep ηL) (keep ηR)
  eqK = trans (cong (nameE zero zero ∷_)
                (wkᴵ-≡ (leL e₃) P1 (leR e₃) P1 ρ))
          (sym (ρᴺ-keep ηL ηR))

  annInL : substᵗ (extsᵗ (σL (ρ ↑ᴵ e₃))) A
    ≡ bind T ▷ᵇ renameᵗ (extᵗ (toRenameᵗ ηL)) A
  annInL = trans (sym (exts-wkL′ (leL e₃) (leR e₃) ρ A))
    (trans (cong (renameᵗ (extᵗ (wkFin (leL e₃)))) (extsᴺL ηL ηR A))
      (annIn (leL e₃) ηL A))

  annInR : substᵗ (extsᵗ (σR (ρ ↑ᴵ e₃))) A
    ≡ bind T′ ▷ᵇ renameᵗ (extᵗ (toRenameᵗ ηR)) A
  annInR = trans (sym (exts-wkR′ (leL e₃) (leR e₃) ρ A))
    (trans (cong (renameᵗ (extᵗ (wkFin (leR e₃)))) (extsᴺR ηL ηR A))
      (annIn (leR e₃) ηR A))

  -- the value's ∀ clause at the new name pair
  inst : ℰ k w₂ (ρᴺ (keep ηL) (keep ηR)) A
    (wkTm (leL e₃) V ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e₃))) A [ ＇ zero ])
    (wkTm (leR e₃) V′ ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e₃))) A [ ＇ zero ])
  inst = ℰ-cong eqK refl refl
    (instV k h w₂ e₃ (＇ zero) (＇ zero)
      (SealedS (lvl (suc m) zero) (lvl (suc n) zero))
      (SealedS-kripke (lvl (suc m) zero) (lvl (suc n) zero)))

  body : ℰ k w₂ (nameE zero zero ∷ ρr) B bodyL bodyR
  body = ℰ-cong (ρᴺ-keep ηL ηR)
    (cong (plug FL) (cong₂ (λ N C → N ⦂∀ C [ ＇ zero ])
      (wkTm-≡ (leL e₃) P1 V) annInL))
    (cong (plug FR) (cong₂ (λ N C → N ⦂∀ C [ ＇ zero ])
      (wkTm-≡ (leR e₃) P1 V′) annInR))
    (ℰ-bind k FL FR inst (ct e₃))

------------------------------------------------------------------------
-- The conversion lemma
------------------------------------------------------------------------

mutual
  convRT↑ : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A B} {c : Conv↑ Δ A B}
    → Σ ⊢↑ c → Bound w ηL ηR Σ
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w (ρᴺ ηL ηR) A V V′
    → ℰ k w (ρᴺ ηL ηR) B (V ↑ rename↑ (toRenameᵗ ηL) c)
        (V′ ↑ rename↑ (toRenameᵗ ηR) c)
  convRT↑ k (⊢↑-unseal x) bd v v′ h = unsealℰ k x bd h
  convRT↑ k (⊢↑-⇒ dc dd) bd v v′ h =
    ℰ-val k (v ↑ fun) (v′ ↑ fun) (fun↑𝒱 k dc dd bd v v′ h)
  convRT↑ k (⊢↑-∀ dc) bd v v′ h =
    ℰ-val k (v ↑ all) (v′ ↑ all) (all↑𝒱 k dc bd v v′ h)
  convRT↑ k {A = A} ⊢↑-id bd v v′ h =
    stepℰ k _ A (id-reveal v) (id-reveal v′) v v′ h

  convRT↓ : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A B} {c : Conv↓ Δ A B}
    → Σ ⊢↓ c → Bound w ηL ηR Σ
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w (ρᴺ ηL ηR) A V V′
    → ℰ k w (ρᴺ ηL ηR) B (V ↓ rename↓ (toRenameᵗ ηL) c)
        (V′ ↓ rename↓ (toRenameᵗ ηR) c)
  convRT↓ k (⊢↓-seal x) bd v v′ h =
    ℰ-val k (v ↓ seal) (v′ ↓ seal) (seal𝒱 k x bd v v′ h)
  convRT↓ k (⊢↓-⇒ dc dd) bd v v′ h =
    ℰ-val k (v ↓ fun) (v′ ↓ fun) (fun↓𝒱 k dc dd bd v v′ h)
  convRT↓ k (⊢↓-∀ dc) bd v v′ h =
    ℰ-val k (v ↓ all) (v′ ↓ all) (all↓𝒱 k dc bd v v′ h)
  convRT↓ k {A = A} ⊢↓-id bd v v′ h =
    stepℰ k _ A (id-conceal v) (id-conceal v′) v v′ h

  -- the conversion as a frame, in every future world
  contConv↑ : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A B} {c : Conv↑ Δ A B}
    → Σ ⊢↑ c → Bound w ηL ηR Σ
    → Cont k w (ρᴺ ηL ηR) A B (reveal (rename↑ (toRenameᵗ ηL) c))
        (reveal (rename↑ (toRenameᵗ ηR) c))
  contConv↑ zero d bd = tt
  contConv↑ (suc k) {ηL = ηL} {ηR} {c = c} d bd =
    up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
         ℰ-cong (sym (ρᴺ-↑ e ηL ηR))
           (↑-cong refl (sym (wk↑ (leL e) ηL c)))
           (↑-cong refl (sym (wk↑ (leR e) ηR c)))
           (convRT↑ (suc k) d (Bound-wk e bd) v v′
             (𝒱-cong (ρᴺ-↑ e ηL ηR) refl refl h)))
    , contConv↑ k d (Bound-⌊⌋ bd)

  contConv↓ : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A B} {c : Conv↓ Δ A B}
    → Σ ⊢↓ c → Bound w ηL ηR Σ
    → Cont k w (ρᴺ ηL ηR) A B (conceal (rename↓ (toRenameᵗ ηL) c))
        (conceal (rename↓ (toRenameᵗ ηR) c))
  contConv↓ zero d bd = tt
  contConv↓ (suc k) {ηL = ηL} {ηR} {c = c} d bd =
    up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
         ℰ-cong (sym (ρᴺ-↑ e ηL ηR))
           (↓-cong refl (sym (wk↓ (leL e) ηL c)))
           (↓-cong refl (sym (wk↓ (leR e) ηR c)))
           (convRT↓ (suc k) d (Bound-wk e bd) v v′
             (𝒱-cong (ρᴺ-↑ e ηL ηR) refl refl h)))
    , contConv↓ k d (Bound-⌊⌋ bd)

  -- applying a function proxy
  app↑ : ∀ k {m n} {w : World (suc k) m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A A′ B B′} {c : Conv↓ Δ A′ A} {d : Conv↑ Δ B B′}
    → Σ ⊢↓ c → Σ ⊢↑ d → Bound w ηL ηR Σ
    → ∀ {V V′ W W′} → Value V → Value V′ → Value W → Value W′
    → 𝒱 (suc k) w (ρᴺ ηL ηR) (A ⇒ B) V V′
    → 𝒱 (suc k) w (ρᴺ ηL ηR) A′ W W′
    → ℰ (suc k) w (ρᴺ ηL ηR) B′
        ((V ↑ rename↑ (toRenameᵗ ηL) (c ↦↑ d)) · W)
        ((V′ ↑ rename↑ (toRenameᵗ ηR) (c ↦↑ d)) · W′)
  app↑ k {w = w} {A = A} {A′} {B} {B′} {d = d} dc dd bd {V} {V′} v v′ u u′
      h hW =
    step2 k _ B′ (β-reveal-⇒ v u) (β-reveal-⇒ v′ u′)
      (ℰ-bind k (reveal _) (reveal _)
        (ℰ-bind k (app₂ V v) (app₂ V′ v′)
          (convRT↓ k dc (Bound-⌊⌋ bd) u u′ (𝒱-down A′ hW))
          (Cont-app₂ k ⌊ w ⌋ _ v v′ (𝒱-down (A ⇒ B) h)))
        (contConv↑ k dd (Bound-⌊⌋ bd)))

  app↓ : ∀ k {m n} {w : World (suc k) m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A A′ B B′} {c : Conv↑ Δ A′ A} {d : Conv↓ Δ B B′}
    → Σ ⊢↑ c → Σ ⊢↓ d → Bound w ηL ηR Σ
    → ∀ {V V′ W W′} → Value V → Value V′ → Value W → Value W′
    → 𝒱 (suc k) w (ρᴺ ηL ηR) (A ⇒ B) V V′
    → 𝒱 (suc k) w (ρᴺ ηL ηR) A′ W W′
    → ℰ (suc k) w (ρᴺ ηL ηR) B′
        ((V ↓ rename↓ (toRenameᵗ ηL) (c ↦↓ d)) · W)
        ((V′ ↓ rename↓ (toRenameᵗ ηR) (c ↦↓ d)) · W′)
  app↓ k {w = w} {A = A} {A′} {B} {B′} {d = d} dc dd bd {V} {V′} v v′ u u′
      h hW =
    step2 k _ B′ (β-conceal-⇒ v u) (β-conceal-⇒ v′ u′)
      (ℰ-bind k (conceal _) (conceal _)
        (ℰ-bind k (app₂ V v) (app₂ V′ v′)
          (convRT↑ k dc (Bound-⌊⌋ bd) u u′ (𝒱-down A′ hW))
          (Cont-app₂ k ⌊ w ⌋ _ v v′ (𝒱-down (A ⇒ B) h)))
        (contConv↓ k dd (Bound-⌊⌋ bd)))

  fun↑𝒱 : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A A′ B B′} {c : Conv↓ Δ A′ A} {d : Conv↑ Δ B B′}
    → Σ ⊢↓ c → Σ ⊢↑ d → Bound w ηL ηR Σ
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w (ρᴺ ηL ηR) (A ⇒ B) V V′
    → 𝒱 k w (ρᴺ ηL ηR) (A′ ⇒ B′)
        (V ↑ rename↑ (toRenameᵗ ηL) (c ↦↑ d))
        (V′ ↑ rename↑ (toRenameᵗ ηR) (c ↦↑ d))
  fun↑𝒱 zero dc dd bd v v′ h = tt
  fun↑𝒱 (suc k) {ηL = ηL} {ηR} {A = A} {A′} {B} {B′} {c} {d} dc dd bd
      {V} {V′} v v′ h =
    fun↑𝒱 k dc dd (Bound-⌊⌋ bd) v v′ (𝒱-down (A ⇒ B) h)
    , up (λ {m₁} {n₁} w₁ e W W′ u u′ hW →
        ℰ-cong (sym (ρᴺ-↑ e ηL ηR))
          (cong (_· W) (↑-cong refl (sym (wk↑ (leL e) ηL (c ↦↑ d)))))
          (cong (_· W′) (↑-cong refl (sym (wk↑ (leR e) ηR (c ↦↑ d)))))
          (app↑ k dc dd (Bound-wk e bd)
            (renameᵗᵐ-preserves-Value (emb (leL e)) v)
            (renameᵗᵐ-preserves-Value (emb (leR e)) v′) u u′
            (𝒱-cong {w = w₁} {A = A ⇒ B} (ρᴺ-↑ e ηL ηR) refl refl
              (mono𝒱 (suc k) e (ρᴺ ηL ηR) (A ⇒ B) h))
            (𝒱-cong (ρᴺ-↑ e ηL ηR) refl refl hW)))

  fun↓𝒱 : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A A′ B B′} {c : Conv↑ Δ A′ A} {d : Conv↓ Δ B B′}
    → Σ ⊢↑ c → Σ ⊢↓ d → Bound w ηL ηR Σ
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w (ρᴺ ηL ηR) (A ⇒ B) V V′
    → 𝒱 k w (ρᴺ ηL ηR) (A′ ⇒ B′)
        (V ↓ rename↓ (toRenameᵗ ηL) (c ↦↓ d))
        (V′ ↓ rename↓ (toRenameᵗ ηR) (c ↦↓ d))
  fun↓𝒱 zero dc dd bd v v′ h = tt
  fun↓𝒱 (suc k) {ηL = ηL} {ηR} {A = A} {A′} {B} {B′} {c} {d} dc dd bd
      {V} {V′} v v′ h =
    fun↓𝒱 k dc dd (Bound-⌊⌋ bd) v v′ (𝒱-down (A ⇒ B) h)
    , up (λ {m₁} {n₁} w₁ e W W′ u u′ hW →
        ℰ-cong (sym (ρᴺ-↑ e ηL ηR))
          (cong (_· W) (↓-cong refl (sym (wk↓ (leL e) ηL (c ↦↓ d)))))
          (cong (_· W′) (↓-cong refl (sym (wk↓ (leR e) ηR (c ↦↓ d)))))
          (app↓ k dc dd (Bound-wk e bd)
            (renameᵗᵐ-preserves-Value (emb (leL e)) v)
            (renameᵗᵐ-preserves-Value (emb (leR e)) v′) u u′
            (𝒱-cong {w = w₁} {A = A ⇒ B} (ρᴺ-↑ e ηL ηR) refl refl
              (mono𝒱 (suc k) e (ρᴺ ηL ηR) (A ⇒ B) h))
            (𝒱-cong (ρᴺ-↑ e ηL ηR) refl refl hW)))

  all↑𝒱 : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A B : Ty (suc Δ)} {c : Conv↑ (suc Δ) A B}
    → store-lift Σ ⊢↑ c → Bound w ηL ηR Σ
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w (ρᴺ ηL ηR) (`∀ A) V V′
    → 𝒱 k w (ρᴺ ηL ηR) (`∀ B) (V ↑ rename↑ (toRenameᵗ ηL) (`∀↑ c))
        (V′ ↑ rename↑ (toRenameᵗ ηR) (`∀↑ c))
  all↑𝒱 zero dc bd v v′ h = tt
  all↑𝒱 (suc k) {ηL = ηL} {ηR} {A = A} {B} {c} dc bd {V} {V′} v v′ h =
    all↑𝒱 k dc (Bound-⌊⌋ bd) v v′ (𝒱-down (`∀ A) h)
    , up (λ {m₁} {n₁} w₁ e T T′ R κ →
        ℰ-cong (cong (_,ᴵ sem T T′ R κ) (sym (ρᴺ-↑ e ηL ηR)))
          (cong₂ (λ N C → N ⦂∀ C [ T ])
            (↑-cong refl (sym (wk↑ (leL e) ηL (`∀↑ c))))
            (cong (λ ρ′ → substᵗ (extsᵗ (σL ρ′)) B)
              (sym (ρᴺ-↑ e ηL ηR))))
          (cong₂ (λ N C → N ⦂∀ C [ T′ ])
            (↑-cong refl (sym (wk↑ (leR e) ηR (`∀↑ c))))
            (cong (λ ρ′ → substᵗ (extsᵗ (σR ρ′)) B)
              (sym (ρᴺ-↑ e ηL ηR))))
          (inst↑ k dc (Bound-wk e bd)
            (renameᵗᵐ-preserves-Value (emb (leL e)) v)
            (renameᵗᵐ-preserves-Value (emb (leR e)) v′) T T′ R κ
            (𝒱-cong {w = w₁} {A = `∀ A} (ρᴺ-↑ e ηL ηR) refl refl
              (mono𝒱 (suc k) e (ρᴺ ηL ηR) (`∀ A) h))))

  all↓𝒱 : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    {Σ : TyStore Δ} {A B : Ty (suc Δ)} {c : Conv↓ (suc Δ) A B}
    → store-lift Σ ⊢↓ c → Bound w ηL ηR Σ
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w (ρᴺ ηL ηR) (`∀ A) V V′
    → 𝒱 k w (ρᴺ ηL ηR) (`∀ B) (V ↓ rename↓ (toRenameᵗ ηL) (`∀↓ c))
        (V′ ↓ rename↓ (toRenameᵗ ηR) (`∀↓ c))
  all↓𝒱 zero dc bd v v′ h = tt
  all↓𝒱 (suc k) {ηL = ηL} {ηR} {A = A} {B} {c} dc bd {V} {V′} v v′ h =
    all↓𝒱 k dc (Bound-⌊⌋ bd) v v′ (𝒱-down (`∀ A) h)
    , up (λ {m₁} {n₁} w₁ e T T′ R κ →
        ℰ-cong (cong (_,ᴵ sem T T′ R κ) (sym (ρᴺ-↑ e ηL ηR)))
          (cong₂ (λ N C → N ⦂∀ C [ T ])
            (↓-cong refl (sym (wk↓ (leL e) ηL (`∀↓ c))))
            (cong (λ ρ′ → substᵗ (extsᵗ (σL ρ′)) B)
              (sym (ρᴺ-↑ e ηL ηR))))
          (cong₂ (λ N C → N ⦂∀ C [ T′ ])
            (↓-cong refl (sym (wk↓ (leR e) ηR (`∀↓ c))))
            (cong (λ ρ′ → substᵗ (extsᵗ (σR ρ′)) B)
              (sym (ρᴺ-↑ e ηL ηR))))
          (inst↓ k dc (Bound-wk e bd)
            (renameᵗᵐ-preserves-Value (emb (leL e)) v)
            (renameᵗᵐ-preserves-Value (emb (leR e)) v′) T T′ R κ
            (𝒱-cong {w = w₁} {A = `∀ A} (ρᴺ-↑ e ηL ηR) refl refl
              (mono𝒱 (suc k) e (ρᴺ ηL ηR) (`∀ A) h))))

  inst↑ : ∀ k {m n} {w : World (suc k) m n} {ηL : Δ ↪ᵗ m}
    {ηR : Δ ↪ᵗ n} {Σ : TyStore Δ} {A B : Ty (suc Δ)}
    {c : Conv↑ (suc Δ) A B}
    → store-lift Σ ⊢↑ c → Bound w ηL ηR Σ
    → ∀ {V V′} → Value V → Value V′
    → (T : Ty m) (T′ : Ty n) (R : SemRel) (κ : Kripke R)
    → 𝒱 (suc k) w (ρᴺ ηL ηR) (`∀ A) V V′
    → ℰ (suc k) w (ρᴺ ηL ηR ,ᴵ sem T T′ R κ) B
        ((V ↑ rename↑ (toRenameᵗ ηL) (`∀↑ c))
           ⦂∀ substᵗ (extsᵗ (σL (ρᴺ ηL ηR))) B [ T ])
        ((V′ ↑ rename↑ (toRenameᵗ ηR) (`∀↑ c))
           ⦂∀ substᵗ (extsᵗ (σR (ρᴺ ηL ηR))) B [ T′ ])
  inst↑ k {ηL = ηL} {ηR} {B = B} {c} dc bd v v′ T T′ R κ h =
    instGen k T T′ R κ (reveal _) (reveal _)
      (reveal-∀-step v (annL ηL ηR B)) (reveal-∀-step v′ (annR ηL ηR B))
      (λ e₃ → Cont-cong k (frame↑ (rename↑-cong (keep-ext ηL) c))
                (frame↑ (rename↑-cong (keep-ext ηR) c))
                (contConv↑ k dc (Bound-lift e₃ (Bound-⌊⌋ bd))))
      h

  inst↓ : ∀ k {m n} {w : World (suc k) m n} {ηL : Δ ↪ᵗ m}
    {ηR : Δ ↪ᵗ n} {Σ : TyStore Δ} {A B : Ty (suc Δ)}
    {c : Conv↓ (suc Δ) A B}
    → store-lift Σ ⊢↓ c → Bound w ηL ηR Σ
    → ∀ {V V′} → Value V → Value V′
    → (T : Ty m) (T′ : Ty n) (R : SemRel) (κ : Kripke R)
    → 𝒱 (suc k) w (ρᴺ ηL ηR) (`∀ A) V V′
    → ℰ (suc k) w (ρᴺ ηL ηR ,ᴵ sem T T′ R κ) B
        ((V ↓ rename↓ (toRenameᵗ ηL) (`∀↓ c))
           ⦂∀ substᵗ (extsᵗ (σL (ρᴺ ηL ηR))) B [ T ])
        ((V′ ↓ rename↓ (toRenameᵗ ηR) (`∀↓ c))
           ⦂∀ substᵗ (extsᵗ (σR (ρᴺ ηL ηR))) B [ T′ ])
  inst↓ k {ηL = ηL} {ηR} {B = B} {c} dc bd v v′ T T′ R κ h =
    instGen k T T′ R κ (conceal _) (conceal _)
      (conceal-∀-step v (annL ηL ηR B)) (conceal-∀-step v′ (annR ηL ηR B))
      (λ e₃ → Cont-cong k (frame↓ (rename↓-cong (keep-ext ηL) c))
                (frame↓ (rename↓-cong (keep-ext ηR) c))
                (contConv↓ k dc (Bound-lift e₃ (Bound-⌊⌋ bd))))
      h
