module proof.LR.SubstLemma where

-- File Charter:
--   * The substitution lemma for the value relation (notes/logrel-dgg.md,
--     Section 6.9, item 4): relating at `p : A ⊑ B` under an
--     interpretation whose leaves read as the substitutes is relating at
--     the substituted derivation.
--   * First a renaming lemma: the value relation at a renamed derivation,
--     under an interpretation that agrees along the renaming, is the
--     value relation at the original.  The substitution lemma needs it
--     for the weakenings under binders.
--   * Then the substitution lemma for a substitution of derivations
--     (`proof.LR.PrecisionSubst`): the interpretations agree on the
--     types and, below a stage bound, at every variable, where the
--     entry of the first is the value relation of the second at the
--     substituted derivation.
--   * The lemma holds at positive stages.  At stage 0 a left-only
--     variable's guarded entry holds in `≻` while the relation at its
--     substitute may not; but the expression relation never needs a
--     value at stage 0 (`ℰᵍ-map⁺`): a value reached there took all the
--     counted steps.
--   * Both lemmas are one induction on the derivation and the stage,
--     mirroring `𝒱-resp`; each case gives both directions.  In the `∀`
--     clauses the new name's entry is the same on both sides
--     (notes/overview.md, "The type application's reveal"), so the
--     bound variable agrees by reflexivity.
--   * `envI-↑`: a descriptor over the interpretation's own entries, read
--     in a future world, is the transported interpretation.

open import Level using (_⊔_)
open import Data.Empty using (⊥-elim)
import Data.Fin as Fin
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _≤′_; ≤′-refl;
  ≤′-step; s≤s; z≤n)
open import Data.Nat.Properties using (≤′⇒≤; ≤-<-trans; <-trans;
  n<1+n; +-identityʳ; ≤-trans; <⇒≤)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂; map₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Vec using (Vec)
import Data.Vec as Vec
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import CastTerms using (Term; `_; ƛ_; _·_; Λ_; ν:=_∙_⟨_⟩; _•;
  $; _⊕[_]_; _⟨_⟩; blame)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Steps using (_—→^_[_]_; none)
open import Reduction using ([])
open import proof.TypeInTermSubst using (renameᵗ-id)
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone using (envI-transport)
open import proof.LR.PrecisionSubst

private
  variable
    Δ Δ′ Δ₁ Δ₁′ Δ₂ Δ₂′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- Logical equivalence
------------------------------------------------------------------------

infix 3 _⇔_

record _⇔_ {a b} (P : Set a) (Q : Set b) : Set (a ⊔ b) where
  constructor iff
  field
    to : P → Q
    from : Q → P

open _⇔_ public

⇔-id : ∀ {a} {P : Set a} → P ⇔ P
⇔-id = iff (λ r → r) (λ r → r)

⇔-trans : ∀ {a b c} {P : Set a} {Q : Set b} {R : Set c} → P ⇔ Q → Q ⇔ R → P ⇔ R
⇔-trans f g = iff (λ r → to g (to f r)) (λ r → from f (from g r))

⇔-sym : ∀ {a b} {P : Set a} {Q : Set b} → P ⇔ Q → Q ⇔ P
⇔-sym f = iff (from f) (to f)

×-⇔ : ∀ {a b c d} {P : Set a} {P′ : Set b} {Q : Set c} {Q′ : Set d}
  → P ⇔ P′ → Q ⇔ Q′ → (P × Q) ⇔ (P′ × Q′)
×-⇔ f g = iff (λ r → to f (proj₁ r) , to g (proj₂ r))
  (λ r → from f (proj₁ r) , from g (proj₂ r))

entry-⇔ : ∀ d n w {l l′ : Entry (ΔL w) (ΔR w)} → l ≡ l′
  → ∀ {Vl Vr} → entry d n w l Vl Vr ⇔ entry d n w l′ Vl Vr
entry-⇔ d n w eq = iff (entry-≡ d n w eq) (entry-≡ d n w (sym eq))

------------------------------------------------------------------------
-- Types
------------------------------------------------------------------------

substᵗ-∘ : ∀ {Δ₁ Δ₂ Δ₃} (τ : Δ₂ ⇒ˢ Δ₃) (σ : Δ₁ ⇒ˢ Δ₂) (A : Ty Δ₁)
  → substᵗ τ (substᵗ σ A) ≡ substᵗ (λ X → substᵗ τ (σ X)) A
substᵗ-∘ τ σ (＇ X) = refl
substᵗ-∘ τ σ (‵ ι) = refl
substᵗ-∘ τ σ ★ = refl
substᵗ-∘ τ σ (A ⇒ B)
  rewrite substᵗ-∘ τ σ A | substᵗ-∘ τ σ B = refl
substᵗ-∘ τ σ (`∀ A) = cong `∀
  (trans (substᵗ-∘ (extsᵗ τ) (extsᵗ σ) A) (substᵗ-cong A exts-comp))
  where
  exts-comp : ∀ X
    → substᵗ (extsᵗ τ) (extsᵗ σ X) ≡ extsᵗ (λ Y → substᵗ τ (σ Y)) X
  exts-comp Fin.zero = refl
  exts-comp (Fin.suc X) = substᵗ-shift τ (σ X)

•ˢ-shift : ∀ (T : Ty Δ′) (σ : Δ ⇒ˢ Δ′) (A : Ty Δ)
  → substᵗ (T •ˢ σ) (⇑ᵗ A) ≡ substᵗ σ A
•ˢ-shift T σ A =
  trans (substᵗ-rename (T •ˢ σ) Fin.suc A) (substᵗ-cong A (λ X → refl))

-- stage bounds
below : ∀ {a b N} → a ≤′ b → b < N → a < N
below le lt = ≤-<-trans (≤′⇒≤ le) lt

pred< : ∀ {k N} → suc k < N → k < N
pred< {k} lt = <-trans (n<1+n k) lt

------------------------------------------------------------------------
-- Stage zero
------------------------------------------------------------------------

-- the expression relation holds at stage 0: every term runs 0 steps
ℰᵍ-zero : ∀ d w {VR : VRel zero w} {Ml Mr} → ℰᵍ d zero w VR Ml Mr
ℰᵍ-zero ≺ w {Ml = Ml} = inj₁ (_ , [] , Ml , none)
ℰᵍ-zero ≻ w {Mr = Mr} = inj₁ (_ , [] , Mr , none)

ℰᵍ-pos : ∀ d n w {VR : VRel n w} {Ml Mr}
  → (0 < n → ℰᵍ d n w VR Ml Mr) → ℰᵍ d n w VR Ml Mr
ℰᵍ-pos d zero w f = ℰᵍ-zero d w
ℰᵍ-pos d (suc n) w f = f (s≤s z≤n)

-- so the value relations need to agree at positive stages only: a
-- value reached at stage 0 took all the counted steps, and those steps
-- are the first disjunct
ℰᵍ-map⁺ : ∀ d n w {VR VR′ : VRel n w}
  → (∀ {n′} (le : n′ ≤′ n) → 0 < n′ → ∀ w′ (e : w′ ⊒ w) V V′
       → VR le w′ e V V′ → VR′ le w′ e V V′)
  → ∀ {Ml Mr} → ℰᵍ d n w VR Ml Mr → ℰᵍ d n w VR′ Ml Mr
ℰᵍ-map⁺ ≺ n w f (inj₁ r) = inj₁ r
ℰᵍ-map⁺ ≺ n w f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map⁺ ≺ n w f (inj₂ (inj₂ (k , zero , le , ΔL′ , χsL , Vl , ΔR′ , χsR ,
    Vr , eq , sl , sr , vl , vr , a))) =
  inj₁ (ΔL′ , χsL , Vl ,
    subst (λ j → _ —→^ j [ χsL ] Vl) (trans (sym (+-identityʳ k)) eq) sl)
ℰᵍ-map⁺ ≺ n w f (inj₂ (inj₂ (k , suc m , le , ΔL′ , χsL , Vl , ΔR′ ,
    χsR , Vr , eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (k , suc m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok ,
    f le (s≤s z≤n) _ _ _ _ v))
ℰᵍ-map⁺ ≻ n w f (inj₁ r) = inj₁ r
ℰᵍ-map⁺ ≻ n w f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map⁺ ≻ n w f (inj₂ (inj₂ (k , zero , le , ΔL′ , χsL , Vl , ΔR′ , χsR ,
    Vr , eq , sl , sr , vl , vr , a))) =
  inj₁ (ΔR′ , χsR , Vr ,
    subst (λ j → _ —→^ j [ χsR ] Vr) (trans (sym (+-identityʳ k)) eq) sr)
ℰᵍ-map⁺ ≻ n w f (inj₂ (inj₂ (k , suc m , le , ΔL′ , χsL , Vl , ΔR′ ,
    χsR , Vr , eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (k , suc m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok ,
    f le (s≤s z≤n) _ _ _ _ v))

------------------------------------------------------------------------
-- Derivations moved along an equation of types
------------------------------------------------------------------------

𝒱-substR : ∀ d n {Ψ : Corr Δ Δ′} {A B₁ B₂} (eq : B₁ ≡ B₂)
    (s : Ψ ⊢ A ⊑ B₁) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n s w δ V V′ ⇔ 𝒱 d n (subst (λ C → Ψ ⊢ A ⊑ C) eq s) w δ V V′
𝒱-substR d n refl s w = ⇔-id

-- a paired variable
𝒱-XY : ∀ d n {Ψ : Corr Δ Δ′} {X Y} (x : Ψ ∋ X ↔ Y) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → entry d n w (leaf δ X) V V′ ⇔ 𝒱 d n (X⊑Y x) w δ V V′
𝒱-XY ≺ n x w = ⇔-id
𝒱-XY ≻ n x w = ⇔-id

-- a left-only variable
𝒱-X★ : ∀ d n {Ψ : Corr Δ Δ′} {X} (o : Ψ ∋ X only) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → entry d n w (leaf δ X) V V′ ⇔ 𝒱 d n (X⊑★ o) w δ V V′
𝒱-X★ ≺ n o w = ⇔-id
𝒱-X★ ≻ n o w = ⇔-id

------------------------------------------------------------------------
-- `≻` into `★` and `G`
------------------------------------------------------------------------

-- at a right type `★` and a positive stage, `≻` is `G`
𝒱≻★-G : ∀ k {Ψ : Corr Δ Δ′} {C} (q : Ψ ⊢ C ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → 𝒱 ≻ (suc k) q w δ Vl Vr ⇔ G (suc k) q w δ Vl Vr
𝒱≻★-G k ★⊑★ w = ⇔-id
𝒱≻★-G k (⇒⊑★ p₁ p₂) w = ⇔-id
𝒱≻★-G k ι⊑★ w = ⇔-id
𝒱≻★-G k (X⊑★ x) w = ⇔-id
𝒱≻★-G k (∀⊑ a z p) w = ⇔-id
𝒱≻★-G k (∀⊑★ p) w = ⇔-id
𝒱≻★-G k bot⊑★ w = ⇔-id
𝒱≻★-G k (∀⊑ᴸ y a z q) w = ⊥-elim (∀⊑ᴸ★⊥ z q)

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

record RenI {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′)
    (δ₁ : Interp Δ₁ Δ₁′ ΘL ΘR) (δ₂ : Interp Δ₂ Δ₂′ ΘL ΘR) : Set₁ where
  field
    rl≡ : ∀ X → δl δ₁ X ≡ δl δ₂ (ρl R X)
    rr≡ : ∀ Y → δr δ₁ Y ≡ δr δ₂ (ρr R Y)
    rleaf : ∀ X → leaf δ₁ X ≡ leaf δ₂ (ρl R X)

open RenI public

-- the right types agree along the renaming
ren-ty : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′) A′
    {δ₁ : Interp Δ₁ Δ₁′ ΘL ΘR} {δ₂ : Interp Δ₂ Δ₂′ ΘL ΘR}
  → RenI R δ₁ δ₂
  → substᵗ (δr δ₂) (renameᵗ (ρr R) A′) ≡ substᵗ (δr δ₁) A′
ren-ty R A′ {δ₂ = δ₂} h =
  trans (substᵗ-rename (δr δ₂) (ρr R) A′)
    (substᵗ-cong A′ (λ Y → sym (rr≡ h Y)))

module _ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} {R : CRen Ψ Ψ′}
    {δ₁ : Interp Δ₁ Δ₁′ ΘL ΘR} {δ₂ : Interp Δ₂ Δ₂′ ΘL ΘR} where

  RenI-transport : ∀ {ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
    → RenI R δ₁ δ₂ → RenI R (transportI σL σR δ₁) (transportI σL σR δ₂)
  rl≡ (RenI-transport σL σR h) X =
    cong (renameᵗ (toRenameᵗ σL)) (rl≡ h X)
  rr≡ (RenI-transport σL σR h) Y =
    cong (renameᵗ (toRenameᵗ σR)) (rr≡ h Y)
  rleaf (RenI-transport σL σR h) X = cong (renameEntry σL σR) (rleaf h X)

  RenI-extPair : ∀ {T T′} {l : Entry ΘL ΘR} → RenI R δ₁ δ₂
    → RenI (ext-pairᴿ R) (extPairI T T′ l δ₁) (extPairI T T′ l δ₂)
  rl≡ (RenI-extPair h) Fin.zero = refl
  rl≡ (RenI-extPair h) (Fin.suc X) = rl≡ h X
  rr≡ (RenI-extPair h) Fin.zero = refl
  rr≡ (RenI-extPair h) (Fin.suc Y) = rr≡ h Y
  rleaf (RenI-extPair h) Fin.zero = refl
  rleaf (RenI-extPair h) (Fin.suc X) = rleaf h X

  RenI-extOnly : ∀ {T} {l : Entry ΘL ΘR} → RenI R δ₁ δ₂
    → RenI (ext-onlyᴿ R) (extOnlyI T l δ₁) (extOnlyI T l δ₂)
  rl≡ (RenI-extOnly h) Fin.zero = refl
  rl≡ (RenI-extOnly h) (Fin.suc X) = rl≡ h X
  rr≡ (RenI-extOnly h) Y = rr≡ h Y
  rleaf (RenI-extOnly h) Fin.zero = refl
  rleaf (RenI-extOnly h) (Fin.suc X) = rleaf h X

  -- a dead variable's interpretation extends on the left only
  RenI-extDead : ∀ {T} {l : Entry ΘL ΘR} → RenI R δ₁ δ₂
    → RenI (ext-deadᴿ R) (extOnlyI T l δ₁) (extOnlyI T l δ₂)
  rl≡ (RenI-extDead h) Fin.zero = refl
  rl≡ (RenI-extDead h) (Fin.suc X) = rl≡ h X
  rr≡ (RenI-extDead h) Y = rr≡ h Y
  rleaf (RenI-extDead h) Fin.zero = refl
  rleaf (RenI-extDead h) (Fin.suc X) = rleaf h X

  -- a linked variable's interpretation extends on the left only
  RenI-extLink : ∀ {T Y} {l : Entry ΘL ΘR} → RenI R δ₁ δ₂
    → RenI (ext-linkᴿ R {Y}) (extOnlyI T l δ₁) (extOnlyI T l δ₂)
  rl≡ (RenI-extLink h) Fin.zero = refl
  rl≡ (RenI-extLink h) (Fin.suc X) = rl≡ h X
  rr≡ (RenI-extLink h) Y = rr≡ h Y
  rleaf (RenI-extLink h) Fin.zero = refl
  rleaf (RenI-extLink h) (Fin.suc X) = rleaf h X

RenI-↑ : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} {R : CRen Ψ Ψ′}
    {w w′ : World} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → RenI R δ₁ δ₂ → (e : w′ ⊒ w) → RenI R (δ₁ ↑ᴵ e) (δ₂ ↑ᴵ e)
RenI-↑ h e = RenI-transport (ρL e) (ρR e) h

-- the weakenings, after a transport
module _ {Ψ : Corr Δ Δ′} {ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
    {δ : Interp Δ Δ′ ΘL ΘR} where

  RenI-wkPair : ∀ {T T′} {l : Entry ΘL ΘR}
    → RenI (wk-pairᴿ {Ψ = Ψ}) (transportI σL σR δ)
        (transportI σL σR (extPairI T T′ l δ))
  rl≡ RenI-wkPair X = refl
  rr≡ RenI-wkPair Y = refl
  rleaf RenI-wkPair X = refl

  RenI-wkOnly : ∀ {T} {l : Entry ΘL ΘR}
    → RenI (wk-onlyᴿ {Ψ = Ψ}) (transportI σL σR δ)
        (transportI σL σR (extOnlyI T l δ))
  rl≡ RenI-wkOnly X = refl
  rr≡ RenI-wkOnly Y = refl
  rleaf RenI-wkOnly X = refl

  RenI-wkDead : ∀ {T} {l : Entry ΘL ΘR}
    → RenI (wk-deadᴿ {Ψ = Ψ}) (transportI σL σR δ)
        (transportI σL σR (extOnlyI T l δ))
  rl≡ RenI-wkDead X = refl
  rr≡ RenI-wkDead Y = refl
  rleaf RenI-wkDead X = refl

  RenI-wkLink : ∀ {T Y} {l : Entry ΘL ΘR}
    → RenI (wk-linkᴿ {Ψ = Ψ} {Y = Y}) (transportI σL σR δ)
        (transportI σL σR (extOnlyI T l δ))
  rl≡ RenI-wkLink X = refl
  rr≡ RenI-wkLink Y = refl
  rleaf RenI-wkLink X = refl

-- the ground a left-only `∀`'s body predicts, under renaming
injOf-ren : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′) {A B}
    (p : Ψ ⊢ A ⊑ B) {Θ} {V : Term Θ}
  → injOf p V ⇔ injOf (renᵖ R p) V
injOf-ren R ★⊑★ = ⇔-id
injOf-ren R ι⊑ι = ⇔-id
injOf-ren R (X⊑Y x) = ⇔-id
injOf-ren R (⇒⊑⇒ p q) = ⇔-id
injOf-ren R (∀⊑∀ p) = ⇔-id
injOf-ren R (⇒⊑★ p q) = ⇔-id
injOf-ren R ι⊑★ = ⇔-id
injOf-ren R (X⊑★ x) = ⇔-id
injOf-ren R (∀⊑ a z p) {V = V} = injOf-ren (ext-onlyᴿ R) p {V = V}
injOf-ren R (∀⊑★ p) = ⇔-id
injOf-ren R (∀⊑ᴸ y a z p) = ⇔-id
injOf-ren R bot-elim = ⇔-id
injOf-ren R bot⊑★ = ⇔-id

mutual
  𝒱-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′)
      {A B} (p : Ψ ⊢ A ⊑ B) w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → 𝒱 d n p w δ₁ Vl Vr ⇔ 𝒱 d n (renᵖ R p) w δ₂ Vl Vr
  𝒱-ren ≺ n R ★⊑★ w h = ⇔-id
  𝒱-ren ≻ n R ★⊑★ w h = G-ren n R ★⊑★ w h
  𝒱-ren ≺ n R ι⊑ι w h = ⇔-id
  𝒱-ren ≻ n R ι⊑ι w h = ⇔-id
  𝒱-ren ≺ n R (X⊑Y {X = X} x) w h = entry-⇔ ≺ n w (rleaf h X)
  𝒱-ren ≻ n R (X⊑Y {X = X} x) w h = entry-⇔ ≻ n w (rleaf h X)
  𝒱-ren ≺ n R (⇒⊑⇒ p q) w h = funRel-ren ≺ n R p q w h
  𝒱-ren ≻ n R (⇒⊑⇒ p q) w h = funRel-ren ≻ n R p q w h
  𝒱-ren ≺ n R (∀⊑∀ p) w h = allPair-ren ≺ n R p w h
  𝒱-ren ≻ n R (∀⊑∀ p) w h = allPair-ren ≻ n R p w h
  𝒱-ren ≺ n R (⇒⊑★ p q) w h = funStar-ren ≺ n R p q w h
  𝒱-ren ≻ n R (⇒⊑★ p q) w h = G-ren n R (⇒⊑★ p q) w h
  𝒱-ren ≺ n R ι⊑★ w h = ⇔-id
  𝒱-ren ≻ n R ι⊑★ w h = G-ren n R ι⊑★ w h
  𝒱-ren ≺ n R (X⊑★ {X = X} x) w h = entry-⇔ ≺ n w (rleaf h X)
  𝒱-ren ≻ n R (X⊑★ {X = X} x) w h = entry-⇔ ≻ n w (rleaf h X)
  𝒱-ren ≺ n R (∀⊑ {B = ★} a z p) w h =
    ×-⇔ (injOf-ren (ext-onlyᴿ R) p) (allOnly-ren ≺ n R p w h)
  𝒱-ren ≺ n R (∀⊑ {B = ＇ Y} a z p) w h = allOnly-ren ≺ n R p w h
  𝒱-ren ≺ n R (∀⊑ {B = ‵ ι} a z p) w h = allOnly-ren ≺ n R p w h
  𝒱-ren ≺ n R (∀⊑ {B = B ⇒ C} a z p) w h = allOnly-ren ≺ n R p w h
  𝒱-ren ≺ n R (∀⊑ {B = `∀ B} a z p) w h = allOnly-ren ≺ n R p w h
  𝒱-ren ≻ n R (∀⊑ {B = ★} a z p) w h = G-ren n R (∀⊑ a z p) w h
  𝒱-ren ≻ n R (∀⊑ {B = ＇ Y} a z p) w h = allOnly-ren ≻ n R p w h
  𝒱-ren ≻ n R (∀⊑ {B = ‵ ι} a z p) w h = allOnly-ren ≻ n R p w h
  𝒱-ren ≻ n R (∀⊑ {B = B ⇒ C} a z p) w h = allOnly-ren ≻ n R p w h
  𝒱-ren ≻ n R (∀⊑ {B = `∀ B} a z p) w h = allOnly-ren ≻ n R p w h
  𝒱-ren ≺ n R (∀⊑★ p) w h = allDeadStar-ren ≺ n R p w h
  𝒱-ren ≻ n R (∀⊑★ p) w h = G-ren n R (∀⊑★ p) w h
  𝒱-ren ≺ n R (∀⊑ᴸ y a z p) w h = allLink-ren ≺ n R p w h
  𝒱-ren ≻ n R (∀⊑ᴸ y a z p) w h = allLink-ren ≻ n R p w h
  𝒱-ren ≺ n R bot-elim w h = iff (λ ()) (λ ())
  𝒱-ren ≻ n R bot-elim w h = iff (λ ()) (λ ())
  𝒱-ren ≺ n R bot⊑★ w h = iff (λ ()) (λ ())
  𝒱-ren ≻ n R bot⊑★ w h = iff (λ ()) (λ ())

  𝒱≤-ren : ∀ d {n′ n} (le : n′ ≤′ n) {Ψ : Corr Δ₁ Δ₁′}
      {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′) {A B} (p : Ψ ⊢ A ⊑ B) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → 𝒱≤ d le p w δ₁ Vl Vr ⇔ 𝒱≤ d le (renᵖ R p) w δ₂ Vl Vr
  𝒱≤-ren d {n′} ≤′-refl R p w h = 𝒱-ren d n′ R p w h
  𝒱≤-ren d (≤′-step le) R p w h = 𝒱≤-ren d le R p w h

  G-ren : ∀ n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′)
      {A} (p : Ψ ⊢ A ⊑ ★) w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → G n p w δ₁ Vl Vr ⇔ G n (renᵖ R p) w δ₂ Vl Vr
  G-ren zero R p w h = ⇔-id
  G-ren (suc k) R ★⊑★ w h = ⇔-id
  G-ren (suc k) R (⇒⊑★ p q) w h = funStar-ren ≻ k R p q w h
  G-ren (suc k) R ι⊑★ w h = ⇔-id
  G-ren (suc k) R (X⊑★ {X = X} x) w h = entry-⇔ ≻ (suc k) w (rleaf h X)
  G-ren (suc k) R (∀⊑ a z p) w h =
    ×-⇔ (injOf-ren (ext-onlyᴿ R) p) (allOnlyG-ren ≻ (suc k) R p w h)
  G-ren (suc k) R (∀⊑★ p) w h = allDeadStar-ren ≻ k R p w h
  G-ren (suc k) R bot⊑★ w h = iff (λ ()) (λ ())
  G-ren (suc k) R (∀⊑ᴸ y a z p) w h = ⊥-elim (∀⊑ᴸ★⊥ z p)

  Gᵇ-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′)
      {A} (p : Ψ ⊢ A ⊑ ★) w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → Gᵇ d n p w δ₁ Vl Vr ⇔ Gᵇ d n (renᵖ R p) w δ₂ Vl Vr
  Gᵇ-ren d zero R p w h = ⇔-id
  Gᵇ-ren d (suc k) R (⇒⊑★ p q) w h = funStar-ren d k R p q w h
  Gᵇ-ren d (suc k) R (∀⊑ a z p) w h =
    ×-⇔ (injOf-ren (ext-onlyᴿ R) p) (allOnlyG-ren d (suc k) R p w h)
  Gᵇ-ren d (suc k) R (∀⊑★ p) w h = allDeadStar-ren d k R p w h
  Gᵇ-ren d (suc k) R ★⊑★ w h = iff (λ ()) (λ ())
  Gᵇ-ren d (suc k) R ι⊑★ w h = iff (λ ()) (λ ())
  Gᵇ-ren d (suc k) R (X⊑★ x) w h = iff (λ ()) (λ ())
  Gᵇ-ren d (suc k) R bot⊑★ w h = iff (λ ()) (λ ())
  Gᵇ-ren d (suc k) R (∀⊑ᴸ y a z p) w h = ⊥-elim (∀⊑ᴸ★⊥ z p)

  Gᵇ≤-ren : ∀ d {n′ n} (le : n′ ≤′ n) {Ψ : Corr Δ₁ Δ₁′}
      {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′) {A} (p : Ψ ⊢ A ⊑ ★) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → Gᵇ≤ d le p w δ₁ Vl Vr ⇔ Gᵇ≤ d le (renᵖ R p) w δ₂ Vl Vr
  Gᵇ≤-ren d {n′} ≤′-refl R p w h = Gᵇ-ren d n′ R p w h
  Gᵇ≤-ren d (≤′-step le) R p w h = Gᵇ≤-ren d le R p w h

  allOnlyG-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (R : CRen Ψ Ψ′) {A} (p : only Ψ ⊢ A ⊑ ★) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → allOnlyG d n p w δ₁ Vl Vr
        ⇔ allOnlyG d n (renᵖ (ext-onlyᴿ R) p) w δ₂ Vl Vr
  allOnlyG-ren d zero R p w h = ⇔-id
  allOnlyG-ren d (suc k) R p w h =
    iff (λ r e le no →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               to (Gᵇ≤-ren d (≤′-trans le′ le) (ext-onlyᴿ R) p w″
                    (hO e no e′)))
             ) (r e le no))
        (λ r e le no →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               from (Gᵇ≤-ren d (≤′-trans le′ le) (ext-onlyᴿ R) p w″
                      (hO e no e′)))
             ) (r e le no))
    where
    hO = λ {w′} (e : w′ ⊒ w) no {t} {w″} (e′ : w″ ⊒ onlyW w′ no t) →
      RenI-↑ (RenI-extOnly (RenI-↑ (RenI-↑ h e) (onlyW⊒ w′ no t))) e′

  funRel-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (R : CRen Ψ Ψ′)
      {A A′ B B′} (p : Ψ ⊢ A ⊑ A′) (q : Ψ ⊢ B ⊑ B′) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → funRel d n p q w δ₁ Vl Vr
        ⇔ funRel d n (renᵖ R p) (renᵖ R q) w δ₂ Vl Vr
  funRel-ren d n R {A′ = A′} p q w h =
    iff (λ r e le Wl Wr vl vr a t →
           ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               to (𝒱≤-ren d (≤′-trans le′ le) R q w″
                    (RenI-↑ (RenI-↑ h e) e′)))
             (r e le Wl Wr vl vr (from (𝒱≤-ren d le R p _ (RenI-↑ h e)) a)
               (Typedᴿ-≡ (ren-ty R A′ (RenI-↑ h e)) t)))
        (λ r e le Wl Wr vl vr a t →
           ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               from (𝒱≤-ren d (≤′-trans le′ le) R q w″
                      (RenI-↑ (RenI-↑ h e) e′)))
             (r e le Wl Wr vl vr (to (𝒱≤-ren d le R p _ (RenI-↑ h e)) a)
               (Typedᴿ-≡ (sym (ren-ty R A′ (RenI-↑ h e))) t)))

  funStar-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (R : CRen Ψ Ψ′) {A B} (p : Ψ ⊢ A ⊑ ★) (q : Ψ ⊢ B ⊑ ★) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → funStar d n p q w δ₁ Vl Vr
        ⇔ funStar d n (renᵖ R p) (renᵖ R q) w δ₂ Vl Vr
  funStar-ren d n R p q w h {Vr = ` x} = iff (λ ()) (λ ())
  funStar-ren d n R p q w h {Vr = ƛ M} = iff (λ ()) (λ ())
  funStar-ren d n R p q w h {Vr = L · M} = iff (λ ()) (λ ())
  funStar-ren d n R p q w h {Vr = Λ M} = iff (λ ()) (λ ())
  funStar-ren d n R p q w h {Vr = ν:= T ∙ L ⟨ c ⟩} = iff (λ ()) (λ ())
  funStar-ren d n R p q w h {Vr = V •} = iff (λ ()) (λ ())
  funStar-ren d n R p q w h {Vr = $ κ} = iff (λ ()) (λ ())
  funStar-ren d n R p q w h {Vr = L ⊕[ op ] M} = iff (λ ()) (λ ())
  funStar-ren d n R p q w h {Vr = Wr ⟨ c ⟩} =
    iff (λ r → proj₁ r , to (funRel-ren d n R p q w h) (proj₂ r))
        (λ r → proj₁ r , from (funRel-ren d n R p q w h) (proj₂ r))
  funStar-ren d n R p q w h {Vr = blame} = iff (λ ()) (λ ())

  allPair-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (R : CRen Ψ Ψ′) {A B} (p : pair Ψ ⊢ A ⊑ B) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → allPair d n p w δ₁ Vl Vr
        ⇔ allPair d n (renᵖ (ext-pairᴿ R) p) w δ₂ Vl Vr
  allPair-ren d n R p w h =
    iff (λ r e le np →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               to (𝒱≤-ren d (≤′-trans le′ le) (ext-pairᴿ R) p w″
                    (hP e np e′)))
             ) (r e le np))
        (λ r e le np →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               from (𝒱≤-ren d (≤′-trans le′ le) (ext-pairᴿ R) p w″
                      (hP e np e′)))
             ) (r e le np))
    where
    hP = λ {w′} (e : w′ ⊒ w) np {t} {w″} (e′ : w″ ⊒ pairW w′ np t) →
      RenI-↑ (RenI-extPair (RenI-↑ (RenI-↑ h e) (pairW⊒ w′ np t))) e′

  allOnly-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (R : CRen Ψ Ψ′) {A B} (p : only Ψ ⊢ A ⊑ B) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → allOnly d n p w δ₁ Vl Vr
        ⇔ allOnly d n (renᵖ (ext-onlyᴿ R) p) w δ₂ Vl Vr
  allOnly-ren d n R p w h =
    iff (λ r e le no →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               to (𝒱≤-ren d (≤′-trans le′ le) (ext-onlyᴿ R) p w″
                    (hO e no e′)))
             ) (r e le no))
        (λ r e le no →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               from (𝒱≤-ren d (≤′-trans le′ le) (ext-onlyᴿ R) p w″
                      (hO e no e′)))
             ) (r e le no))
    where
    hO = λ {w′} (e : w′ ⊒ w) no {t} {w″} (e′ : w″ ⊒ onlyW w′ no t) →
      RenI-↑ (RenI-extOnly (RenI-↑ (RenI-↑ h e) (onlyW⊒ w′ no t))) e′

  allLink-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (R : CRen Ψ Ψ′) {A B Y} (p : link Y Ψ ⊢ A ⊑ B) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → allLink d n Y p w δ₁ Vl Vr
        ⇔ allLink d n (ρr R Y) (renᵖ (ext-linkᴿ R) p) w δ₂ Vl Vr
  allLink-ren d n R {Y = Y} p w h =
    iff (λ r e le nl →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               to (𝒱≤-ren d (≤′-trans le′ le) (ext-linkᴿ R) p w″
                    (hL e (entryᴸ nl) e′)))
             ) (r e le (NewLink-≡ (sym (rr≡ (RenI-↑ h e) Y)) nl)))
        (λ r e le nl →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               from (𝒱≤-ren d (≤′-trans le′ le) (ext-linkᴿ R) p w″
                      (hL e (entryᴸ nl) e′)))
             ) (r e le (NewLink-≡ (rr≡ (RenI-↑ h e) Y) nl)))
    where
    hL = λ {w′} (e : w′ ⊒ w) l {t} {w″} (e′ : w″ ⊒ leftW w′ t) →
      RenI-↑ (RenI-extLink {l = l} (RenI-↑ (RenI-↑ h e) (leftW⊒ w′ t))) e′

  allDead-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (R : CRen Ψ Ψ′) {A} (p : dead Ψ ⊢ A ⊑ ★) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → allDead d n p w δ₁ Vl Vr
        ⇔ allDead d n (renᵖ (ext-deadᴿ R) p) w δ₂ Vl Vr
  allDead-ren d n R p w h =
    iff (λ r e le np →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               to (𝒱≤-ren d (≤′-trans le′ le) (ext-deadᴿ R) p w″
                    (hD e np e′)))
             ) (r e le np))
        (λ r e le np →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               from (𝒱≤-ren d (≤′-trans le′ le) (ext-deadᴿ R) p w″
                      (hD e np e′)))
             ) (r e le np))
    where
    hD = λ {w′} (e : w′ ⊒ w) np {t} {w″} (e′ : w″ ⊒ pairW w′ np t) →
      RenI-↑ (RenI-extDead (RenI-↑ (RenI-↑ h e) (pairW⊒ w′ np t))) e′

  allDeadStar-ren : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (R : CRen Ψ Ψ′) {A} (p : dead Ψ ⊢ A ⊑ ★) w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → RenI R δ₁ δ₂
    → ∀ {Vl Vr} → allDeadStar d n p w δ₁ Vl Vr
        ⇔ allDeadStar d n (renᵖ (ext-deadᴿ R) p) w δ₂ Vl Vr
  allDeadStar-ren d n R p w h {Vr = ` x} = iff (λ ()) (λ ())
  allDeadStar-ren d n R p w h {Vr = ƛ M} = iff (λ ()) (λ ())
  allDeadStar-ren d n R p w h {Vr = L · M} = iff (λ ()) (λ ())
  allDeadStar-ren d n R p w h {Vr = Λ M} = iff (λ ()) (λ ())
  allDeadStar-ren d n R p w h {Vr = ν:= T ∙ L ⟨ c ⟩} = iff (λ ()) (λ ())
  allDeadStar-ren d n R p w h {Vr = V •} = iff (λ ()) (λ ())
  allDeadStar-ren d n R p w h {Vr = $ κ} = iff (λ ()) (λ ())
  allDeadStar-ren d n R p w h {Vr = L ⊕[ op ] M} = iff (λ ()) (λ ())
  allDeadStar-ren d n R p w h {Vr = Wr ⟨ c ⟩} =
    iff (λ r → proj₁ r , to (allDead-ren d n R p w h) (proj₂ r))
        (λ r → proj₁ r , from (allDead-ren d n R p w h) (proj₂ r))
  allDeadStar-ren d n R p w h {Vr = blame} = iff (λ ()) (λ ())

------------------------------------------------------------------------
-- Substitution
------------------------------------------------------------------------

record SubI {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′)
    (d : Dir) (N : ℕ) (w : World)
    (δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)) (δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w))
    : Set₁ where
  field
    sl≡ : ∀ X → δl δ₁ X ≡ substᵗ (δl δ₂) (σl S X)
    sr≡ : ∀ Y → δr δ₁ Y ≡ substᵗ (δr δ₂) (σr S Y)
    sonly : ∀ {X} (x : Ψ ∋ X only) {w′} (e : w′ ⊒ w) {k} → 0 < k → k < N
      → ∀ {Vl Vr} → entry d k w′ (leaf (δ₁ ↑ᴵ e) X) Vl Vr
          ⇔ 𝒱 d k (σo S x) w′ (δ₂ ↑ᴵ e) Vl Vr
    spair : ∀ {X Y} (x : Ψ ∋ X ↔ Y) {w′} (e : w′ ⊒ w) {k} → k < N
      → ∀ {Vl Vr} → entry d k w′ (leaf (δ₁ ↑ᴵ e) X) Vl Vr
          ⇔ 𝒱 d k (σ↔ S x) w′ (δ₂ ↑ᴵ e) Vl Vr

open SubI public

-- the right types agree along the substitution
subst-ty : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′) A′
    {d N w} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → SubI S d N w δ₁ δ₂
  → substᵗ (δr δ₂) (substᵗ (σr S) A′) ≡ substᵗ (δr δ₁) A′
subst-ty S A′ {δ₂ = δ₂} h =
  trans (substᵗ-∘ (δr δ₂) (σr S) A′)
    (substᵗ-cong A′ (λ Y → sym (sr≡ h Y)))

module _ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} {S : PSub Ψ Ψ′} {d N}
    {w : World} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} where

  SubI-↑ : ∀ {w′} → SubI S d N w δ₁ δ₂ → (e : w′ ⊒ w)
    → SubI S d N w′ (δ₁ ↑ᴵ e) (δ₂ ↑ᴵ e)
  sl≡ (SubI-↑ h e) X =
    trans (cong (renameᵗ (toRenameᵗ (ρL e))) (sl≡ h X))
      (renameᵗ-subst (toRenameᵗ (ρL e)) (δl δ₂) (σl S X))
  sr≡ (SubI-↑ h e) Y =
    trans (cong (renameᵗ (toRenameᵗ (ρR e))) (sr≡ h Y))
      (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ₂) (σr S Y))
  sonly (SubI-↑ h e) {X = X} x e′ {k} pos lt =
    iff (λ r →
           𝒱-resp d k (σo S x) _ (≈ᴵ-sym (↑ᴵ-trans δ₂ e′ e))
             (to (sonly h x (⊒-trans e′ e) pos lt)
               (entry-≡ d k _ (leaf≡ (↑ᴵ-trans δ₁ e′ e) X) r)))
        (λ r →
           entry-≡ d k _ (sym (leaf≡ (↑ᴵ-trans δ₁ e′ e) X))
             (from (sonly h x (⊒-trans e′ e) pos lt)
               (𝒱-resp d k (σo S x) _ (↑ᴵ-trans δ₂ e′ e) r)))
  spair (SubI-↑ h e) {X = X} x e′ {k} lt =
    iff (λ r →
           𝒱-resp d k (σ↔ S x) _ (≈ᴵ-sym (↑ᴵ-trans δ₂ e′ e))
             (to (spair h x (⊒-trans e′ e) lt)
               (entry-≡ d k _ (leaf≡ (↑ᴵ-trans δ₁ e′ e) X) r)))
        (λ r →
           entry-≡ d k _ (sym (leaf≡ (↑ᴵ-trans δ₁ e′ e) X))
             (from (spair h x (⊒-trans e′ e) lt)
               (𝒱-resp d k (σ↔ S x) _ (↑ᴵ-trans δ₂ e′ e) r)))

  SubI-extPair : ∀ {T T′} (l : Entry (ΔL w) (ΔR w)) → SubI S d N w δ₁ δ₂
    → SubI (exts-pairˢ S) d N w (extPairI T T′ l δ₁) (extPairI T T′ l δ₂)
  sl≡ (SubI-extPair l h) Fin.zero = refl
  sl≡ (SubI-extPair {T = T} l h) (Fin.suc X) =
    trans (sl≡ h X) (sym (•ˢ-shift T (δl δ₂) (σl S X)))
  sr≡ (SubI-extPair l h) Fin.zero = refl
  sr≡ (SubI-extPair {T′ = T′} l h) (Fin.suc Y) =
    trans (sr≡ h Y) (sym (•ˢ-shift T′ (δr δ₂) (σr S Y)))
  sonly (SubI-extPair l h) (only-pair x) e {k} pos lt =
    ⇔-trans (sonly h x e pos lt)
      (𝒱-ren d k wk-pairᴿ (σo S x) _ (RenI-wkPair (ρL e) (ρR e)))
  spair (SubI-extPair l h) ↔-here e {k} lt = 𝒱-XY d k ↔-here _
  spair (SubI-extPair l h) (↔-pair x) e {k} lt =
    ⇔-trans (spair h x e lt)
      (𝒱-ren d k wk-pairᴿ (σ↔ S x) _ (RenI-wkPair (ρL e) (ρR e)))

  SubI-extOnly : ∀ {T} (l : Entry (ΔL w) (ΔR w)) → SubI S d N w δ₁ δ₂
    → SubI (exts-onlyˢ S) d N w (extOnlyI T l δ₁) (extOnlyI T l δ₂)
  sl≡ (SubI-extOnly l h) Fin.zero = refl
  sl≡ (SubI-extOnly {T = T} l h) (Fin.suc X) =
    trans (sl≡ h X) (sym (•ˢ-shift T (δl δ₂) (σl S X)))
  sr≡ (SubI-extOnly l h) Y = sr≡ h Y
  sonly (SubI-extOnly l h) only-here e {k} pos lt =
    𝒱-X★ d k only-here _
  sonly (SubI-extOnly l h) (only-only x) e {k} pos lt =
    ⇔-trans (sonly h x e pos lt)
      (⇔-trans (𝒱-ren d k wk-onlyᴿ (σo S x) _ (RenI-wkOnly (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-onlyᴿ (σo S x)) _))
  spair (SubI-extOnly l h) (↔-only x) e {k} lt =
    ⇔-trans (spair h x e lt)
      (⇔-trans (𝒱-ren d k wk-onlyᴿ (σ↔ S x) _ (RenI-wkOnly (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-onlyᴿ (σ↔ S x)) _))

  -- a dead variable's interpretation extends on the left only
  SubI-extDead : ∀ {T} (l : Entry (ΔL w) (ΔR w)) → SubI S d N w δ₁ δ₂
    → SubI (exts-deadˢ S) d N w (extOnlyI T l δ₁) (extOnlyI T l δ₂)
  sl≡ (SubI-extDead l h) Fin.zero = refl
  sl≡ (SubI-extDead {T = T} l h) (Fin.suc X) =
    trans (sl≡ h X) (sym (•ˢ-shift T (δl δ₂) (σl S X)))
  sr≡ (SubI-extDead l h) Y = sr≡ h Y
  sonly (SubI-extDead l h) (only-dead x) e {k} pos lt =
    ⇔-trans (sonly h x e pos lt)
      (⇔-trans (𝒱-ren d k wk-deadᴿ (σo S x) _ (RenI-wkDead (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-deadᴿ (σo S x)) _))
  spair (SubI-extDead l h) (↔-dead x) e {k} lt =
    ⇔-trans (spair h x e lt)
      (⇔-trans (𝒱-ren d k wk-deadᴿ (σ↔ S x) _ (RenI-wkDead (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-deadᴿ (σ↔ S x)) _))

  -- a linked variable's interpretation extends on the left only
  SubI-extLink : ∀ {T Y Y′} (eq : σr S Y ≡ ＇ Y′) (l : Entry (ΔL w) (ΔR w))
    → SubI S d N w δ₁ δ₂
    → SubI (exts-linkˢ S eq) d N w (extOnlyI T l δ₁) (extOnlyI T l δ₂)
  sl≡ (SubI-extLink eq l h) Fin.zero = refl
  sl≡ (SubI-extLink {T = T} eq l h) (Fin.suc X) =
    trans (sl≡ h X) (sym (•ˢ-shift T (δl δ₂) (σl S X)))
  sr≡ (SubI-extLink eq l h) Y = sr≡ h Y
  sonly (SubI-extLink eq l h) (only-link x) e {k} pos lt =
    ⇔-trans (sonly h x e pos lt)
      (⇔-trans (𝒱-ren d k wk-linkᴿ (σo S x) _ (RenI-wkLink (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-linkᴿ (σo S x)) _))
  spair (SubI-extLink eq l h) ↔-link-here e {k} lt =
    ⇔-trans (𝒱-XY d k ↔-link-here _)
      (𝒱-substR d k (sym eq) (X⊑Y ↔-link-here) _)
  spair (SubI-extLink eq l h) (↔-link x) e {k} lt =
    ⇔-trans (spair h x e lt)
      (⇔-trans (𝒱-ren d k wk-linkᴿ (σ↔ S x) _ (RenI-wkLink (ρL e) (ρR e)))
        (𝒱-substR d k (renameᵗ-id _) (renᵖ wk-linkᴿ (σ↔ S x)) _))

  -- a paired variable, read now
  var-⇔ : ∀ {X Y} (x : Ψ ∋ X ↔ Y) {n} → SubI S d N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → entry d n w (leaf δ₁ X) Vl Vr
        ⇔ 𝒱 d n (σ↔ S x) w δ₂ Vl Vr
  var-⇔ {X = X} x {n} h lt =
    iff (λ r →
           𝒱-resp d n (σ↔ S x) w (↑ᴵ-refl {w = w} δ₂)
             (to (spair h x (⊒-refl w) lt)
               (entry-≡ d n w (sym (leaf≡ (↑ᴵ-refl {w = w} δ₁) X)) r)))
        (λ r →
           entry-≡ d n w (leaf≡ (↑ᴵ-refl {w = w} δ₁) X)
             (from (spair h x (⊒-refl w) lt)
               (𝒱-resp d n (σ↔ S x) w (≈ᴵ-sym (↑ᴵ-refl {w = w} δ₂)) r)))

  -- a left-only variable, read now
  only-⇔ : ∀ {X} (x : Ψ ∋ X only) {n} → SubI S d N w δ₁ δ₂ → 0 < n
    → n < N → ∀ {Vl Vr} → entry d n w (leaf δ₁ X) Vl Vr
        ⇔ 𝒱 d n (σo S x) w δ₂ Vl Vr
  only-⇔ {X = X} x {n} h pos lt =
    iff (λ r →
           𝒱-resp d n (σo S x) w (↑ᴵ-refl {w = w} δ₂)
             (to (sonly h x (⊒-refl w) pos lt)
               (entry-≡ d n w (sym (leaf≡ (↑ᴵ-refl {w = w} δ₁) X)) r)))
        (λ r →
           entry-≡ d n w (leaf≡ (↑ᴵ-refl {w = w} δ₁) X)
             (from (sonly h x (⊒-refl w) pos lt)
               (𝒱-resp d n (σo S x) w (≈ᴵ-sym (↑ᴵ-refl {w = w} δ₂)) r)))

-- the ground a left-only `∀`'s body predicts, under substitution: a
-- body is not a variable
injOf-subst : ∀ {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′) {A B}
    → NonVar A → (p : Ψ ⊢ A ⊑ B) → ∀ {Θ} {V : Term Θ}
  → injOf p V ⇔ injOf (substᵖ S p) V
injOf-subst S nv ★⊑★ = ⇔-id
injOf-subst S nv ι⊑ι = ⇔-id
injOf-subst S () (X⊑Y x)
injOf-subst S nv (⇒⊑⇒ p q) = ⇔-id
injOf-subst S nv (∀⊑∀ p) = ⇔-id
injOf-subst S nv (⇒⊑★ p q) = ⇔-id
injOf-subst S nv ι⊑★ = ⇔-id
injOf-subst S () (X⊑★ x)
injOf-subst S nv (∀⊑ a z p) {V = V} = injOf-subst (exts-onlyˢ S) a p {V = V}
injOf-subst S nv (∀⊑★ p) = ⇔-id
injOf-subst {Ψ′ = Ψ′} S nv (∀⊑ᴸ {Y = Y} y a z p) {V = V} =
  injOf-substᴸ {V = V} (σrv S y)
  where
  injOf-substᴸ : ∀ {Θ} {V : Term Θ}
      (t : Σ[ Y′ ∈ _ ] (σr S Y ≡ ＇ Y′ × Ψ′ ∋ Y′ rv))
    → injOf (∀⊑ᴸ y a z p) V ⇔ injOf (substᵖᴸ S t a z p) V
  injOf-substᴸ (Y′ , eq , y′) = ⇔-id
injOf-subst S nv bot-elim = ⇔-id
injOf-subst S nv bot⊑★ = ⇔-id

mutual
  𝒱-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′)
      {A B} (p : Ψ ⊢ A ⊑ B) {N} w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → 0 < n → n < N
    → ∀ {Vl Vr} → 𝒱 d n p w δ₁ Vl Vr ⇔ 𝒱 d n (substᵖ S p) w δ₂ Vl Vr
  𝒱-subst ≺ n S ★⊑★ w h pos lt = ⇔-id
  𝒱-subst ≻ n S ★⊑★ w h pos lt = G-subst n S ★⊑★ w h lt
  𝒱-subst ≺ n S ι⊑ι w h pos lt = ⇔-id
  𝒱-subst ≻ n S ι⊑ι w h pos lt = ⇔-id
  𝒱-subst ≺ n S (X⊑Y x) w h pos lt = var-⇔ x h lt
  𝒱-subst ≻ n S (X⊑Y x) w h pos lt = var-⇔ x h lt
  𝒱-subst ≺ n S (⇒⊑⇒ p q) w h pos lt = funRel-subst ≺ n S p q w h lt
  𝒱-subst ≻ n S (⇒⊑⇒ p q) w h pos lt = funRel-subst ≻ n S p q w h lt
  𝒱-subst ≺ n S (∀⊑∀ p) w h pos lt = allPair-subst ≺ n S p w h lt
  𝒱-subst ≻ n S (∀⊑∀ p) w h pos lt = allPair-subst ≻ n S p w h lt
  𝒱-subst ≺ n S (⇒⊑★ p q) w h pos lt = funStar-subst ≺ n S p q w h lt
  𝒱-subst ≻ n S (⇒⊑★ p q) w h pos lt = G-subst n S (⇒⊑★ p q) w h lt
  𝒱-subst ≺ n S ι⊑★ w h pos lt = ⇔-id
  𝒱-subst ≻ n S ι⊑★ w h pos lt = G-subst n S ι⊑★ w h lt
  𝒱-subst ≺ n S (X⊑★ x) w h pos lt = only-⇔ x h pos lt
  𝒱-subst ≻ n S (X⊑★ x) w h pos lt = only-⇔ x h pos lt
  𝒱-subst ≺ n S (∀⊑ {B = ★} a z p) w h pos lt =
    ×-⇔ (injOf-subst (exts-onlyˢ S) a p) (allOnly-subst ≺ n S p w h lt)
  𝒱-subst ≺ n S (∀⊑ {B = ＇ Y} a z p) w h pos lt = ⊥-elim (∀⊑-var⊥ a z p)
  𝒱-subst ≺ n S (∀⊑ {B = ‵ ι} a z p) w h pos lt =
    allOnly-subst ≺ n S p w h lt
  𝒱-subst ≺ n S (∀⊑ {B = B ⇒ C} a z p) w h pos lt =
    allOnly-subst ≺ n S p w h lt
  𝒱-subst ≺ n S (∀⊑ {B = `∀ B} a z p) w h pos lt =
    allOnly-subst ≺ n S p w h lt
  𝒱-subst ≻ n S (∀⊑ {B = ★} a z p) w h pos lt = G-subst n S (∀⊑ a z p) w h lt
  𝒱-subst ≻ n S (∀⊑ {B = ＇ Y} a z p) w h pos lt = ⊥-elim (∀⊑-var⊥ a z p)
  𝒱-subst ≻ n S (∀⊑ {B = ‵ ι} a z p) w h pos lt =
    allOnly-subst ≻ n S p w h lt
  𝒱-subst ≻ n S (∀⊑ {B = B ⇒ C} a z p) w h pos lt =
    allOnly-subst ≻ n S p w h lt
  𝒱-subst ≻ n S (∀⊑ {B = `∀ B} a z p) w h pos lt =
    allOnly-subst ≻ n S p w h lt
  𝒱-subst ≺ n S (∀⊑★ p) w h pos lt = allDeadStar-subst ≺ n S p w h lt
  𝒱-subst ≻ n S (∀⊑★ p) w h pos lt = G-subst n S (∀⊑★ p) w h lt
  𝒱-subst ≺ n S (∀⊑ᴸ y a z p) w h pos lt =
    allLink-subst ≺ n S (σrv S y) a z y p w h lt
  𝒱-subst ≻ n S (∀⊑ᴸ y a z p) w h pos lt =
    allLink-subst ≻ n S (σrv S y) a z y p w h lt
  𝒱-subst ≺ n S bot-elim w h pos lt = iff (λ ()) (λ ())
  𝒱-subst ≻ n S bot-elim w h pos lt = iff (λ ()) (λ ())
  𝒱-subst ≺ n S bot⊑★ w h pos lt = iff (λ ()) (λ ())
  𝒱-subst ≻ n S bot⊑★ w h pos lt = iff (λ ()) (λ ())

  𝒱≤-subst : ∀ d {n′ n} (le : n′ ≤′ n) {Ψ : Corr Δ₁ Δ₁′}
      {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′) {A B} (p : Ψ ⊢ A ⊑ B) {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → 0 < n′ → n′ < N
    → ∀ {Vl Vr} → 𝒱≤ d le p w δ₁ Vl Vr ⇔ 𝒱≤ d le (substᵖ S p) w δ₂ Vl Vr
  𝒱≤-subst d {n′} ≤′-refl S p w h pos lt = 𝒱-subst d n′ S p w h pos lt
  𝒱≤-subst d (≤′-step le) S p w h pos lt = 𝒱≤-subst d le S p w h pos lt

  G-subst : ∀ n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′)
      {A} (p : Ψ ⊢ A ⊑ ★) {N} w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S ≻ N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → G n p w δ₁ Vl Vr ⇔ G n (substᵖ S p) w δ₂ Vl Vr
  G-subst zero S p w h lt = ⇔-id
  G-subst (suc k) S ★⊑★ w h lt = ⇔-id
  G-subst (suc k) S (⇒⊑★ p q) w h lt =
    funStar-subst ≻ k S p q w h (pred< lt)
  G-subst (suc k) S ι⊑★ w h lt = ⇔-id
  G-subst (suc k) S (X⊑★ x) w h lt =
    ⇔-trans (only-⇔ x h (s≤s z≤n) lt) (𝒱≻★-G k (σo S x) w)
  G-subst (suc k) S (∀⊑ a z p) w h lt =
    ×-⇔ (injOf-subst (exts-onlyˢ S) a p)
      (allOnlyG-subst ≻ (suc k) S a p w h (<⇒≤ lt))
  G-subst (suc k) S (∀⊑★ p) w h lt =
    allDeadStar-subst ≻ k S p w h (pred< lt)
  G-subst (suc k) S bot⊑★ w h lt = iff (λ ()) (λ ())
  G-subst (suc k) S (∀⊑ᴸ y a z p) w h lt = ⊥-elim (∀⊑ᴸ★⊥ z p)

  -- the body of a left-only `∀`, which is not a variable: at stage
  -- k + 1 it reads the entries at stage k only, so the substitution
  -- needs to hold up to k + 1 only (notes/logrel-dgg.md, F2)
  Gᵇ-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′)
      {A} → NonVar A → (p : Ψ ⊢ A ⊑ ★) → ∀ {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n ≤ N
    → ∀ {Vl Vr} → Gᵇ d n p w δ₁ Vl Vr ⇔ Gᵇ d n (substᵖ S p) w δ₂ Vl Vr
  Gᵇ-subst d zero S nv p w h lt = ⇔-id
  Gᵇ-subst d (suc k) S nv (⇒⊑★ p q) w h lt =
    funStar-subst d k S p q w h lt
  Gᵇ-subst d (suc k) S nv (∀⊑ a z p) w h lt =
    ×-⇔ (injOf-subst (exts-onlyˢ S) a p)
      (allOnlyG-subst d (suc k) S a p w h lt)
  Gᵇ-subst d (suc k) S nv (∀⊑★ p) w h lt =
    allDeadStar-subst d k S p w h lt
  Gᵇ-subst d (suc k) S nv ★⊑★ w h lt = iff (λ ()) (λ ())
  Gᵇ-subst d (suc k) S nv ι⊑★ w h lt = iff (λ ()) (λ ())
  Gᵇ-subst d (suc k) S () (X⊑★ x) w h lt
  Gᵇ-subst d (suc k) S nv bot⊑★ w h lt = iff (λ ()) (λ ())
  Gᵇ-subst d (suc k) S nv (∀⊑ᴸ y a z p) w h lt = ⊥-elim (∀⊑ᴸ★⊥ z p)

  Gᵇ≤-subst : ∀ d {n′ n} (le : n′ ≤′ n) {Ψ : Corr Δ₁ Δ₁′}
      {Ψ′ : Corr Δ₂ Δ₂′} (S : PSub Ψ Ψ′) {A} → NonVar A
    → (p : Ψ ⊢ A ⊑ ★) → ∀ {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n′ ≤ N
    → ∀ {Vl Vr} → Gᵇ≤ d le p w δ₁ Vl Vr ⇔ Gᵇ≤ d le (substᵖ S p) w δ₂ Vl Vr
  Gᵇ≤-subst d {n′} ≤′-refl S nv p w h lt = Gᵇ-subst d n′ S nv p w h lt
  Gᵇ≤-subst d (≤′-step le) S nv p w h lt = Gᵇ≤-subst d le S nv p w h lt

  allOnlyG-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (S : PSub Ψ Ψ′) {A} → NonVar A → (p : only Ψ ⊢ A ⊑ ★) → ∀ {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n ≤ N
    → ∀ {Vl Vr} → allOnlyG d n p w δ₁ Vl Vr
        ⇔ allOnlyG d n (substᵖ (exts-onlyˢ S) p) w δ₂ Vl Vr
  allOnlyG-subst d zero S nv p w h lt = ⇔-id
  allOnlyG-subst d (suc k) S nv p w h lt =
    iff (λ r e le no →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               to (Gᵇ≤-subst d (≤′-trans le′ le) (exts-onlyˢ S) nv p w″
                    (hO e no e′) (≤-trans (≤′⇒≤ (≤′-trans le′ le)) lt)))
             ) (r e le no))
        (λ r e le no →
           map₂ (ℰᵍ-map d _ _
             (λ le′ w″ e′ V V′ →
               from (Gᵇ≤-subst d (≤′-trans le′ le) (exts-onlyˢ S) nv p w″
                      (hO e no e′) (≤-trans (≤′⇒≤ (≤′-trans le′ le)) lt)))
             ) (r e le no))
    where
    hO = λ {w′} (e : w′ ⊒ w) no {t} {w″} (e′ : w″ ⊒ onlyW w′ no t) →
      SubI-↑ (SubI-extOnly (entryᴼ no)
        (SubI-↑ (SubI-↑ h e) (onlyW⊒ w′ no t))) e′

  funRel-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (S : PSub Ψ Ψ′) {A A′ B B′} (p : Ψ ⊢ A ⊑ A′) (q : Ψ ⊢ B ⊑ B′) {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → funRel d n p q w δ₁ Vl Vr
        ⇔ funRel d n (substᵖ S p) (substᵖ S q) w δ₂ Vl Vr
  funRel-subst d n S {A′ = A′} p q w h lt =
    iff (λ r e le Wl Wr vl vr a t →
           ℰᵍ-pos d _ _ λ pos →
             ℰᵍ-map⁺ d _ _
               (λ le′ pos′ w″ e′ V V′ →
                 to (𝒱≤-subst d (≤′-trans le′ le) S q w″
                      (SubI-↑ (SubI-↑ h e) e′) pos′
                      (below (≤′-trans le′ le) lt)))
               (r e le Wl Wr vl vr
                 (from (𝒱≤-subst d le S p _ (SubI-↑ h e) pos
                         (below le lt)) a)
                 (Typedᴿ-≡ (subst-ty S A′ (SubI-↑ h e)) t)))
        (λ r e le Wl Wr vl vr a t →
           ℰᵍ-pos d _ _ λ pos →
             ℰᵍ-map⁺ d _ _
               (λ le′ pos′ w″ e′ V V′ →
                 from (𝒱≤-subst d (≤′-trans le′ le) S q w″
                        (SubI-↑ (SubI-↑ h e) e′) pos′
                        (below (≤′-trans le′ le) lt)))
               (r e le Wl Wr vl vr
                 (to (𝒱≤-subst d le S p _ (SubI-↑ h e) pos
                       (below le lt)) a)
                 (Typedᴿ-≡ (sym (subst-ty S A′ (SubI-↑ h e))) t)))

  funStar-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (S : PSub Ψ Ψ′) {A B} (p : Ψ ⊢ A ⊑ ★) (q : Ψ ⊢ B ⊑ ★) {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → funStar d n p q w δ₁ Vl Vr
        ⇔ funStar d n (substᵖ S p) (substᵖ S q) w δ₂ Vl Vr
  funStar-subst d n S p q w h lt {Vr = ` x} = iff (λ ()) (λ ())
  funStar-subst d n S p q w h lt {Vr = ƛ M} = iff (λ ()) (λ ())
  funStar-subst d n S p q w h lt {Vr = L · M} = iff (λ ()) (λ ())
  funStar-subst d n S p q w h lt {Vr = Λ M} = iff (λ ()) (λ ())
  funStar-subst d n S p q w h lt {Vr = ν:= T ∙ L ⟨ c ⟩} =
    iff (λ ()) (λ ())
  funStar-subst d n S p q w h lt {Vr = V •} = iff (λ ()) (λ ())
  funStar-subst d n S p q w h lt {Vr = $ κ} = iff (λ ()) (λ ())
  funStar-subst d n S p q w h lt {Vr = L ⊕[ op ] M} = iff (λ ()) (λ ())
  funStar-subst d n S p q w h lt {Vr = Wr ⟨ c ⟩} =
    iff (λ r → proj₁ r , to (funRel-subst d n S p q w h lt) (proj₂ r))
        (λ r → proj₁ r , from (funRel-subst d n S p q w h lt) (proj₂ r))
  funStar-subst d n S p q w h lt {Vr = blame} = iff (λ ()) (λ ())

  allPair-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (S : PSub Ψ Ψ′) {A B} (p : pair Ψ ⊢ A ⊑ B) {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → allPair d n p w δ₁ Vl Vr
        ⇔ allPair d n (substᵖ (exts-pairˢ S) p) w δ₂ Vl Vr
  allPair-subst d n S p w h lt =
    iff (λ r e le np →
           map₂ (ℰᵍ-map⁺ d _ _
             (λ le′ pos′ w″ e′ V V′ →
               to (𝒱≤-subst d (≤′-trans le′ le) (exts-pairˢ S) p w″
                    (hP e np e′) pos′ (below (≤′-trans le′ le) lt)))
             ) (r e le np))
        (λ r e le np →
           map₂ (ℰᵍ-map⁺ d _ _
             (λ le′ pos′ w″ e′ V V′ →
               from (𝒱≤-subst d (≤′-trans le′ le) (exts-pairˢ S) p w″
                      (hP e np e′) pos′ (below (≤′-trans le′ le) lt)))
             ) (r e le np))
    where
    hP = λ {w′} (e : w′ ⊒ w) np {t} {w″} (e′ : w″ ⊒ pairW w′ np t) →
      SubI-↑ (SubI-extPair (entryᴺ np)
        (SubI-↑ (SubI-↑ h e) (pairW⊒ w′ np t))) e′

  allOnly-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (S : PSub Ψ Ψ′) {A B} (p : only Ψ ⊢ A ⊑ B) {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → allOnly d n p w δ₁ Vl Vr
        ⇔ allOnly d n (substᵖ (exts-onlyˢ S) p) w δ₂ Vl Vr
  allOnly-subst d n S p w h lt =
    iff (λ r e le no →
           map₂ (ℰᵍ-map⁺ d _ _
             (λ le′ pos′ w″ e′ V V′ →
               to (𝒱≤-subst d (≤′-trans le′ le) (exts-onlyˢ S) p w″
                    (hO e no e′) pos′ (below (≤′-trans le′ le) lt)))
             ) (r e le no))
        (λ r e le no →
           map₂ (ℰᵍ-map⁺ d _ _
             (λ le′ pos′ w″ e′ V V′ →
               from (𝒱≤-subst d (≤′-trans le′ le) (exts-onlyˢ S) p w″
                      (hO e no e′) pos′ (below (≤′-trans le′ le) lt)))
             ) (r e le no))
    where
    hO = λ {w′} (e : w′ ⊒ w) no {t} {w″} (e′ : w″ ⊒ onlyW w′ no t) →
      SubI-↑ (SubI-extOnly (entryᴼ no)
        (SubI-↑ (SubI-↑ h e) (onlyW⊒ w′ no t))) e′

  -- a linked `∀`, given the image of its `rvar`
  allLink-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (S : PSub Ψ Ψ′) {A B Y}
      (t : Σ[ Y′ ∈ TyVar Δ₂′ ] (σr S Y ≡ ＇ Y′ × Ψ′ ∋ Y′ rv))
      (a : NonVar A) (z : Fin.zero ∈ᵗ A) (y : Ψ ∋ Y rv)
      (p : link Y Ψ ⊢ A ⊑ B) {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → 𝒱 d n (∀⊑ᴸ y a z p) w δ₁ Vl Vr
        ⇔ 𝒱 d n (substᵖᴸ S t a z p) w δ₂ Vl Vr
  allLink-subst ≺ n S (Y′ , eq , y′) a z y p w h lt =
    allLink-subst′ ≺ n S eq p w h lt
  allLink-subst ≻ n S (Y′ , eq , y′) a z y p w h lt =
    allLink-subst′ ≻ n S eq p w h lt

  allLink-subst′ : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (S : PSub Ψ Ψ′) {A B Y Y′} (eq : σr S Y ≡ ＇ Y′)
      (p : link Y Ψ ⊢ A ⊑ B) {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → allLink d n Y p w δ₁ Vl Vr
        ⇔ allLink d n Y′ (substᵖ (exts-linkˢ S eq) p) w δ₂ Vl Vr
  allLink-subst′ d n S {Y = Y} {Y′} eq p w {δ₁} {δ₂} h lt =
    iff (λ r e le nl →
           map₂ (ℰᵍ-map⁺ d _ _
             (λ le′ pos′ w″ e′ V V′ →
               to (𝒱≤-subst d (≤′-trans le′ le) (exts-linkˢ S eq) p w″
                    (hL e (entryᴸ nl) e′) pos′
                    (below (≤′-trans le′ le) lt)))
             ) (r e le (NewLink-≡ (sym (ty e)) nl)))
        (λ r e le nl →
           map₂ (ℰᵍ-map⁺ d _ _
             (λ le′ pos′ w″ e′ V V′ →
               from (𝒱≤-subst d (≤′-trans le′ le) (exts-linkˢ S eq) p w″
                      (hL e (entryᴸ nl) e′) pos′
                      (below (≤′-trans le′ le) lt)))
             ) (r e le (NewLink-≡ (ty e) nl)))
    where
    ty : ∀ {w′} (e : w′ ⊒ w) → δr (δ₁ ↑ᴵ e) Y ≡ δr (δ₂ ↑ᴵ e) Y′
    ty e = trans (sr≡ (SubI-↑ h e) Y) (cong (substᵗ (δr (δ₂ ↑ᴵ e))) eq)
    hL = λ {w′} (e : w′ ⊒ w) l {t} {w″} (e′ : w″ ⊒ leftW w′ t) →
      SubI-↑ (SubI-extLink {T = ＇ Fin.zero} eq l
        (SubI-↑ (SubI-↑ h e) (leftW⊒ w′ t))) e′

  allDead-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (S : PSub Ψ Ψ′) {A} (p : dead Ψ ⊢ A ⊑ ★) {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → allDead d n p w δ₁ Vl Vr
        ⇔ allDead d n (substᵖ (exts-deadˢ S) p) w δ₂ Vl Vr
  allDead-subst d n S p w h lt =
    iff (λ r e le np →
           map₂ (ℰᵍ-map⁺ d _ _
             (λ le′ pos′ w″ e′ V V′ →
               to (𝒱≤-subst d (≤′-trans le′ le) (exts-deadˢ S) p w″
                    (hD e np e′) pos′ (below (≤′-trans le′ le) lt)))
             ) (r e le np))
        (λ r e le np →
           map₂ (ℰᵍ-map⁺ d _ _
             (λ le′ pos′ w″ e′ V V′ →
               from (𝒱≤-subst d (≤′-trans le′ le) (exts-deadˢ S) p w″
                      (hD e np e′) pos′ (below (≤′-trans le′ le) lt)))
             ) (r e le np))
    where
    hD = λ {w′} (e : w′ ⊒ w) np {t} {w″} (e′ : w″ ⊒ pairW w′ np t) →
      SubI-↑ (SubI-extDead (entryᴺ np)
        (SubI-↑ (SubI-↑ h e) (pairW⊒ w′ np t))) e′

  allDeadStar-subst : ∀ d n {Ψ : Corr Δ₁ Δ₁′} {Ψ′ : Corr Δ₂ Δ₂′}
      (S : PSub Ψ Ψ′) {A} (p : dead Ψ ⊢ A ⊑ ★) {N} w
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → SubI S d N w δ₁ δ₂ → n < N
    → ∀ {Vl Vr} → allDeadStar d n p w δ₁ Vl Vr
        ⇔ allDeadStar d n (substᵖ (exts-deadˢ S) p) w δ₂ Vl Vr
  allDeadStar-subst d n S p w h lt {Vr = ` x} = iff (λ ()) (λ ())
  allDeadStar-subst d n S p w h lt {Vr = ƛ M} = iff (λ ()) (λ ())
  allDeadStar-subst d n S p w h lt {Vr = L · M} = iff (λ ()) (λ ())
  allDeadStar-subst d n S p w h lt {Vr = Λ M} = iff (λ ()) (λ ())
  allDeadStar-subst d n S p w h lt {Vr = ν:= T ∙ L ⟨ c ⟩} =
    iff (λ ()) (λ ())
  allDeadStar-subst d n S p w h lt {Vr = V •} = iff (λ ()) (λ ())
  allDeadStar-subst d n S p w h lt {Vr = $ κ} = iff (λ ()) (λ ())
  allDeadStar-subst d n S p w h lt {Vr = L ⊕[ op ] M} = iff (λ ()) (λ ())
  allDeadStar-subst d n S p w h lt {Vr = Wr ⟨ c ⟩} =
    iff (λ r → proj₁ r , to (allDead-subst d n S p w h lt) (proj₂ r))
        (λ r → proj₁ r , from (allDead-subst d n S p w h lt) (proj₂ r))
  allDeadStar-subst d n S p w h lt {Vr = blame} = iff (λ ()) (λ ())

------------------------------------------------------------------------
-- Descriptors over the interpretation's own entries
------------------------------------------------------------------------

-- the descriptor's own interpretation, read in a future world, is the
-- transported interpretation
envI-↑ : ∀ {w w′ : World} (e : w′ ⊒ w) {env : Vec (Entry (ΔL w) (ΔR w)) Δ}
    {envR : Vec (Ty (ΔR w)) Δ′} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → δ ≈ᴵ envI env envR
  → envI (renameEntries (ρL e) (ρR e) env)
      (Vec.map (renameᵗ (toRenameᵗ (ρR e))) envR)
    ≈ᴵ δ ↑ᴵ e
envI-↑ e {env} {envR} hδ =
  ≈ᴵ-trans (≈ᴵ-sym (envI-transport (ρL e) (ρR e) env envR))
    (transportI-resp (ρL e) (ρR e) (≈ᴵ-sym hδ))
