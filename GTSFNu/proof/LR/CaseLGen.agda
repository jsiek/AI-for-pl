module proof.LR.CaseLGen where

-- File Charter:
--   * The cast lemma with the left cast alone (`CastCaseL`) at a left
--     `gen` (case 5), into a target `∀⊑` (X left-only): the right value
--     does not move.  Example: left `(ƛ x) ⟨ν (X! ↦ ？X)⟩`, right
--     `ƛ y`, from `★→★ ⊑ ★→★` to `∀X.X→X ⊑ ★→★`.
--   * The left `V ⟨νX. c⟩` is a value (`genValueL`; its body is
--     `GenSafe` because c is eager and not an `inst`, `genSafeS`).  At a
--     clause of the target's left-only clause (a future w′, a new left
--     name α), the producer tags α with its own leaf,
--     `(nothing , entryᴼ no)` (there is no source clause to copy a tag
--     from); the left takes `β-ν•`, `(V ⟨ν c⟩) • —→ ⇑V ⟨c⟩` (`stepG`),
--     and the induction hypothesis is at the body c, the source p
--     weakened by `wk-onlyᵖ`.
--   * `hypGen`: the hypotheses under the binder.  The bound variable is
--     α, of mode `★∼X`, kept.  Its projection `？α` untags a `★` value
--     tagged at α, whose tag is α's leaf (`fromKept`); flipped, its tag
--     `α!` is a value related at `★` through that tag (`toKept`).  The
--     old variables are the hypotheses' own (`VarI-ext`).
--   * Into `★` the source's injection carries over (`injSame`), and in
--     `≻` the clause is the guarded one (`allOnly→G`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc; _≟_)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_)
open import Data.Nat.Properties using (≤-trans; ≤′⇒≤)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; SealEnv; Sealed; kept; sealed⁺;
  sealed⁻; _‼ˢ_; flipˢ; keepˢ; tagVar; projVar; GenSafe; safe-⇒; safe-∀;
  safe-ν)
import Coercion as C
open import CastTerms using (Term; Value; _⟨_⟩; _•; renameᵗᵐ; ⇑ᵗᵐ; _《_》;
  inj; νᵥ)
open import Reduction using (_—→_; β-ν•; tag-untag)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  renameᵗ-id)
open import proof.LR.EagerCast using (Eager; e-gen; NotInst)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; wk-onlyᵖ;
  ∀⊑ᴸ★⊥)
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps using (onlyW⊒)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰ-resp; 𝒱-resp; Typedᴿ-≡)
open import proof.LR.Monotone using (𝒱-mono; 𝒱-down)
open import proof.LR.Expression using (ℰ-value; Typedᴿ-mono; tickR)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; stay; step)
open import proof.LR.IdentityCast using (fromℰ; ℰ-stepL≤; selfO-id)
open import proof.LR.SubstLemma using (to; from; 𝒱-X★; 𝒱-ren; 𝒱-substR;
  RenI; rl≡; rr≡; rleaf)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastSubst using (renAfter; Agree; aself; ato; afrom;
  acto; acfrom; agree-ren; agree-flip; ren-≅; irr; hrefl)
open import proof.LR.CastLemma using (okR; igR; rvN-only)
open import proof.LR.CastLemma using (CastCaseL; CastHyp; sL; sR; σR; eL;
  eR; starFree; starFreeR; var; varF; srcI; castˢ; CastRel; EnvAt; evE;
  evC; keepE; keepC; sealE; atE; envAt; VarI-ext; CastHyp-↑; ren≡★;
  nv⊑var; only→𝒱)
open import proof.LR.CastCases using (ℰ-blameStep)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.CastCases3 using (StarView; tagged; starView;
  untagBad)
open import proof.LR.CaseBInj using (lift⇒; lift∀)
open import proof.LR.CaseBRows using (injTopOf)
open import proof.LR.Case7Body using (wkAt; δT; δS; δB; δB≈; srcOnly≈;
  PreB-only; Typedᴿ-only)
open import proof.LR.CaseLInst using (⊑ι-closed; module Fut)
open import proof.LR.RevealSubst using (allOnly→G)
open import proof.LR.GroundAgree using (Shape; sb; sv; sf; sa; sn; down;
  shapeOf; shape-in; shape-cast; deadShape; injOf-sf; injOf-sa)

------------------------------------------------------------------------
-- The left's `gen`, a value
------------------------------------------------------------------------

-- a `gen`'s source is neither a variable (its body would cast out of
-- one into a type that is neither a variable nor `★`) nor `★`
genSrcNV : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
  → NonVar B → zero ∈ᵗ B → genᵐ ν ⊢ ⇑ᵗ A ∼ B → NonVar A
genSrcNV {A = ★} nv z c = nonvar-star
genSrcNV {A = ＇ Z} nv z c =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nv (nonvar-occurs-nonstar nv z))
genSrcNV {A = ‵ ι} nv z c = nonvar-base
genSrcNV {A = A₁ ⇒ A₂} nv z c = nonvar-fun
genSrcNV {A = `∀ A₁} nv z c = nonvar-all

-- so no substitution sends it to `★`
nv≢★ : ∀ {Δ Θ} {C : Ty Δ} → NonVar C → C ≢ ★ → (σ : Δ ⇒ˢ Θ)
  → substᵗ σ C ≢ ★
nv≢★ nonvar-base ne σ ()
nv≢★ nonvar-star ne σ eq = ne refl
nv≢★ nonvar-fun ne σ ()
nv≢★ nonvar-all ne σ ()

shift≢★ : ∀ {Δ} {C : Ty Δ} → NonVar C → C ≢ ★ → ⇑ᵗ C ≢ ★
shift≢★ nonvar-base ne ()
shift≢★ nonvar-star ne eq = ne refl
shift≢★ nonvar-fun ne ()
shift≢★ nonvar-all ne ()

-- a cast at evidence moved along an equation of its source
castSL : ∀ {Θ} {μ ν : Env∼ Θ} {A A′ B} (eq : A ≡ A′) (c : μ ⊢ A ∼ B)
    (s : SealEnv μ ν) (M : Term Θ)
  → M ⟨ ⌈ subst-left-∼ eq c ⌉ˢ s ⟩ ≡ M ⟨ ⌈ c ⌉ˢ s ⟩
castSL refl c s M = refl

gsSL : ∀ {Θ} {μ ν : Env∼ Θ} {A A′ B} (eq : A ≡ A′) (c : μ ⊢ A ∼ B)
    (s : SealEnv μ ν)
  → GenSafe (⌈ c ⌉ˢ s) → GenSafe (⌈ subst-left-∼ eq c ⌉ˢ s)
gsSL refl c s g = g

-- an eager body that is not an `inst`, from a source that is neither a
-- variable nor `★` into a type where 0 occurs, substituted and
-- embedded, is `GenSafe`
genSafeS : ∀ {Δ Θ} {μ : Env∼ (suc Δ)} {νE νC : Env∼ Θ}
    {σ : suc Δ ⇒ˢ Θ} (s : SubstEnv∼ μ νE σ) (e : SealEnv νE νC)
    {C B : Ty (suc Δ)} (c : μ ⊢ C ∼ B)
  → NonVar C → C ≢ ★ → zero ∈ᵗ B → Eager c → NotInst c
  → GenSafe (⌈ subst∼ s c ⌉ˢ e)
genSafeS s e (id ★) nv ne z ec ni = ⊥-elim (ne refl)
genSafeS s e (id (‵ ι)) nv ne () ec ni
genSafeS s e (id (＇ X)) () ne z ec ni
genSafeS s e (c ↦ d) nv ne z ec ni = safe-⇒
genSafeS s e (∀ᶜ c) nv ne z ec ni = safe-∀
genSafeS s e (c !) nv ne () ec ni
genSafeS s e (？ c) nv ne z ec ni = ⊥-elim (ne refl)
genSafeS s e ((inst c) B≢★) nv ne z ec ()
genSafeS {σ = σ} s e ((gen_ {A = C₀} ⦃ Bnv ⦄ ⦃ zB ⦄ c) C≢★) nv ne z
    (e-gen ec ni) ni′
    with substᵗ σ C₀ ≟Ty ★
genSafeS {σ = σ} s e ((gen_ {A = C₀} ⦃ Bnv ⦄ ⦃ zB ⦄ c) C≢★) nv ne z
    (e-gen ec ni) ni′ | yes eq = ⊥-elim (nv≢★ nv ne σ eq)
genSafeS {σ = σ} s e ((gen_ {A = C₀} ⦃ Bnv ⦄ ⦃ zB ⦄ c) C≢★) nv ne z
    (e-gen ec ni) ni′ | no ne′ =
  safe-ν ⦃ Bnv = substNonVar (extsᵗ σ) Bnv ⦄ ⦃ z∈B = subst-∈ᵗ zB var-∈ ⦄
    (gsSL (substᵗ-shift σ C₀) (subst∼ (gen-SubstEnv∼ s) c) (keepˢ e)
    (genSafeS (gen-SubstEnv∼ s) (keepˢ e) c (renameNonVar suc nv)
      (shift≢★ nv ne) zB ec ni))
genSafeS s e bot-elim nv ne (∈-all ()) ec ni
genSafeS s e bot-intro nv ne (∈-all ()) ec ni

-- the left's `gen` cast at a value is a value
genValueL : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → Eager c → NotInst c
  → ∀ {Θ} {νE νC : Env∼ Θ} {σ : Δ ⇒ˢ Θ} (s : SubstEnv∼ ν νE σ)
    (e : SealEnv νE νC) {V : Term Θ}
  → Value V → Value (castˢ e (subst∼ s ((gen c) A≢★)) V)
genValueL {A = A} c A≢★ ec ni {σ = σ} s e v with substᵗ σ A ≟Ty ★
genValueL {A = A} ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ec ni {σ = σ} s e v | yes eq =
  ⊥-elim (nv≢★ (genSrcNV Bnv zB c) A≢★ σ eq)
genValueL {A = A} ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ec ni {σ = σ} s e v | no ne =
  v 《 νᵥ ⦃ Bnv = substNonVar (extsᵗ σ) Bnv ⦄ ⦃ z∈B = subst-∈ᵗ zB var-∈ ⦄
    ne (gsSL (substᵗ-shift σ A) (subst∼ (gen-SubstEnv∼ s) c)
    (keepˢ e)
    (genSafeS (gen-SubstEnv∼ s) (keepˢ e) c
      (renameNonVar suc (genSrcNV Bnv zB c)) (shift≢★ (genSrcNV Bnv zB c)
        A≢★) zB ec ni)) 》

—→≡ : ∀ {Θ} {M N N′ : Term Θ} → M —→ N → N ≡ N′ → M —→ N′
—→≡ st refl = st

-- its instantiation at a new name: the body cast
stepG : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
  → ∀ {Θ} {νE νC : Env∼ Θ} {σ : Δ ⇒ˢ Θ} (s : SubstEnv∼ ν νE σ)
    (e : SealEnv νE νC) {V : Term Θ}
  → Value V
  → (castˢ e (subst∼ s ((gen c) A≢★)) V) •
    —→ ⇑ᵗᵐ V ⟨ ⌈ subst∼ (gen-SubstEnv∼ s) c ⌉ˢ (keepˢ e) ⟩
stepG {A = A} c A≢★ {σ = σ} s e v with substᵗ σ A ≟Ty ★
stepG {A = A} ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ {σ = σ} s e v | yes eq =
  ⊥-elim (nv≢★ (genSrcNV Bnv zB c) A≢★ σ eq)
stepG {A = A} ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ {σ = σ} s e {V} v | no ne =
  —→≡ (β-ν• ⦃ Bnv = substNonVar (extsᵗ σ) Bnv ⦄
      ⦃ z∈B = subst-∈ᵗ zB var-∈ ⦄ v ne)
    (castSL (substᵗ-shift σ A) (subst∼ (gen-SubstEnv∼ s) c) (keepˢ e)
      (⇑ᵗᵐ V))

-- a `gen`'s source and target have the same shape
shapeG : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → shapeOf A ≡ shapeOf (`∀ B)
shapeG ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ =
  shape-cast ((gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★) A≢★ (λ ())

------------------------------------------------------------------------
-- The right's injection into `★`, from the source to the target
------------------------------------------------------------------------

data NoGround {Δ} : Shape Δ → Set where
  ng-b : ∀ {ι} → NoGround (sb ι)
  ng-v : ∀ {X} → NoGround (sv X)
  ng-n : NoGround sn

noGround-down : ∀ {Δ} (s : Shape (suc Δ)) → NoGround (down s)
  → NoGround s
noGround-down (sb ι) ng = ng-b
noGround-down (sv zero) ()
noGround-down (sv (suc X)) ng = ng-v
noGround-down sf ()
noGround-down sa ()
noGround-down sn ng = ng-n

injOf-none : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {B} (r : Φ ⊢ B ⊑ ★)
  → NoGround (shapeOf B) → ∀ {Θ} {V : Term Θ} → injOf r V
injOf-none ★⊑★ ng = tt
injOf-none (⇒⊑★ p q) ()
injOf-none ι⊑★ ng = tt
injOf-none (X⊑★ o) ng = tt
injOf-none {B = `∀ B} (∀⊑ a z r) ng {V = V} =
  injOf-none r (noGround-down (shapeOf B) (subst NoGround (shape-in z) ng))
    {V = V}
injOf-none (∀⊑★ p) ng with subst NoGround (deadShape p) ng
injOf-none (∀⊑★ p) ng | ()
injOf-none (∀⊑ᴸ y a z p) ng = ⊥-elim (∀⊑ᴸ★⊥ z p)
injOf-none bot⊑★ ng = tt

-- a source and a target below `★` of the same shape predict the same
-- ground
injSame : ∀ d n {Δ Δ′} {Ψ Ψ′ : Corr Δ Δ′} {A B} (p : Ψ ⊢ A ⊑ ★)
    (r : Ψ′ ⊢ B ⊑ ★) → shapeOf A ≡ shapeOf B → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Value Vr → 𝒱 d (tickR d n) p w δ Vl Vr → injOf r Vr
injSame d n {A = A} p r eq w vr a = go (shapeOf A) refl eq
  where
  go : ∀ s → shapeOf A ≡ s → s ≡ _ → injOf r _
  go (sb ι) ea eb = injOf-none r (subst NoGround eb ng-b)
  go (sv X) ea eb = injOf-none r (subst NoGround eb ng-v)
  go sn ea eb = injOf-none r (subst NoGround eb ng-n)
  go sf ea eb =
    injOf-sf r (sym eb) (injTopOf (proj₂ (lift⇒ p ea)) d n w vr a)
  go sa ea eb =
    injOf-sa r (sym eb) (injTopOf (proj₂ (lift∀ p ea)) d n w vr a)

-- the target's left-only clause, read by `𝒱` at each right type
toAll : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A B C′} (p : Φs ⊢ A ⊑ C′)
    (b : NonVar B) (z : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ C′) w
    {δs δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vl′ Vr}
  → shapeOf A ≡ shapeOf (`∀ B) → Value Vr → 𝒱 d n p w δs Vl Vr
  → allOnly d n r₁ w δ Vl′ Vr → 𝒱 d n (∀⊑ b z r₁) w δ Vl′ Vr
toAll ≺ n {C′ = ★} p b z r₁ w sh vr a f =
  injSame ≺ n p (∀⊑ b z r₁) sh w vr a , f
toAll ≻ zero {C′ = ★} p b z r₁ w sh vr a f = tt
toAll ≻ (suc k) {C′ = ★} p b z r₁ w sh vr a f =
  injSame ≻ k p (∀⊑ b z r₁) sh w vr a , allOnly→G b z r₁ k w f
toAll d n {C′ = ＇ Y} p b z r₁ w sh vr a f = ⊥-elim (nv⊑var r₁ b)
toAll d n {C′ = ‵ ι} p b z r₁ w sh vr a f = ⊥-elim (⊑ι-closed r₁ z)
toAll d n {C′ = C₁ ⇒ C₂} p b z r₁ w sh vr a f =
  only→𝒱 d n b z r₁ (λ ()) w f
toAll d n {C′ = `∀ C₁} p b z r₁ w sh vr a f = only→𝒱 d n b z r₁ (λ ()) w f

------------------------------------------------------------------------
-- The new name, kept
------------------------------------------------------------------------

-- a `★` value tagged at α, read through α's tag
tagStar : ∀ d k w {Δ Δ′} {Φ : Corr Δ Δ′} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {α} {μ : Env∼ (ΔL w)} {g : μ ⊢ ＇ α ∼★} {W Vr}
  → tagRel d k w (tag w α) W Vr
  → 𝒱 d k (★⊑★ {Φ = Φ}) w δ
      (W ⟨ C._! ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩) Vr
tagStar ≺ k w r = r
tagStar ≻ zero w r = tt
tagStar ≻ (suc j) w r = r

star★ : ∀ d j w {Δ Δ′} {Φ : Corr Δ Δ′} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {V V′}
  → 𝒱 d (suc j) (★⊑★ {Φ = Φ}) w δ V V′ → star d (suc j) w V V′
star★ ≺ j w r = r
star★ ≻ j w r = r

-- the tag at the new name, kept: a value related at `★` through α's
-- tag, which is the source's leaf
toKept : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φs ∋ X₀ only) {α}
  → tag w α ≡ (nothing , leaf δs X₀)
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X∼★ → ∀ {Ans}
  → CastRel d k (X⊑★ o) (★⊑★ {Φ = Φt}) w δs δt
      (λ V → V ⟨ tagVar {X = α} s x eq νX (id (＇ α)) Ans ⟩) (λ V → V)
toKept d k w o {α} eqT s kept refl νX vX {nonstar-X} vl vr a =
  ℰ-value d k ★⊑★ w
    (vl 《 inj ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = X∼★ᵍ (trans νX refl) ⦄
      ⦃ Gns = nonstar-X ⦄ 》) vr
    (tagStar d k w (subst (λ t → tagRel d k w t _ _) (sym eqT)
      (from (𝒱-X★ d k o w) a)))
toKept d k w o eqT s sealed⁺ refl νX () vl vr a
toKept d k w o eqT s sealed⁻ () νX vX vl vr a

-- the left's untag at α, or blame at another ground
untagAt : ∀ d j w {Δ Δ′} {Φt : Corr Δ Δ′}
    {δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φt ∋ X₀ only) {α}
  → tag w α ≡ (nothing , leaf δt X₀)
  → ∀ {μ : Env∼ (ΔL w)} {g : μ ⊢★∼ ＇ α} {Vl Vr}
  → Value Vr → StarView d (suc j) w Vl Vr
  → ℰ d (suc j) (X⊑★ o) w δt
      (Vl ⟨ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩) Vr
untagAt d j w o {α} eqT vr
    (tagged {Hᵍ = ＇ γ} {H∼★ = g′} {Hns = nonstar-X} wv a)
    with γ ≟ α
untagAt d j w o {α} eqT vr
    (tagged {Hᵍ = ＇ γ} {H∼★ = g′} {Hns = nonstar-X} wv a) | no ne =
  ℰ-blameStep d (suc j) (X⊑★ o) w
    (untagBad wv (λ { refl → ne refl }))
untagAt d j w o {α} eqT {g = g} vr
    (tagged {Hᵍ = ＇ .α} {H∼★ = g′} {Hns = nonstar-X} wv a) | yes refl =
  ℰ-steps? d (suc j) (X⊑★ o) w
    (step (tag-untag ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g′ ⦄ ⦃ ★∼G = g ⦄
      ⦃ Gns = nonstar-X ⦄ wv))
    stay wv vr
    (to (𝒱-X★ d (suc j) o w)
      (subst (λ t → tagRel d (suc j) w t _ _) eqT a))
untagAt d j w o eqT vr (tagged {Hᵍ = ‵ ι} wv a) =
  ℰ-blameStep d (suc j) (X⊑★ o) w (untagBad wv (λ ()))
untagAt d j w o eqT vr (tagged {Hᵍ = ★⇒★} wv a) =
  ℰ-blameStep d (suc j) (X⊑★ o) w (untagBad wv (λ ()))
untagAt d j w o eqT vr (tagged {Hᵍ = ∀★} wv a) =
  ℰ-blameStep d (suc j) (X⊑★ o) w (untagBad wv (λ ()))

-- the projection at the new name, kept
fromKept : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φt ∋ X₀ only) {α}
  → tag w α ≡ (nothing , leaf δt X₀)
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νX : ν ‼ α ≡ v) → v ≡ ★∼X → ∀ {Bns}
  → CastRel d k (★⊑★ {Φ = Φs}) (X⊑★ o) w δs δt
      (λ V → V ⟨ projVar {X = α} s x eq νX (id (＇ α)) Bns ⟩) (λ V → V)
fromKept d zero w o eqT s x eq νX vX vl vr a = ℰ-zero d (X⊑★ o) w
fromKept d (suc j) w o eqT s kept refl νX vX {nonstar-X} vl vr a =
  untagAt d j w o eqT vr (starView d (suc j) w vl (star★ d j w a))
fromKept d (suc j) w o eqT s sealed⁻ refl νX () vl vr a
fromKept d (suc j) w o eqT s sealed⁺ () νX vX vl vr a

------------------------------------------------------------------------
-- The hypotheses under the `gen` binder
------------------------------------------------------------------------

-- an environment's `gen` extension has the environment's casts, shifted
agree-gen : ∀ {Δ Θ} {μ : Env∼ Δ} {νE : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ νE σ)
  → Agree suc (renAfter {ν′ = genᵐ νE} suc (λ Y → refl) s)
      (gen-SubstEnv∼ s)
aself (agree-gen s) X = hrefl
ato (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.to-★ s X) e e′)
afrom (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.from-★ s X) e e′)
acto (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-to-★ s X) e e′)
acfrom (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-from-★ s X) e e′)

module _ {Θ Θ′} {νE νC : Env∼ Θ} {ρ : suc Θ ↪ᵗ Θ′} (π : Θ ↪ᵗ Θ′)
    (hπ : ∀ X → toRenameᵗ ρ (suc X) ≡ toRenameᵗ π X)
    (k : EnvAt ρ (genᵐ νE) (genᵐ νC)) where

  -- the old variables keep their modes along π
  genEnvAt : EnvAt π νE νC
  genEnvAt = envAt
    (λ X → trans (cong (evE k ‼_) (sym (hπ X))) (keepE k (suc X)))
    (λ X → trans (cong (evC k ‼_) (sym (hπ X))) (keepC k (suc X)))
    (sealE k)

  genAgree : ∀ {Δ} {μ : Env∼ Δ} {σ} (s : SubstEnv∼ μ νE σ)
    → Agree suc (atE genEnvAt s) (atE k (gen-SubstEnv∼ s))
  genAgree s = agree-ren {ν₂ = evE k} {evE k} suc (toRenameᵗ ρ)
    (toRenameᵗ π) (λ Y → refl) (keepE k) (keepE genEnvAt) refl hπ
    (agree-gen s)

-- the new name's tag: its own leaf
tG : (w : World) → NewOnly w → Tag (suc (ΔL w)) (ΔR w)
tG w nw = nothing , entryᴼ nw

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (nw : NewOnly w) where

  hypGen : CastHyp (only Φs) (only Φt) d (onlyW w nw (tG w nw))
    (δB h nw (tG w nw)) (genᵐ ν) ν′
  hypGen = record
    { sL = gen-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; ls = leaf (δS h nw (tG w nw))
    ; starFree = λ
        { zero ne ()
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = starFreeR h
    ; okR = okR h
    ; igR = igR h
    ; rvN = rvN-only h
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ onlyW w nw (tG w nw))
        (kL : EnvAt (ρL e‴) (genᵐ (CastHyp.νL h)) (genᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (CastHyp.νR h) (CastHyp.νCR h)) where

      open Fut h nw (tG w nw) e‴ kR

      kL₁ : EnvAt (ρL E) (CastHyp.νL h) (CastHyp.νCL h)
      kL₁ = genEnvAt (ρL E) (wkAt (ρL e‴)) kL

      aL : Agree suc (atE kL₁ (sL h)) (atE kL (gen-SubstEnv∼ (sL h)))
      aL = genAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)

      vF : flipᵐ (evC kL) ‼ α ≡ X∼★
      vF = trans (flipᵐ-‼ (evC kL) α) (cong flipVar∼ (keepC kL zero))

      var₂ = VarI-ext d w‴ lvs lvt aL aR (var h E kL₁ kR₁)
        (λ k → selfO-id d k only-here only-here w‴ refl)
        (λ k → λ { refl () })
        (λ k → λ { refl from★-dynamic →
          fromKept d k w‴ only-here (tags≡ e‴ zero) (sealE kL)
            (sealE kL ‼ˢ α) _ refl (keepC kL zero) })

      varF₂ = VarI-ext d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)
        (λ k → selfO-id d k only-here only-here w‴ refl)
        (λ k → λ { refl to★-dynamic →
          toKept d k w‴ only-here (tags≡ e‴ zero) (flipˢ (sealE kL))
            (flipˢ (sealE kL) ‼ˢ α) _ refl vF })
        (λ k → λ { refl () })

------------------------------------------------------------------------
-- Case 5
------------------------------------------------------------------------

module MainG {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) (ih : CastCaseL c)
    (d : Dir) {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′)
    (r₁ : only Φt ⊢ B ⊑ C′) (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (δr δ) (σR h) C′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (tyR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  cG = (gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★

  Lg : Term (ΔL w)
  Lg = castˢ (eL h) (subst∼ (sL h) cG) Vl

  module Clause {n} (a : 𝒱 d n p w (srcI h) Vl Vr) {w′} (e : w′ ⊒ w)
      {n′} (le : n′ ≤′ n) (nw : NewOnly w′) where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
    t = tG w′ nw
    W₀ = onlyW w′ nw t
    h₂ = hypGen h′ nw

    RI : RenI (wk-onlyᴿ {Ψ = Φs}) (srcI h′ ↑ᴼ nw) (δS h′ nw t)
    rl≡ RI X = refl
    rr≡ RI Y = refl
    rleaf RI X = refl

    -- the source, weakened past the new name
    src : ∀ {s} → s ≤ n′
      → 𝒱 d s (wk-onlyᵖ p) W₀ (srcI h₂) (⇑ᵗᵐ Vl′) Vr′
    src {s} s≤ =
      𝒱-resp d s (wk-onlyᵖ p) W₀ (srcOnly≈ h′ nw t)
        (to (𝒱-substR d s (renameᵗ-id C′) (renᵖ wk-onlyᴿ p) W₀)
          (to (𝒱-ren d s wk-onlyᴿ p W₀ RI)
            (subst (𝒱 d s p W₀ (srcI h′ ↑ᴼ nw) (⇑ᵗᵐ Vl′))
              (renameᵗᵐ-id Vr′)
              (𝒱-mono d s p (onlyW⊒ w′ nw t)
                (𝒱-mono d s p e
                  (𝒱-down d (≤-trans s≤ (≤′⇒≤ le)) p w a))))))

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-only h′ nw t {B = C′}
      (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′)
        (Typedᴿ-mono e tyR))

    K : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δB h′ nw t)
          (castˢ (eL h₂) (subst∼ (sL h₂) c) (⇑ᵗᵐ Vl′)) Vr′
    K {s} s≤ =
      ih d s (wk-onlyᵖ p) r₁ W₀ h₂
        (PreB-only h′ nw t (PreB-↑ preC e))
        (renameᵗᵐ-preserves-Value wk↪ᵗ vl′) vr′ (typedH , src s≤)

    body : ℰ d n′ r₁ W₀ (δT h′ nw t)
      (castˢ (eL h′) (subst∼ (sL h′) cG) Vl′ •) Vr′
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (stepG c A≢★ (sL h′) (eL h′) vl′)
        (λ s≤ → ℰ-resp d _ r₁ W₀ (δB≈ h′ nw t) (K s≤))

    out : Σ[ t′ ∈ Tag (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (onlyW w′ nw t′)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
          (extOnlyI (＇ zero) (entryᴼ nw) ((δ ↑ᴵ e) ↑ᴼ nw) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Lg •) (renameᵗᵐ (ρS e) Vr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) cG Vl′)))
      refl (fromℰ d le r₁ W₀ body)

  allG : ∀ {n} → 𝒱 d n p w (srcI h) Vl Vr → allOnly d n r₁ w δ Lg Vr
  allG a e le nw = Clause.out a e le nw

-- case 5: a left `gen` alone, into a target `∀⊑` (X left-only)
caseLGen : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → Eager c → NotInst c
  → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′}
      (p : Φs ⊢ A ⊑ C′) (b : NonVar B) (z : zero ∈ᵗ B)
      (r₁ : only Φt ⊢ B ⊑ C′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n (∀⊑ b z r₁) w δ
      (castˢ (eL h) (subst∼ (sL h) ((gen c) A≢★)) Vl) Vr
caseLGen ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ec ni ih d n p b z r₁ w h pC vl vr
    (ty , a) =
  ℰ-value d n (∀⊑ b z r₁) w (genValueL c A≢★ ec ni (sL h) (eL h) vl) vr
    (toAll d n p b z r₁ w (shapeG c A≢★) vr a
      (MainG.allG c A≢★ ih d p r₁ w h pC vl vr ty a))
