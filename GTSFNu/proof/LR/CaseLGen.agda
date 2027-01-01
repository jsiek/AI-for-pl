module proof.LR.CaseLGen where

-- File Charter:
--   * The cast lemma with the left cast alone (`CastCaseL`) at a left
--     `gen` (case 5), into a target `∀⊑` (X left-only): the right value
--     does not move.  Example: left `(ƛ x) ⟨ν (X! ↦ ？X)⟩`, right
--     `ƛ y`, from `★→★ ⊑ ★→★` to `∀X.X→X ⊑ ★→★`.
--   * The left `V ⟨νX. c⟩` is a value (`genValueL`; its body is
--     `GenSafe` because c is eager and not an `inst`, `genSafeS`).  At a
--     clause of the target's left-only clause (a future w′, a new left
--     name α), the producer tags α with its own entry (there is no
--     source clause to copy a tag
--     from); the left takes `β-ν•`, `(V ⟨ν c⟩) • —→ ⇑V ⟨c⟩` (`stepG`),
--     and the induction hypothesis is at the body c, the source p
--     weakened by `wk-onlyᵖ`.
--   * `hypGen`: the hypotheses under the binder.  The bound variable is
--     α, of mode `★∼X`, kept.  Its projection `？α` untags a `★` value
--     tagged at α, whose tag is α's leaf (`fromKept`); flipped, its tag
--     `α!` is a value related at `★` through that tag (`toKept`).  The
--     old variables are the hypotheses' own (`VarI-ext`).
--   * Into `★` the source's injection carries over (`injSame`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (_≟_; suc; zero)
open import Data.Nat using (_≤_; suc; zero)
open import Data.Nat.Properties using (≤-trans)
open import Data.Product using (_,_; proj₂; Σ-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
  subst; sym; trans)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (SealEnv; Sealed; _‼ˢ_; flipˢ; keepˢ; kept; projVar;
  sealed⁺; sealed⁻; tagVar; ⌈_⌉ˢ; GenSafe; safe-⇒; safe-∀; safe-ν)
import Coercion as C
open import CastTerms using (Term; Value; _•; _⟨_⟩; _《_》; inj; renameᵗᵐ; ⇑ᵗᵐ;
  νᵥ)
open import Reduction using (tag-untag; _—→_; β-ν•)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗ-id; renameᵗᵐ-preserves-Value)
open import Data.Unit using (tt)
open import proof.LR.Precision
open import proof.LR.CastLemma using (EnvAt; atE; castˢ; evC; keepC; nv⊑var;
  ren≡★; sealE; castRel; CastCaseL; CastHyp; CastHyp-↑; CastRel; VarI-ext; eL;
  eR; igR; okR; only→𝒱; rvN-only; sL; sR; srcI; starFree; starFreeR; var; varF;
  σL; σR; evE; keepE; envAt)
open import proof.LR.Case7Body using (wkAt; PreB-only; Typedᴿ-only; δS; δT)
open import proof.LR.EagerCast using (Eager; NotInst; e-gen)
open import proof.LR.PrecisionSubst using (renᵖ; wk-onlyᴿ; wk-onlyᵖ; ∀⊑ᴸ★⊥)
open import proof.LR.Relation
open import proof.LR.InterpProps using (Typedᴿ-≡; entry-≡; ℰᵍ-≡; 𝒱-X★; star-X)
open import proof.LR.Monotone using (𝒱-down; 𝒱-mono)
open import proof.LR.Expression using (Typedᴿ-mono; ℰ-value)
open import proof.LR.ConvBase using (stay; step; ℰ-steps?)
open import proof.LR.IdentityCast using (selfO-id; ℰ-stepL≤)
open import proof.LR.Iff using (from; to)
open import proof.LR.SubstLemma using (RenI; rleaf; rr≡; 𝒱-ren; 𝒱-substR)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastSubst using (Agree; agree-flip; renAfter; aself; ato;
  afrom; acto; acfrom; agree-ren; ren-≅; irr; hrefl)
open import proof.LR.CastCases using (ℰ-blameStep)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.CastCases3 using (StarView; starView; tagged; untagBad)
open import proof.LR.CaseBInj using (lift⇒; lift∀)
open import proof.LR.CaseBRows using (injTopOf)
open import proof.LR.CaseLInst using (⊑ι-closed; module Fut)
open import proof.LR.GroundAgree using (injOf-sa; injOf-sf; sa; sb; sf;
  shapeOf; sn; sv; Shape; down; shape-in; shape-cast; deadShape)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.StoreSteps using (stay)
open import proof.LR.Clauses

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

-- a source and a target below `★` of the same shape predict the same
-- ground
injSame : ∀ d n {Δ Δ′} {Ψ Ψ′ : Corr Δ Δ′} {A B} (p : Ψ ⊢ A ⊑ ★)
    (r : Ψ′ ⊢ B ⊑ ★) → shapeOf A ≡ shapeOf B → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Value Vr → 𝒱 d n p w δ Vl Vr → injOf r Vr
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
  → Only d n r₁ w δ Vl′ Vr → 𝒱 d n (∀⊑ b z r₁) w δ Vl′ Vr
toAll d n {C′ = ★} p b z r₁ w sh vr a f =
  injSame d n p (∀⊑ b z r₁) sh w vr a , from (only⇔ d n b z r₁ w) f
toAll d n {C′ = ＇ Y} p b z r₁ w sh vr a f = ⊥-elim (nv⊑var r₁ b)
toAll d n {C′ = ‵ ι} p b z r₁ w sh vr a f = ⊥-elim (⊑ι-closed r₁ z)
toAll d n {C′ = C₁ ⇒ C₂} p b z r₁ w sh vr a f =
  only→𝒱 d n b z r₁ (λ ()) w f
toAll d n {C′ = `∀ C₁} p b z r₁ w sh vr a f = only→𝒱 d n b z r₁ (λ ()) w f

------------------------------------------------------------------------
-- The new name, kept
------------------------------------------------------------------------

-- the tag at the new name, kept: a value related at `★` through α's
-- tag, which is the source's leaf
toKept : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φs ∋ X₀ only) {α}
  → tag w α ≡ leaf δs X₀
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X∼★ → ∀ {Ans}
  → CastRel d k (X⊑★ o) (★⊑★ {Φ = Φt}) w δs δt
      (λ V → V ⟨ tagVar {X = α} s x eq νX (id (＇ α)) Ans ⟩) (λ V → V)
toKept d k w {Φt = Φt} {δs} {δt} o {α} eqT s kept refl νX vX {nonstar-X} =
  castRel λ {Vl} {Vr} vl vr a →
    ℰ-value d k (★⊑★ {Φ = Φt}) w {δt}
      (vl 《 inj ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = X∼★ᵍ (trans νX refl) ⦄
        ⦃ Gns = nonstar-X ⦄ 》) vr
      (to (star-X d k w α {Vl} {Vr})
        (entry-≡ d k w {Vl = Vl} {Vr} (sym eqT)
          (from (𝒱-X★ d k o w {δs} {Vl} {Vr}) a)))
toKept d k w o eqT s sealed⁺ refl νX ()
toKept d k w o eqT s sealed⁻ () νX vX

-- the left's untag at α, or blame at another ground
untagAt : ∀ d k w {Δ Δ′} {Φt : Corr Δ Δ′}
    {δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φt ∋ X₀ only) {α}
  → tag w α ≡ leaf δt X₀
  → ∀ {μ : Env∼ (ΔL w)} {g : μ ⊢★∼ ＇ α} {Vl Vr}
  → Value Vr → StarView d k w Vl Vr
  → ℰ d k (X⊑★ o) w δt
      (Vl ⟨ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩) Vr
untagAt d k w o {α} eqT vr
    (tagged {Hᵍ = ＇ γ} {H∼★ = g′} {Hns = nonstar-X} wv a)
    with γ ≟ α
untagAt d k w o {α} eqT vr
    (tagged {Hᵍ = ＇ γ} {H∼★ = g′} {Hns = nonstar-X} wv a) | no ne =
  ℰ-blameStep d k (X⊑★ o) w
    (untagBad wv (λ { refl → ne refl }))
untagAt d k w {δt = δt} o {α} eqT {g = g} {Vr = Vr} vr
    (tagged {Hᵍ = ＇ .α} {H∼★ = g′} {Hns = nonstar-X} {W = W} wv a)
    | yes refl =
  ℰ-steps? d k (X⊑★ o) w {δt}
    (step (tag-untag ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g′ ⦄ ⦃ ★∼G = g ⦄
      ⦃ Gns = nonstar-X ⦄ wv))
    stay wv vr
    (to (𝒱-X★ d k o w {δt} {W} {Vr})
      (entry-≡ d k w {Vl = W} {Vr} eqT
        (from (star-X d k w α {W} {Vr}) a)))
untagAt d k w o eqT vr (tagged {Hᵍ = ‵ ι} wv a) =
  ℰ-blameStep d k (X⊑★ o) w (untagBad wv (λ ()))
untagAt d k w o eqT vr (tagged {Hᵍ = ★⇒★} wv a) =
  ℰ-blameStep d k (X⊑★ o) w (untagBad wv (λ ()))
untagAt d k w o eqT vr (tagged {Hᵍ = ∀★} wv a) =
  ℰ-blameStep d k (X⊑★ o) w (untagBad wv (λ ()))

-- the projection at the new name, kept
fromKept : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φt ∋ X₀ only) {α}
  → tag w α ≡ leaf δt X₀
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νX : ν ‼ α ≡ v) → v ≡ ★∼X → ∀ {Bns}
  → CastRel d k (★⊑★ {Φ = Φs}) (X⊑★ o) w δs δt
      (λ V → V ⟨ projVar {X = α} s x eq νX (id (＇ α)) Bns ⟩) (λ V → V)
fromKept d k w o eqT s kept refl νX vX {nonstar-X} = castRel λ vl vr a →
  untagAt d k w o eqT vr (starView d k w vl a)
fromKept d k w o eqT s sealed⁻ refl νX ()
fromKept d k w o eqT s sealed⁺ () νX vX

-- the new name's tag: its own leaf
tG : (w : World) → NewOnly w → Entry (suc (ΔL w)) (ΔR w)
tG w nw = entryᴼ nw

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (nw : NewOnly w) where

  hypGen : CastHyp (only Φs) (only Φt) d (leftW w (tG w nw))
    (δT h nw (tG w nw)) (genᵐ ν) ν′
  hypGen = record
    { σL = extsᵗ (σL h)
    ; sL = gen-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; es = entries (δS h nw (tG w nw))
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
    module V {w‴} (e‴ : w‴ ⊒ leftW w (tG w nw))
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
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (rights δ) (σR h) C′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (tyR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  cG = (gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★

  Lg : Term (ΔL w)
  Lg = castˢ (eL h) (subst∼ (sL h) cG) Vl

  module Clause {n} (a : 𝒱 d n p w (srcI h) Vl Vr) {w′} (e : w′ ⊒ w)
      {n′} (le : n′ ≤ n) (nw : NewOnly w′) where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
    t = tG w′ nw
    W₀ = leftW w′ t
    h₂ = hypGen h′ nw

    RI : RenI (wk-onlyᴿ {Ψ = Φs}) (srcI h′ ↑ᴼ nw) (δS h′ nw t)
    rr≡ RI Y = refl
    rleaf RI X = refl

    -- the source, weakened past the new name
    src : ∀ {s} → s ≤ n′
      → 𝒱 d s (wk-onlyᵖ p) W₀ (srcI h₂) (⇑ᵗᵐ Vl′) Vr′
    src {s} s≤ =
      (to (𝒱-substR d s (renameᵗ-id C′) (renᵖ wk-onlyᴿ p) W₀)
          (to (𝒱-ren d s wk-onlyᴿ p W₀ RI)
            (subst (𝒱 d s p W₀ (srcI h′ ↑ᴼ nw) (⇑ᵗᵐ Vl′))
              (renameᵗᵐ-id Vr′)
              (𝒱-mono d s p (leftW⊒ w′ t)
                (𝒱-mono d s p e
                  (𝒱-down d (≤-trans s≤ le) p w a))))))

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-only h′ nw t {B = C′}
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) C′)
        (Typedᴿ-mono e tyR))

    K : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δT h′ nw t)
          (castˢ (eL h₂) (subst∼ (sL h₂) c) (⇑ᵗᵐ Vl′)) Vr′
    K {s} s≤ =
      ih d s (wk-onlyᵖ p) r₁ W₀ h₂
        (PreB-only h′ nw t (PreB-↑ preC e))
        (renameᵗᵐ-preserves-Value wk↪ᵗ vl′) vr′ (typedH , src s≤)

    body : ℰ d n′ r₁ W₀ (δT h′ nw t)
      (castˢ (eL h′) (subst∼ (sL h′) cG) Vl′ •) Vr′
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (stepG c A≢★ (sL h′) (eL h′) vl′)
        (λ s≤ → (K s≤))

    out : Σ[ t′ ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t′)
        (λ {m} le′ w″ e′ → 𝒱 d m r₁ w″
          (extOnlyI (entryᴼ nw) ((δ ↑ᴵ e) ↑ᴼ nw) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Lg •) (renameᵗᵐ (ρS e) Vr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) cG Vl′)))
      refl body

  allG : ∀ {n} → 𝒱 d n p w (srcI h) Vl Vr → Only d n r₁ w δ Lg Vr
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
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n (∀⊑ b z r₁) w δ
      (castˢ (eL h) (subst∼ (sL h) ((gen c) A≢★)) Vl) Vr
caseLGen ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ec ni ih d n p b z r₁ w h pC vl vr
    (ty , a) =
  ℰ-value d n (∀⊑ b z r₁) w (genValueL c A≢★ ec ni (sL h) (eL h) vl) vr
    (toAll d n p b z r₁ w (shapeG c A≢★) vr a
      (MainG.allG c A≢★ ih d p r₁ w h pC vl vr ty a))
