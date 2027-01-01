module proof.LR.CastCases3 where

-- File Charter:
--   * The cast lemma with the left cast alone (`proof.LR.CastLemma`,
--     `CastCaseL`; the right value does not move) at a left injection
--     or projection (notes/logrel-dgg.md, "The left cast alone"):
--       - `case!L`: a left `c !`.  At a ground variable it is the base
--         case `VarI.toO`.  At a closed ground G: if c is the identity
--         at G, the left is a value, an injection; otherwise the left
--         takes its `ground` step and the
--         hypothesis at c, at `G ⊑ ★`, is followed by the injection.
--         If c is not the identity but its source and G are equal after
--         the interpretation, a variable at which c injects or projects
--         is read as `★`, which `CastHyp.starFree` excludes
--         (`collapse!ι`, `collapse!⇒`, `collapse!∀`).
--       - `case？L`: a left `？ c`, the mirror.  At a ground variable it
--         is `VarI.fromO`.  At `ι` and `★⇒★`: the left projects a value
--         related at `★` (`starView`; a mismatched tag blames,
--         `untagBad`), at `G ⊑ ★` (`projι`, `proj⇒`, `proj∀`); if c is
--         not the identity, after its `expand` step and before the
--         hypothesis at c in the projection's future (`expandStep`);
--         the collapse is excluded as for `!` (`collapse？ι`,
--         `collapse？⇒`, `collapse？∀`).
--     Against a right `id ★` both follow by `dropIdR`.
--   * Plumbing: `★⊑★` and functions between `★` and `★` do not read the
--     correspondence or the interpretation (`★-at`, `★≤-at`,
--     `fun★-at`, `all★-at`); `⇒⊑★` from the `★⇒★` payload
--     (`funOfStar`).  The `∀★` payload of `★` is the relation at
--     `∀X.★ ⊑ ★` (`all★-at`).

open import Data.Empty using (⊥-elim; ⊥)
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; ℕ; suc)
open import Data.Nat.Properties using (≤-trans)
open import Data.Product using (_,_; Σ-syntax; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≢_; refl; subst; sym;
  _≡_; trans; cong; cong₂)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import CastTerms using ($; Term; Value; _⟨_⟩; _《_》; all; blame; fun; inj;
  seal; ƛ_; Λ_; νᵥ)
open import Coercion using (⌈_⌉; ⌈_⌉ˢ)
import Coercion as C
open import Reduction using (_—→_; expand; ground; tag-untag; tag-untag-bad)
open import proof.TypeSafety.Progress using (from-ground; other; same;
  to-ground; no-to-base)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import proof.LR.Precision
open import proof.LR.CastLemma using (castˢ; run; CastCaseL; CastHyp;
  CastHyp-↑; VarI; eL; sL; srcI; starFree; varW; σL; σR; ren≡★)
open import proof.LR.Relation
open import proof.LR.Frame using (Frame; cast; plug; renameFrame)
open import proof.LR.InterpProps using (ℰᵍ-≡)
open import proof.LR.Monotone using (star-down; 𝒱-down)
open import proof.LR.Expression using (ℰ-bind₂; ℰ-bind₂ᵀ; ℰ-value)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.IdentityCast using (ℰ-stepL≤)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.CastCases using (ℰ-blameStep; castVar)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses
open import proof.LR.Iff using (to; ⇔-id)

private
------------------------------------------------------------------------
-- A cast that is the identity at its ground only after the
-- interpretation does not occur (`CastHyp.starFree`)
------------------------------------------------------------------------

  dyn≢ : ∀ {v} → v ≡ X∼★ → v ≢ X∼X
  dyn≢ refl ()

  gen≢ : ∀ {v} → v ≡ ★∼X → v ≢ X∼X
  gen≢ refl ()

  cross≢ : ∀ {v} → v ≡ ★∼X∼★ → v ≢ X∼X
  cross≢ refl ()

  -- a cast from a variable into `★` injects it, at a mode not `X∼X`
  varTo★ : ∀ {Θ} {μ : Env∼ Θ} {X} → μ ⊢ ＇ X ∼ ★ → μ ‼ X ≢ X∼X
  varTo★ (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = X∼★ᵍ m ⦄ c) e with castVar c
  varTo★ (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = X∼★ᵍ m ⦄ c) e | inj₁ refl =
    dyn≢ m e
  varTo★ (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = X∼★ᵍ m ⦄ c) e | inj₂ (() , _)
  varTo★ (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = X∼★ᶜ m ⦄ c) e with castVar c
  varTo★ (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = X∼★ᶜ m ⦄ c) e | inj₁ refl =
    cross≢ m e
  varTo★ (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = X∼★ᶜ m ⦄ c) e | inj₂ (() , _)
  varTo★ (_! ⦃ Gᵍ = ‵ ι ⦄ c) e = no-to-base c var-∈
  varTo★ (_! ⦃ Gᵍ = ★⇒★ ⦄ c) e =
    var-to-nonstar-nonvar-impossible c nonvar-fun nonstar-⇒
  varTo★ (_! ⦃ Gᵍ = ∀★ ⦄ c) e =
    var-to-nonstar-nonvar-impossible c nonvar-all nonstar-∀

  -- a cast from `★` into a variable projects it, at a mode not `X∼X`
  ★toVar : ∀ {Θ} {μ : Env∼ Θ} {X} → μ ⊢ ★ ∼ ＇ X → μ ‼ X ≢ X∼X
  ★toVar c e with castVar c
  ★toVar c e | inj₁ ()
  ★toVar c e | inj₂ (refl , inj₁ m) = gen≢ m e
  ★toVar c e | inj₂ (refl , inj₂ m) = cross≢ m e

  unflip : ∀ {Θ} (μ : Env∼ Θ) X → flipᵐ μ ‼ X ≢ X∼X → μ ‼ X ≢ X∼X
  unflip μ X ne e = ne (trans (flipᵐ-‼ μ X) (cong flipVar∼ e))

  -- a type sent to `★` is `★` or a variable sent to `★`
  data To★ {Θ Θ′} (σ : Θ ⇒ˢ Θ′) : Ty Θ → Set where
    is★ : To★ σ ★
    isVar : ∀ {Z} → σ Z ≡ ★ → To★ σ (＇ Z)

  to★ : ∀ {Θ Θ′} (σ : Θ ⇒ˢ Θ′) (A : Ty Θ) → substᵗ σ A ≡ ★ → To★ σ A
  to★ σ ★ eq = is★
  to★ σ (＇ Z) eq = isVar eq
  to★ σ (‵ ι) ()
  to★ σ (A ⇒ B) ()
  to★ σ (`∀ A) ()

  unAll : ∀ {Θ} {A B : Ty (suc Θ)} → `∀ A ≡ `∀ B → A ≡ B
  unAll refl = refl

  un⇒ : ∀ {Θ} {A B C D : Ty Θ} → A ⇒ B ≡ C ⇒ D → A ≡ C × B ≡ D
  un⇒ refl = refl , refl

module _ {Θ Θ′} {ν : Env∼ Θ} {σ : Θ ⇒ˢ Θ′}
    (sf : ∀ Z → ν ‼ Z ≢ X∼X → σ Z ≢ ★) where

  private
    -- a source or target sent to `★` by σ is `★`
    ★Src : ∀ {μ : Env∼ Θ} {A} → (∀ Z → μ ‼ Z ≢ X∼X → ν ‼ Z ≢ X∼X)
      → μ ⊢ A ∼ ★ → substᵗ σ A ≡ ★ → A ≡ ★
    ★Src {A = A} m c eq with to★ σ A eq
    ★Src m c eq | is★ = refl
    ★Src {A = ＇ Z} m c eq | isVar e = ⊥-elim (sf Z (m Z (varTo★ c)) e)

    ★Tgt : ∀ {μ : Env∼ Θ} {A} → (∀ Z → μ ‼ Z ≢ X∼X → ν ‼ Z ≢ X∼X)
      → μ ⊢ ★ ∼ A → substᵗ σ A ≡ ★ → A ≡ ★
    ★Tgt {A = A} m c eq with to★ σ A eq
    ★Tgt m c eq | is★ = refl
    ★Tgt {A = ＇ Z} m c eq | isVar e = ⊥-elim (sf Z (m Z (★toVar c)) e)

    -- under a binder: a body sent to `★` whose variable 0 is the
    -- binder's
    ★Body : ∀ (A : Ty (suc Θ)) → substᵗ (extsᵗ σ) A ≡ ★
      → A ≡ ★ ⊎ Σ[ Z ∈ TyVar Θ ] (A ≡ ＇ fsuc Z × σ Z ≡ ★)
    ★Body A eq with to★ (extsᵗ σ) A eq
    ★Body ★ eq | is★ = inj₁ refl
    ★Body (＇ fzero) eq | isVar ()
    ★Body (＇ fsuc Z) eq | isVar e = inj₂ (Z , refl , ren≡★ fsuc e)

  collapse!⇒ : ∀ {A} (c : ν ⊢ A ∼ ★ ⇒ ★) → A ≢ ★ ⇒ ★ → substᵗ σ A ≡ ★ ⇒ ★ → ⊥
  collapse!⇒ (id a) ne eq = ne refl
  collapse!⇒ (c₁ ↦ c₂) ne eq =
    ne (cong₂ _⇒_ (★Tgt (unflip ν) c₁ (proj₁ (un⇒ eq)))
      (★Src (λ Z e → e) c₂ (proj₂ (un⇒ eq))))
  collapse!⇒ (？ c) ne ()
  collapse!⇒ ((inst c) n) ne ()

  collapse!∀ : ∀ {A} (c : ν ⊢ A ∼ `∀ ★) → A ≢ `∀ ★ → substᵗ σ A ≡ `∀ ★ → ⊥
  collapse!∀ (id a) ne eq = ne refl
  collapse!∀ (∀ᶜ_ {A = A₀} c₀) ne eq with ★Body A₀ (unAll eq)
  collapse!∀ (∀ᶜ c₀) ne eq | inj₁ refl = ne refl
  collapse!∀ (∀ᶜ c₀) ne eq | inj₂ (Z , refl , e) =
    sf Z (varTo★ c₀) e
  collapse!∀ (？ c) ne ()
  collapse!∀ (inst_ {A = A₀} ⦃ Anv ⦄ ⦃ z ⦄ c n) ne eq
      with ★Body A₀ (unAll eq)
  collapse!∀ (inst_ ⦃ Anv ⦄ ⦃ () ⦄ c n) ne eq | inj₁ refl
  collapse!∀ (inst_ ⦃ () ⦄ ⦃ z ⦄ c n) ne eq | inj₂ (Z , refl , e)
  collapse!∀ (gen_ ⦃ Bnv ⦄ ⦃ () ⦄ c n) ne eq
  collapse!∀ bot-elim ne ()

  collapse!ι : ∀ {A ι} (c : ν ⊢ A ∼ ‵ ι) → A ≢ ‵ ι → substᵗ σ A ≡ ‵ ι → ⊥
  collapse!ι {★} c ne ()
  collapse!ι {＇ Z} c ne eq = no-to-base c var-∈
  collapse!ι {‵ ι′} c ne refl = ne refl
  collapse!ι {A ⇒ B} c ne ()
  collapse!ι {`∀ A} c ne ()

  collapse？⇒ : ∀ {B} (c : ν ⊢ ★ ⇒ ★ ∼ B) → B ≢ ★ ⇒ ★ → ★ ⇒ ★ ≡ substᵗ σ B → ⊥
  collapse？⇒ (id a) ne eq = ne refl
  collapse？⇒ (c₁ ↦ c₂) ne eq =
    ne (cong₂ _⇒_ (★Src (unflip ν) c₁ (sym (proj₁ (un⇒ eq))))
      (★Tgt (λ Z e → e) c₂ (sym (proj₂ (un⇒ eq)))))
  collapse？⇒ (c !) ne ()
  collapse？⇒ ((gen c) n) ne ()

  collapse？∀ : ∀ {B} (c : ν ⊢ `∀ ★ ∼ B) → B ≢ `∀ ★ → `∀ ★ ≡ substᵗ σ B → ⊥
  collapse？∀ (id a) ne eq = ne refl
  collapse？∀ (∀ᶜ_ {B = B₀} c₀) ne eq with ★Body B₀ (sym (unAll eq))
  collapse？∀ (∀ᶜ c₀) ne eq | inj₁ refl = ne refl
  collapse？∀ (∀ᶜ c₀) ne eq | inj₂ (Z , refl , e) =
    sf Z (★toVar c₀) e
  collapse？∀ (c !) ne ()
  collapse？∀ (inst_ ⦃ Anv ⦄ ⦃ () ⦄ c n) ne eq
  collapse？∀ (gen_ {B = B₀} ⦃ Bnv ⦄ ⦃ z ⦄ c n) ne eq
      with ★Body B₀ (sym (unAll eq))
  collapse？∀ (gen_ ⦃ Bnv ⦄ ⦃ () ⦄ c n) ne eq | inj₁ refl
  collapse？∀ (gen_ ⦃ () ⦄ ⦃ z ⦄ c n) ne eq | inj₂ (Z , refl , e)
  collapse？∀ bot-intro ne ()

  collapse？ι : ∀ {B ι} (c : ν ⊢ ‵ ι ∼ B) → B ≢ ‵ ι → ‵ ι ≡ substᵗ σ B → ⊥
  collapse？ι (id a) ne eq = ne refl
  collapse？ι (c !) ne ()
  collapse？ι ((gen c) n) ne ()

------------------------------------------------------------------------
-- Functions and `∀`s at `★` do not read the interpretation
------------------------------------------------------------------------

module _ {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} where

  -- functions from `★` to `★`
  fun★-at : ∀ d n w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V W}
    → funRel d n (★⊑★ {Φ = Φ₁}) ★⊑★ w δ₁ V W
    → funRel d n (★⊑★ {Φ = Φ₂}) ★⊑★ w δ₂ V W
  fun★-at d n w =
    to (funRel-cong d (agrees λ m e → ⇔-id) (agrees λ m e → ⇔-id) (λ e → refl))

  -- `∀X.★` with X dead, against an injection at `∀★`
  all★-at : ∀ d n w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V W}
    → allDeadStar d n (★⊑★ {Φ = dead Φ₁}) w δ₁ V W
    → allDeadStar d n (★⊑★ {Φ = dead Φ₂}) w δ₂ V W
  all★-at d n w =
    to (allDeadStar-cong d (allDead-cong d λ e np t → agrees λ m e′ → ⇔-id))

------------------------------------------------------------------------
-- Injections
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  -- at `★ ⇒ ★`: what `★` says of a value tagged there
  inj⇒ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {W Vr}
    → Value Vr → 𝒱 d k (⇒⊑★ (★⊑★ {Φ = Φ}) ★⊑★) w δ W Vr
    → starGround d k w ★⇒★ W Vr
  inj⇒ d k w (wr 《 i 》) (ij , f) = ij , fun★-at d k w f
  inj⇒ d k w (ƛ N) ()
  inj⇒ d k w (Λ v) ()
  inj⇒ d k w ($ κ) ()

------------------------------------------------------------------------
-- A left `!` alone
------------------------------------------------------------------------

-- the left takes its `ground` step; the cast into the ground is
-- related by `ih`, and its result injected by `K`
groundStep : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {G} (q : Φ ⊢ G ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (F : Frame (ΔL w)) {Ml M Mr}
  → Ml —→ plug F M
  → (∀ {s} → s ≤ n → ℰ d s q w δ M Mr)
  → (∀ {w′} (e : w′ ⊒ w) {k} → k ≤ n → ∀ {Ql Qr} → Value Ql → Value Qr
       → 𝒱 d k q w′ (δ ↑ᴵ e) Ql Qr
       → ℰ d k (★⊑★ {Φ = Φ}) w′ (δ ↑ᴵ e) (plug (renameFrame (ρL e) F) Ql)
           Qr)
  → ℰ d n (★⊑★ {Φ = Φ}) w δ Ml Mr
groundStep d n {Φ = Φ} q w {δ} F sl ih K =
  ℰ-stepL≤ d n (★⊑★ {Φ = Φ}) w {δ} sl (λ {s} s≤ →
    ℰ-bind₂ d s q (★⊑★ {Φ = Φ}) w {δ} {δ} (just F) nothing (ih s≤)
      (λ e k≤ ql qr r → K e (≤-trans k≤ s≤) ql qr r))

case!L : ∀ {Δ} {ν : Env∼ Δ} {A G : Ty Δ}
    ⦃ Gᵍ : Ground G ⦄ ⦃ G∼★ : ν ⊢ G ∼★ ⦄ (c : ν ⊢ A ∼ G)
    ⦃ Ans : NonStar A ⦄
  → CastCaseL c → CastCaseL (c !)
-- a ground variable: the base case
case!L ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ _)) ih d n (X⊑★ o)
    ★⊑★ w {δ} h pC vl vr (t , a) =
  run (VarI.toO (varW h) o eq to★-dynamic n) vl vr a
case!L ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ _)) ih d n (X⊑★ o)
    ★⊑★ w {δ} h pC vl vr (t , a) =
  run (VarI.toO (varW h) o eq to★-cross n) vl vr a
case!L ⦃ Gᵍ = ＇ X ⦄ (？ c) ⦃ Ans = () ⦄ ih
case!L ⦃ Gᵍ = ＇ X ⦄ c@((inst c₀) B≢★) ⦃ Ans = Ans ⦄ ih =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-all Ans)
-- a base type
case!L ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h pC vl vr hyp
    with to-ground (‵ ι) c
case!L ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ .(id (‵ ι)) ih d n {Φs} {Φt} p
    ★⊑★ w {δ}
    h pC {Vl} {Vr} vl vr (t , a) | same =
  ℰ-value d n (★⊑★ {Φ = Φt}) w {δ} (vl 《 inj 》) vr
    (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr) (⊑-unique p ι⊑★) a)
case!L {A = A} ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G
    with substᵗ (σL h) A ≟Ty ‵ ι
case!L {A = A} ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G | yes eq =
  ⊥-elim (collapse!ι (starFree h) c A≢G eq)
case!L {A = A} ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h
    pC vl vr (t , a) | other A≢G | no neq =
  groundStep d n (ι⊑★ {Φ = Φt}) w {δ}
    (cast ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (id (‵ ι)) ⦃ Ans = nonstar-ι ⦄ ⌉)
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vl neq)
    (λ s≤ → ih d _ p ι⊑★ w h pC vl vr (t , 𝒱-down d s≤ p w a))
    (λ {w′} e {k} k≤ ql qr r →
      ℰ-value d k (★⊑★ {Φ = Φt}) w′ {δ ↑ᴵ e} (ql 《 inj 》) qr r)
-- `★ ⇒ ★`
case!L ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h pC vl vr hyp
    with to-ground ★⇒★ c
case!L ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★) ih d n {Φs} {Φt} p
    ★⊑★ w {δ} h pC {Vl} {Vr} vl vr (t , a) | same =
  ℰ-value d n (★⊑★ {Φ = Φt}) w {δ} (vl 《 inj 》) vr
    (inj⇒ d n w vr
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr)
        (⊑-unique p (⇒⊑★ ★⊑★ ★⊑★)) a))
case!L {A = A} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G
    with substᵗ (σL h) A ≟Ty ★ ⇒ ★
case!L {A = A} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G | yes eq =
  ⊥-elim (collapse!⇒ (starFree h) c A≢G eq)
case!L {A = A} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h
    pC vl vr (t , a) | other A≢G | no neq =
  groundStep d n (⇒⊑★ ★⊑★ ★⊑★) w
    (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
      ⦃ Ans = nonstar-⇒ ⦄ ⌉)
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vl neq)
    (λ s≤ → ih d _ p (⇒⊑★ ★⊑★ ★⊑★) w h pC vl vr
      (t , 𝒱-down d s≤ p w a))
    (λ {w′} e {k} k≤ ql qr r →
      ℰ-value d k (★⊑★ {Φ = Φt}) w′ {δ ↑ᴵ e} (ql 《 inj 》) qr
        (inj⇒ d k w′ qr r))
-- `∀★`
case!L ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h pC vl vr hyp
    with to-ground ∀★ c
case!L ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★)) ih d n {Φs} {Φt} p
    ★⊑★ w {δ} h pC {Vl} {Vr} vl vr (t , a) | same =
  ℰ-value d n (★⊑★ {Φ = Φt}) w {δ} (vl 《 inj 》) vr
    (all★-at d n w
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr) (⊑-unique p (∀⊑★ ★⊑★)) a))
case!L {A = A} ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G
    with substᵗ (σL h) A ≟Ty `∀ ★
case!L {A = A} ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G | yes eq =
  ⊥-elim (collapse!∀ (starFree h) c A≢G eq)
case!L {A = A} ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ih d n {Φt = Φt} p
    ★⊑★ w {δ} h
    pC vl vr (t , a) | other A≢G | no neq =
  groundStep d n (∀⊑★ ★⊑★) w
    (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★)) ⦃ Ans = nonstar-∀ ⦄ ⌉)
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vl neq)
    (λ s≤ → ih d _ p (∀⊑★ ★⊑★) w h pC vl vr
      (t , 𝒱-down d s≤ p w a))
    (λ {w′} e {k} k≤ ql qr r →
      ℰ-value d k (★⊑★ {Φ = Φt}) w′ {δ ↑ᴵ e} (ql 《 inj 》) qr
        (all★-at d k w′ r))

------------------------------------------------------------------------
-- Projections
------------------------------------------------------------------------

-- a value related at `★` is an injection
data StarView (d : Dir) (k : ℕ) (w : World)
    : Term (ΔL w) → Term (storeR w) → Set₁ where
  tagged : ∀ {H} {Hᵍ : Ground H} {μ : Env∼ (ΔL w)} {H∼★ : μ ⊢ H ∼★}
      {Hns : NonStar H} {W Vr}
    → Value W → starGround d k w Hᵍ W Vr
    → StarView d k w
        (W ⟨ C._! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ ⌈ idᵍ Hᵍ ⌉ ⦃ Ans = Hns ⦄ ⟩)
        Vr

starView : ∀ d k w {Vl Vr} → Value Vl → star d k w Vl Vr
  → StarView d k w Vl Vr
starView d k w (wv 《 inj 》) a = tagged wv a
starView d k w (ƛ N) ()
starView d k w (Λ v) ()
starView d k w ($ κ) ()
starView d k w (v 《 fun 》) ()
starView d k w (v 《 all 》) ()
starView d k w (v 《 νᵥ A≢★ gs 》) ()
starView d k w (v 《 seal 》) ()

-- the `★ ⇒ ★` payload of `★`, at `★⇒★ ⊑ ★`
funOfStar : ∀ d k {Δ Δ′} {Φ : Corr Δ Δ′} w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {W Vr}
  → Value Vr → funStar d k (★⊑★ {Φ = []}) ★⊑★ w closedI W Vr
  → funStar d k (★⊑★ {Φ = Φ}) ★⊑★ w δ W Vr
funOfStar d k w (wr 《 i 》) (ij , f) = ij , fun★-at d k w f
funOfStar d k w (ƛ N) ()
funOfStar d k w (Λ v) ()
funOfStar d k w ($ κ) ()

-- a mismatched projection blames, the instances given explicitly
untagBad : ∀ {Θ} {V : Term Θ} {μ ν : Env∼ Θ} {G H : Ty Θ}
    {Gᵍ : Ground G} {Hᵍ : Ground H} {G∼★ : μ ⊢ G ∼★} {★∼H : ν ⊢★∼ H}
    {Gns : NonStar G} {Hns : NonStar H}
  → Value V → G ≢ H
  → V ⟨ C._! ⦃ Gᵍ = Gᵍ ⦄ ⦃ G∼★ = G∼★ ⦄ ⌈ idᵍ Gᵍ ⌉ ⦃ Ans = Gns ⦄ ⟩
      ⟨ C.？_ ⦃ Gᵍ = Hᵍ ⦄ ⦃ ★∼G = ★∼H ⦄ ⌈ idᵍ Hᵍ ⌉ ⦃ Bns = Hns ⦄ ⟩
    —→ blame
untagBad {Gᵍ = Gᵍ} {Hᵍ} {G∼★} {★∼H} {Gns} {Hns} v ne =
  tag-untag-bad ⦃ Gᵍ = Gᵍ ⦄ ⦃ Hᵍ = Hᵍ ⦄ ⦃ G∼★ = G∼★ ⦄ ⦃ ★∼H = ★∼H ⦄
    ⦃ Gns = Gns ⦄ ⦃ Hns = Hns ⦄ v ne

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  -- the projection `？ι` of a value related at `★`
  untagι : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)} {ι}
      {Vl Vr}
    → Value Vr → StarView d k w Vl Vr
    → ℰ d k (ι⊑★ {Φ = Φ} {ι = ι}) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = μ} (‵ ι))
                ⦃ Bns = nonstar-ι ⦄ ⌉ ⟩) Vr
  untagι d k w {δ} {ι = ι} vr
      (tagged {Hᵍ = ‵ ι′} {H∼★ = ι∼★} {Hns = nonstar-ι} wv a)
      with ι′ ≟Base ι
  untagι d k w {δ} {ι = ι} vr
      (tagged {Hᵍ = ‵ .ι} {H∼★ = ι∼★} {Hns = nonstar-ι} wv a)
      | yes refl =
    ℰ-stepL≤ d k (ι⊑★ {Φ = Φ} {ι = ι}) w {δ}
      (tag-untag ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ ★∼G = ★∼ι ⦄
        ⦃ Gns = nonstar-ι ⦄ wv)
      (λ s≤ → ℰ-value d _ (ι⊑★ {Φ = Φ} {ι = ι}) w {δ} wv vr
        (a))
  untagι d k w {δ} {ι = ι} vr
      (tagged {Hᵍ = ‵ ι′} {H∼★ = ι∼★} {Hns = nonstar-ι} wv a)
      | no ne =
    ℰ-blameStep d k (ι⊑★ {Φ = Φ} {ι = ι}) w {δ}
        (untagBad wv (λ { refl → ne refl }))
  untagι d k w {δ} {ι = ι} vr (tagged {Hᵍ = ＇ X} wv a) =
    ℰ-blameStep d k (ι⊑★ {Φ = Φ} {ι = ι}) w {δ} (untagBad wv (λ ()))
  untagι d k w {δ} {ι = ι} vr (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d k (ι⊑★ {Φ = Φ} {ι = ι}) w {δ} (untagBad wv (λ ()))
  untagι d k w {δ} {ι = ι} vr (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d k (ι⊑★ {Φ = Φ} {ι = ι}) w {δ} (untagBad wv (λ ()))

  projι : ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)} {ι}
      {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φ}) w δ Vl Vr
    → ℰ d n (ι⊑★ {Φ = Φ} {ι = ι}) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = μ} (‵ ι))
                ⦃ Bns = nonstar-ι ⦄ ⌉ ⟩) Vr
  projι d n w {δ} vl vr a = untagι d n w {δ} vr (starView d n w vl a)

  -- the projection `？(★⇒★)`
  untag⇒ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {Vl Vr}
    → Value Vr → StarView d k w Vl Vr
    → ℰ d k (⇒⊑★ (★⊑★ {Φ = Φ}) ★⊑★) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ} ★⇒★)
                ⦃ Bns = nonstar-⇒ ⦄ ⌉ ⟩) Vr
  untag⇒ d k w vr
      (tagged {Hᵍ = ★⇒★} {H∼★ = ⇒∼★} {Hns = nonstar-⇒} wv a) =
    ℰ-stepL≤ d k (⇒⊑★ ★⊑★ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄
        ⦃ Gns = nonstar-⇒ ⦄ wv)
      (λ s≤ → ℰ-value d _ (⇒⊑★ ★⊑★ ★⊑★) w wv vr
        (𝒱-down d s≤ (⇒⊑★ ★⊑★ ★⊑★) w (funOfStar d k w vr a)))
  untag⇒ d k w vr (tagged {Hᵍ = ＇ X} wv a) =
    ℰ-blameStep d k (⇒⊑★ ★⊑★ ★⊑★) w (untagBad wv (λ ()))
  untag⇒ d k w vr (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d k (⇒⊑★ ★⊑★ ★⊑★) w (untagBad wv (λ ()))
  untag⇒ d k w vr (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d k (⇒⊑★ ★⊑★ ★⊑★) w (untagBad wv (λ ()))

  proj⇒ : ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φ}) w δ Vl Vr
    → ℰ d n (⇒⊑★ (★⊑★ {Φ = Φ}) ★⊑★) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ} ★⇒★)
                ⦃ Bns = nonstar-⇒ ⦄ ⌉ ⟩) Vr
  proj⇒ d n w vl vr a = untag⇒ d n w vr (starView d n w vl a)

  -- the projection `？∀★`: the payload is the relation at `∀X.★ ⊑ ★`
  untag∀ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {Vl Vr}
    → Value Vr → StarView d k w Vl Vr
    → ℰ d k (∀⊑★ (★⊑★ {Φ = dead Φ})) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = μ} ∀★)
                ⦃ Bns = nonstar-∀ ⦄ ⌉ ⟩) Vr
  untag∀ d k w vr
      (tagged {Hᵍ = ∀★} {H∼★ = ∀∼★} {Hns = nonstar-∀} wv a) =
    ℰ-stepL≤ d k (∀⊑★ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ ★∼G = ★∼∀ ⦄
        ⦃ Gns = nonstar-∀ ⦄ wv)
      (λ s≤ → ℰ-value d _ (∀⊑★ ★⊑★) w wv vr
        (𝒱-down d s≤ (∀⊑★ ★⊑★) w (all★-at d k w a)))
  untag∀ d k w vr (tagged {Hᵍ = ＇ X} wv a) =
    ℰ-blameStep d k (∀⊑★ ★⊑★) w (untagBad wv (λ ()))
  untag∀ d k w vr (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d k (∀⊑★ ★⊑★) w (untagBad wv (λ ()))
  untag∀ d k w vr (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d k (∀⊑★ ★⊑★) w (untagBad wv (λ ()))

  proj∀ : ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φ}) w δ Vl Vr
    → ℰ d n (∀⊑★ (★⊑★ {Φ = dead Φ})) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = μ} ∀★)
                ⦃ Bns = nonstar-∀ ⦄ ⌉ ⟩) Vr
  proj∀ d n w vl vr a = untag∀ d n w vr (starView d n w vl a)

------------------------------------------------------------------------
-- A left `？` alone
------------------------------------------------------------------------

-- the left's `expand` step, the projection, then the hypothesis at c
-- in the future of the projection
expandStep : ∀ {Δ} {ν : Env∼ Δ} {G B : Ty Δ} (c : ν ⊢ G ∼ B) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} d n {Φs Φt : Corr Δ Δ′} (q : Φs ⊢ G ⊑ ★)
    (r : Φt ⊢ B ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) ★
  → ∀ {Ml M Vr} → Typedᴿ w ★ Vr
  → Ml —→ castˢ (eL h) (subst∼ (sL h) c) M
  → (∀ {s} → s ≤ n → ℰ d s q w (srcI h) M Vr)
  → ℰ d n r w δ Ml Vr
expandStep c ih d n q r w {δ} h pC t sl inner =
  ℰ-stepL≤ d n r w sl (λ {s} s≤ →
    ℰ-bind₂ᵀ d s q r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) c ⌉ˢ (eL h)))) nothing t (inner s≤)
      (λ e {k} k≤ {Ql} {Qr} ql qr r′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) c Ql)) refl
          (ih d k q r _ (CastHyp-↑ h e) (PreB-↑ pC e) ql qr (tq , r′))))

case？L : ∀ {Δ} {ν : Env∼ Δ} {G B : Ty Δ}
    ⦃ Gᵍ : Ground G ⦄ ⦃ ★∼G : ν ⊢★∼ G ⦄ (c : ν ⊢ G ∼ B)
    ⦃ Bns : NonStar B ⦄
  → CastCaseL c → CastCaseL (？ c)
-- a ground variable: the base case
case？L ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ _)) ih d n ★⊑★
    (X⊑★ o) w {δ} h pC vl vr (t , a) =
  run (VarI.fromO (varW h) o eq from★-dynamic n) vl vr a
case？L ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ _)) ih d n ★⊑★
    (X⊑★ o) w {δ} h pC vl vr (t , a) =
  run (VarI.fromO (varW h) o eq from★-cross n) vl vr a
case？L ⦃ Gᵍ = ＇ X ⦄ (_! c) ⦃ Bns = () ⦄ ih
case？L ⦃ Gᵍ = ＇ X ⦄ c@((gen c₀) A≢★) ⦃ Bns = Bns ⦄ ih =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-all Bns)
-- a base type
case？L ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ih d n {Φt = Φt} ★⊑★ r w {δ} h pC vl vr hyp
    with from-ground (‵ ι) c
case？L ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ .(id (‵ ι)) ih d n {Φt = Φt} ★⊑★ r w
    {δ} h pC vl vr (t , a) | same =
  subst (λ q → ℰ d n q w δ _ _) (⊑-unique ι⊑★ r)
    (projι {Φ = Φt} d n w {δ} vl vr a)
case？L {B = B} ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ih d n {Φt = Φt} ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G
    with substᵗ (σL h) B ≟Ty ‵ ι
case？L {B = B} ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ih d n {Φt = Φt} ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G | yes eq =
  ⊥-elim (collapse？ι (starFree h) c B≢G (sym eq))
case？L {B = B} ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ih d n {Φt = Φt} ★⊑★ r w {δ}
    h pC {Vl} {Vr} vl vr (t , a) | other B≢G | no neq =
  expandStep c ih d n ι⊑★ r w h pC t
    (expand ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vl
      (λ eq → neq (sym eq)))
    (λ s≤ → projι {Φ = Φt} d _ w {δ} vl vr
      (star-down d s≤ w {Vl} {Vr} a))
-- `★ ⇒ ★`
case？L ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ih d n ★⊑★ r w {δ} h pC vl vr hyp
    with from-ground ★⇒★ c
case？L ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ .(id ★ ↦ id ★) ih d n ★⊑★ r
    w {δ} h pC vl vr (t , a) | same =
  subst (λ q → ℰ d n q w δ _ _) (⊑-unique (⇒⊑★ ★⊑★ ★⊑★) r)
    (proj⇒ d n w vl vr a)
case？L {B = B} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G
    with substᵗ (σL h) B ≟Ty ★ ⇒ ★
case？L {B = B} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G | yes eq =
  ⊥-elim (collapse？⇒ (starFree h) c B≢G (sym eq))
case？L {B = B} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ih d n ★⊑★ r w {δ}
    h pC {Vl} {Vr} vl vr (t , a) | other B≢G | no neq =
  expandStep c ih d n (⇒⊑★ ★⊑★ ★⊑★) r w h pC t
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vl
      (λ eq → neq (sym eq)))
    (λ s≤ → proj⇒ d _ w vl vr (star-down d s≤ w {Vl} {Vr} a))
-- `∀★`: the payload is the relation at `∀X.★ ⊑ ★` (the dead clause)
case？L ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ih d n ★⊑★ r w {δ} h pC vl vr hyp
    with from-ground ∀★ c
case？L ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ .(∀ᶜ (id ★)) ih d n ★⊑★ r
    w {δ} h pC vl vr (t , a) | same =
  subst (λ q → ℰ d n q w δ _ _) (⊑-unique (∀⊑★ ★⊑★) r)
    (proj∀ d n w vl vr a)
case？L {B = B} ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G
    with substᵗ (σL h) B ≟Ty `∀ ★
case？L {B = B} ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G | yes eq =
  ⊥-elim (collapse？∀ (starFree h) c B≢G (sym eq))
case？L {B = B} ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ih d n ★⊑★ r w {δ}
    h pC {Vl} {Vr} vl vr (t , a) | other B≢G | no neq =
  expandStep c ih d n (∀⊑★ ★⊑★) r w h pC t
    (expand ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vl
      (λ eq → neq (sym eq)))
    (λ s≤ → proj∀ d _ w vl vr (star-down d s≤ w {Vl} {Vr} a))
