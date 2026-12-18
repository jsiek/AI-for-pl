module proof.LR.CaseBAllInst where

-- File Charter:
--   * A left `∀ᶜ c₁` against a right `inst c₁′` (`ν̅`), X left-only in
--     the source and the target (`∀⊑` to `∀⊑`; notes/logrel-dgg.md, "The
--     cast lemma: the case table", `∀instOnly`).  Example: left
--     `∀ᶜ (∀ᶜ (id Z ↦ id X))` on `∀X.∀Z.Z→X`, right `inst (？Y ↦ id ★)`
--     on `∀Y.Y→★`.
--   * Case 6's skeleton (`Case6`): the left is a value; the right runs
--     to a value U (`inst-cast-value`, allocating on the way); at a
--     clause of the target's left-only clause (new left name α) the left
--     takes `β-∀•`, and the right's run is replayed at the replay world
--     (`clauseFrom`).
--   * The replay starts at the right's cast-time term `Vr ⟨ inst … ⟩`,
--     over w's store: the source's left-only clause does not move the
--     right, so case 7's `MainO` core applies there as at a value cast.
--     The producer takes the source's clause at the same new name and
--     returns its tag (fix A+): the goal's clause world is the replay
--     world of `MainO`'s (`ℰ-world`).  The induction hypothesis relates
--     `c₁` against the whole `inst c₁′`.
--   * The left's step is `MainO`'s body cast, renamed into the replay
--     world (`stepL`, by `castRen` at the whole `∀ᶜ c₁`).

open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_)
open import Data.Nat.Properties using (≤⇒≤′; ≤′⇒≤; ≤-refl)
open import Data.Product using (Σ-syntax; _,_; proj₁)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; subst)

open import Types
open import Consistency
import Coercion as C
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; keepˢ; _⊢♯_)
open import CastTerms using (Term; Value; _⟨_⟩; _•; _《_》; all; blame;
  renameᵗᵐ)
open import Reduction using (_—→_; StoreChanges; β-∀•)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermRename using (renameᵗᵐ-id; _≈ᶜ_; castPacked)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_)
open import proof.LR.Relation
open import proof.LR.WorldProps using (⊒-trans; ∘↪-idʳ)
open import proof.LR.InterpProps using (ℰᵍ-map; ℰᵍ-≡; ℰ-resp; ≈ᴵ-trans;
  ≈ᴵ-sym; ↑ᴵ-trans; ↑ᴼ-resp; extOnlyI-resp)
open import proof.LR.Monotone using (𝒱≤-cast)
open import proof.LR.ConvLemma using (PreB; pre-typed)
open import proof.LR.Replay using (replayW; replayPre; replay-⊒)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; eL; sR; eR;
  σR; srcI; castˢ; renSE; renameˢ; only→𝒱; ℰ-runR; RunB; arrW;
  arrE)
open import proof.LR.CastCases using (subst∼-inst)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case7Body using (module MainO; δB≈)
open import proof.LR.Case6 using (module Skeleton; clauseFrom; rstage≤)
open import proof.LR.LemmaL using (ℰ-world)
open import proof.TypeSafety.InstValue using (inst-cast-value)

private
  -- casts under one term are equal
  inj : ∀ {Θ} {μ : Env∼ Θ} {A B A′ B′} {M M′ : Term Θ}
      {c : μ ⊢ A ⇝ B} {c′ : μ ⊢ A′ ⇝ B′}
    → M ⟨ c ⟩ ≡ M′ ⟨ c′ ⟩ → c ≈ᶜ c′
  inj refl = refl

  -- and so are the bodies of equal `∀ᶜ` casts
  injBody : ∀ {Θ} {μ : Env∼ Θ} {A B A′ B′}
      {c : extᵐ μ ⊢ A ⇝ B} {c′ : extᵐ μ ⊢ A′ ⇝ B′}
    → C.∀ᶜ c ≈ᶜ C.∀ᶜ c′ → c ≈ᶜ c′
  injBody refl = refl

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

module _ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′} (c₁ : extᵐ ν ⊢ C₁ ∼ A₁)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
    (ih : CastCase c₁ ((inst c₁′) B≢★))
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Cnv : NonVar C₁) (z : zero ∈ᵗ C₁) (q : only Φs ⊢ C₁ ⊑ `∀ C₁′)
    (Bnv : NonVar A₁) (zB : zero ∈ᵗ A₁) (r₁ : only Φt ⊢ A₁ ⊑ B′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C₁′)) (preA : PreB w (δr δ) (σR h) B′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Cnv z q) w (srcI h) Vl Vr)
  where

  open Skeleton c₁ c₁′ B≢★ d n Bnv zB r₁ w h vl vr using (cl; clρ;
    module AtNo)
  open MainO c₁ ((inst c₁′) B≢★) (λ ()) B≢★ ih d n Cnv z q Bnv zB r₁ w h
    preC preA vl vr hyp using (Ll; Rr; module Clause)

  -- a clause of the target's left-only clause, at the arrival of the
  -- right's run
  module AtClause {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
      (run : Rr —→^ K [ χs ] U) (vU : Value U)
      {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ₁} (st : Steps (pre w) χs p₁ ρ₁)
      {w′₀} (e₀ : w′₀ ⊒ arrW w st) (nw : NewOnly w′₀)
    where

    E : w′₀ ⊒ w
    E = ⊒-trans e₀ (arrE w st)

    -- the replay world over w's store, a future of w
    R₀ : World
    R₀ = replayW w′₀ (replayPre E) (ΣR w)

    E₀ : R₀ ⊒ w
    E₀ = replay-⊒ E

    -- the new left name at R₀ (R₀ and w′₀ have the same scopes)
    nw₀ : NewOnly R₀
    nw₀ = newOnly (entryᴼ nw) (only-ok nw)

    ρE : ρL E₀ ≡ ρL e₀
    ρE = ∘↪-idʳ (ρL e₀)

    δg : Interp (suc Δ) Δ′ (suc (ΔL w′₀)) (ΔR w′₀)
    δg = extOnlyI (＇ zero) (entryᴼ nw) (((δ ↑ᴵ arrE w st) ↑ᴵ e₀) ↑ᴼ nw)

    -- the left after its step, with `MainO`'s body cast at R₀
    Ml₁ : Term (suc (ΔL w′₀))
    Ml₁ = (renameᵗᵐ (ρL E₀) Vl •)
      ⟨ ⌈ subst∼ (ext-SubstEnv∼ (renSE (ρL E₀) (sL h))) c₁ ⌉ˢ
          (keepˢ (renameˢ (ρL E₀) (eL h))) ⟩

    stepL : renameᵗᵐ (ρL e₀) Ll • —→ Ml₁
    stepL =
      subst (λ π → renameᵗᵐ π Ll • —→ Ml₁) ρE
        (subst (λ k → renameᵗᵐ (ρL E₀) Ll •
                        —→ castPacked (renameᵗᵐ (ρL E₀) Vl •) k)
          (injBody (inj (castRen (ρL E₀) (sL h) (eL h) (∀ᶜ c₁) blame)))
          (β-∀• (renameᵗᵐ-preserves-Value (ρL E₀) vl)))

    -- at the replay world: `MainO`'s core, the right at its cast-time
    -- term, and the source's tag
    core : ∀ {s} → s ≤ n → Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
      ℰ d s r₁ (replayW (onlyW w′₀ nw t) (replayPre E) (ΣR w)) δg Ml₁ Rr
    core {s} s≤n =
      MC.t ,
      ℰ-world d s r₁ (λ { zero → refl ; (suc X) → refl })
        (ℰ-resp d s r₁ _
          (≈ᴵ-trans (δB≈ MC.h′ nw₀ MC.t)
            (extOnlyI-resp
              (↑ᴼ-resp (≈ᴵ-sym (↑ᴵ-trans δ e₀ (arrE w st))) nw)))
          (ℰᵍ-≡ refl
            (trans (sym (castRen (ρS E₀) (sR h) (eR h) ((inst c₁′) B≢★)
                          (renameᵗᵐ (ρS E₀) Vr)))
              (renameᵗᵐ-id Rr))
            (MC.core ≤-refl)))
      where
      module MC = Clause E₀ (≤⇒≤′ s≤n) nw₀

    -- the clause, from the replay
    clause : ∀ {m} → RunB d K m n → ∀ {n′} (le : n′ ≤′ m)
      → Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
          ℰᵍ d n′ (onlyW w′₀ nw t)
            (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″ (δg ↑ᴵ e′))
            (renameᵗᵐ (ρL e₀) Ll •) (renameᵗᵐ (ρS e₀) U)
    clause b le
        with clauseFrom d r₁ (arrE w st) e₀ nw δg stepL run vU (ΣR⊒ e₀)
               (λ rs → core (rstage≤ d rs (≤′⇒≤ le) b ≤-refl))
    clause b le | t , r =
      t , ℰᵍ-map d _ _
            (λ le′ w″ e′ V V′ a → 𝒱≤-cast d le′ (≤′-trans le′ le) r₁ w″ a)
            r

  -- the right runs to a value; the left is one
  fromRun : ∀ {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
    → Rr —→^ K [ χs ] U → Value U
    → ℰ d n (∀⊑ Bnv zB r₁) w δ Ll Rr
  fromRun run vU =
    ℰ-runR d (∀⊑ Bnv zB r₁) w (vl 《 all 》) run vU
      (λ st {m} b → only→𝒱 d m Bnv zB r₁ B≢★ (arrW w st)
        (λ {w′₀} e₀ {n′} le nw → AtClause.clause run vU st e₀ nw b le))

  -- the row: the right's cast is an `inst` (`subst∼-inst`), and it
  -- reaches a value (`inst-cast-value`)
  ∀instOnlyO : ΣR w ⊢♯ ⌈ subst∼ (sR h) ((inst c₁′) B≢★) ⌉ˢ (eR h)
    → ℰ d n (∀⊑ Bnv zB r₁) w δ Ll Rr
  ∀instOnlyO val with subst∼-inst (sR h) c₁′ B≢★
  ∀instOnlyO val | ne , eq
      with inst-cast-value ⦃ AtNo.nvA ne ⦄ ⦃ AtNo.zA ne ⦄ vr
             (pre-typed preC (proj₁ hyp))
             (subst (λ cc → ΣR w ⊢♯ ⌈ cc ⌉ˢ (eR h)) eq val)
  ∀instOnlyO val | ne , eq | K , Θ′ , χs , U , run , vU =
    fromRun (subst (λ cc → Vr ⟨ ⌈ cc ⌉ˢ (eR h) ⟩ —→^ K [ χs ] U) (sym eq)
      run) vU
