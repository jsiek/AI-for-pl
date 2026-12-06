{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Closure (res : Resizing) where

-- File Charter:
--   * The closure lemma, left side (notes/parametricity.md, Sections 5
--     and 8): the value relation is closed under an identity wrapper on
--     the left value, a reflexive cast (`Refl`) or a seal-free
--     conversion (`SealFree↑`, `SealFree↓`) whose type is the left type
--     of the relation (`wrapLℰ`; for inert wrappers `wrapL𝒱`).
--   * Syntax: the endpoints of an identity wrapper agree (`Refl-eq`,
--     `SF↑-eq`, `SF↓-eq`); reflexive casts are preserved by
--     substitution (`Refl-[]`); wrapper frames (`WrapF`) and their
--     weakening.
--   * Induction on the stage (every case takes a left step), then the
--     type.  At a variable the closure `Close` absorbs the wrapper
--     (decision A′); a non-inert wrapper steps away; at `⇒` the halves
--     wrap the argument and the result; at `∀ᶜ` the instance of the
--     cast, `c [ T ]ᶜ`, wraps the instance; at `` `∀↑ ``/`` `∀↓ `` the
--     left allocates a name β, the value's `∀` clause is used at β with
--     `SealedL`, the inner conversion is wrapped by induction and the
--     reveal of β is `revLℰ kitSL`.

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst)

open import Types
open import Consistency
open import Conversion
open import CastTerms hiding (subst)
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (ℰ-bind; wkF)
open import proof.Param.BindSide res
open import proof.Param.Compat res using (Cont-app₂)
open import proof.Param.RevealSyntax res
open import proof.Param.RevealKit res
open import proof.Param.Reveal res using (𝒱-wrapL; idStepL; exts-wkL′;
  exts-σ; bind-ann; σR-agree; reveal-∀-step; conceal-∀-step; NewL;
  spNew; stepNew; SetupL-new; revLℰ)
open import proof.LR.Frame using (Frame; plug; cast; reveal; conceal; app₂)
open import proof.LR.SubstLemma using (substᵗ-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- Identity wrappers: syntax
------------------------------------------------------------------------

Refl-eq : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} {c : μ ⊢ A ∼ B}
  → Refl c → A ≡ B
Refl-eq refl-id = refl
Refl-eq (refl-↦ rc rd) = cong₂ _⇒_ (sym (Refl-eq rc)) (Refl-eq rd)
Refl-eq (refl-∀ rc) = cong `∀ (Refl-eq rc)

mutual
  SF↑-eq : ∀ {Δ} {A B : Ty Δ} {c : Conv↑ Δ A B} → SealFree↑ c → A ≡ B
  SF↑-eq sf-id↑ = refl
  SF↑-eq (sf-↦↑ c d) = cong₂ _⇒_ (sym (SF↓-eq c)) (SF↑-eq d)
  SF↑-eq (sf-∀↑ c) = cong `∀ (SF↑-eq c)

  SF↓-eq : ∀ {Δ} {A B : Ty Δ} {c : Conv↓ Δ A B} → SealFree↓ c → A ≡ B
  SF↓-eq sf-id↓ = refl
  SF↓-eq (sf-↦↓ c d) = cong₂ _⇒_ (sym (SF↑-eq c)) (SF↓-eq d)
  SF↓-eq (sf-∀↓ c) = cong `∀ (SF↓-eq c)

Refl-transport : ∀ {Δ} {μ ν : Env∼ Δ} {A B : Ty Δ} (eq : Env∼Eq μ ν)
  {c : μ ⊢ A ∼ B} → Refl c → Refl (transport-env∼ eq c)
Refl-transport eq refl-id = refl-id
Refl-transport eq (refl-↦ rc rd) =
  refl-↦ (Refl-transport (flipEnv∼Eq eq) rc) (Refl-transport eq rd)
Refl-transport eq (refl-∀ rc) = refl-∀ (Refl-transport (extEnv∼Eq eq) rc)

Refl-sym : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} {c : μ ⊢ A ∼ B}
  → Refl c → Refl (sym∼ c)
Refl-sym refl-id = refl-id
Refl-sym (refl-↦ rc rd) = refl-↦ (Refl-sym rc) (Refl-sym rd)
Refl-sym (refl-∀ rc) = refl-∀ (Refl-transport flip-extᵐ (Refl-sym rc))

Refl-refl : ∀ {Δ} {μ : Env∼ Δ} (A : Ty Δ) → Refl (refl∼ {μ = μ} A)
Refl-refl (＇ X) = refl-id
Refl-refl (‵ ι) = refl-id
Refl-refl ★ = refl-id
Refl-refl (A ⇒ B) = refl-↦ (Refl-refl A) (Refl-refl B)
Refl-refl (`∀ A) = refl-∀ (Refl-refl A)

Refl-subst : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′}
  (s : SubstEnv∼ μ ν σ) → (∀ X → Refl (SubstEnv∼.self s X))
  → {A B : Ty Δ} {c : μ ⊢ A ∼ B} → Refl c → Refl (subst∼ s c)
Refl-subst s sX (refl-id {a = ＇ X}) = sX X
Refl-subst s sX (refl-id {a = ‵ ι}) = refl-id
Refl-subst s sX (refl-id {a = ★}) = refl-id
Refl-subst s sX (refl-↦ rc rd) =
  refl-↦ (Refl-subst (flip-SubstEnv∼ s) (λ X → Refl-sym (sX X)) rc)
    (Refl-subst s sX rd)
Refl-subst {ν = ν} s sX (refl-∀ rc) =
  refl-∀ (Refl-subst (ext-SubstEnv∼ s) sX′ rc)
  where
  sX′ : ∀ X → Refl (SubstEnv∼.self (ext-SubstEnv∼ s) X)
  sX′ zero = refl-id
  sX′ (suc X) = Refl-ren {μ′ = extᵐ ν} suc (λ Y → refl) (sX X)

Refl-[] : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty (suc Δ)} {c : extᵐ μ ⊢ A ∼ B}
  (C : Ty Δ) → Refl c → Refl (c [ C ]ᶜ)
Refl-[] C rc = Refl-subst _ (λ X → Refl-refl (singleSubᵗ C X)) rc

-- opening a ∀ body under an interpretation
open-σL : (ρ : Interp Δ m n) (E : Entry m n) (B : Ty (suc Δ))
  → substᵗ (extsᵗ (σL ρ)) B [ entryL E ]ᵗ ≡ substᵗ (σL (E ∷ ρ)) B
open-σL ρ E B =
  trans (substᵗ-∘ (singleSubᵗ (entryL E)) (extsᵗ (σL ρ)) B)
    (substᵗ-cong B pt)
  where
  pt : ∀ X → substᵗ (singleSubᵗ (entryL E)) (extsᵗ (σL ρ) X)
    ≡ σL (E ∷ ρ) X
  pt zero = refl
  pt (suc X) = shift-openᵗ (σL ρ X) (entryL E)

open-σR : (ρ : Interp Δ m n) (E : Entry m n) (B : Ty (suc Δ))
  → substᵗ (extsᵗ (σR ρ)) B [ entryR E ]ᵗ ≡ substᵗ (σR (E ∷ ρ)) B
open-σR ρ E B =
  trans (substᵗ-∘ (singleSubᵗ (entryR E)) (extsᵗ (σR ρ)) B)
    (substᵗ-cong B pt)
  where
  pt : ∀ X → substᵗ (singleSubᵗ (entryR E)) (extsᵗ (σR ρ) X)
    ≡ σR (E ∷ ρ) X
  pt zero = refl
  pt (suc X) = shift-openᵗ (σR ρ X) (entryR E)

------------------------------------------------------------------------
-- Wrapper frames
------------------------------------------------------------------------

-- one identity wrapper whose source type is T
data WrapF {m} (T : Ty m) : Frame m → Set where
  wf-cast : ∀ {μ : Env∼ m} {A B} {c : μ ⊢ A ∼ B}
    → A ≡ T → Refl c → WrapF T (cast c)
  wf-up : ∀ {A B} {c : Conv↑ m A B} → A ≡ T → SealFree↑ c → WrapF T (reveal c)
  wf-down : ∀ {A B} {c : Conv↓ m A B}
    → A ≡ T → SealFree↓ c → WrapF T (conceal c)

WrapF-ty : ∀ {T T′ : Ty m} {F} → T ≡ T′ → WrapF T F → WrapF T′ F
WrapF-ty refl wf = wf

WrapF-wk : (p : m ≼ m′) {T : Ty m} {F : Frame m}
  → WrapF T F → WrapF (wkTy p T) (wkF p F)
WrapF-wk p (wf-cast {μ = μ} refl rc) =
  wf-cast refl
    (Refl-ren {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) rc)
WrapF-wk p (wf-up refl c) = wf-up refl (SealFree↑-ren (wkFin p) c)
WrapF-wk p (wf-down refl c) = wf-down refl (SealFree↓-ren (wkFin p) c)

-- an inert identity step at an arrow: what applying it does
record Dec⇒ (A B : Ty m) (V W X : Term m) : Set where
  field
    F₁ F₂ : Frame m
    wf₁ : WrapF A F₁
    wf₂ : WrapF B F₂
    step : W · X —→ plug F₂ (V · plug F₁ X)

dec⇒ : ∀ {A B : Ty m} {V W X : Term m}
  → IdStep (A ⇒ B) V W → Value V → Value X → Dec⇒ A B V W X
dec⇒ (id-↦ refl rc rd) v x = record
  { F₁ = cast _ ; F₂ = cast _ ; wf₁ = wf-cast (Refl-eq rc) rc
  ; wf₂ = wf-cast refl rd ; step = β-⇒ v x }
dec⇒ (id-↦↑ refl c d) v x = record
  { F₁ = conceal _ ; F₂ = reveal _ ; wf₁ = wf-down (SF↓-eq c) c
  ; wf₂ = wf-up refl d ; step = β-reveal-⇒ v x }
dec⇒ (id-↦↓ refl c d) v x = record
  { F₁ = reveal _ ; F₂ = conceal _ ; wf₁ = wf-up (SF↑-eq c) c
  ; wf₂ = wf-down refl d ; step = β-conceal-⇒ v x }
dec⇒ (id-∀ () rc) v x
dec⇒ (id-∀↑ () c) v x
dec⇒ (id-∀↓ () c) v x

IdStep-ty : ∀ {T T′ : Ty m} {V W} → T ≡ T′ → IdStep T V W → IdStep T′ V W
IdStep-ty refl st = st

∀ᶜ-step : ∀ {V : Term m} {μ : Env∼ m} {A B : Ty (suc m)} {Ann : Ty (suc m)}
  {C : Ty m} {c : extᵐ μ ⊢ A ∼ B}
  → Value V → B ≡ Ann
  → (V ⟨ ∀ᶜ c ⟩) ⦂∀ Ann [ C ] —→ (V ⦂∀ A [ C ]) ⟨ c [ C ]ᶜ ⟩
∀ᶜ-step v refl = β-∀ v refl

------------------------------------------------------------------------
-- The left closure lemma
------------------------------------------------------------------------

mutual
  wrapLℰ : ∀ k {m n} {w : World k m n} (ρ : Interp Δ m n) (A : Ty Δ)
    {F : Frame m} {V : Term m} {V′ : Term n}
    → WrapF (substᵗ (σL ρ) A) F → Value V → Value V′ → 𝒱 k w ρ A V V′
    → ℰ k w ρ A (plug F V) V′
  wrapLℰ k ρ A (wf-cast eq refl-id) v v′ h =
    idStepL k ρ A (β-id v) v v′ h
  wrapLℰ k ρ A (wf-cast eq (refl-↦ rc rd)) v v′ h =
    ℰ-val k (v 《 fun 》) v′ (wrapL𝒱 k ρ A (id-↦ eq rc rd) v v′ h)
  wrapLℰ k ρ A (wf-cast eq (refl-∀ rc)) v v′ h =
    ℰ-val k (v 《 all 》) v′ (wrapL𝒱 k ρ A (id-∀ eq rc) v v′ h)
  wrapLℰ k ρ A (wf-up eq sf-id↑) v v′ h =
    idStepL k ρ A (id-reveal v) v v′ h
  wrapLℰ k ρ A (wf-up eq (sf-↦↑ c d)) v v′ h =
    ℰ-val k (v ↑ fun) v′ (wrapL𝒱 k ρ A (id-↦↑ eq c d) v v′ h)
  wrapLℰ k ρ A (wf-up eq (sf-∀↑ c)) v v′ h =
    ℰ-val k (v ↑ all) v′ (wrapL𝒱 k ρ A (id-∀↑ eq c) v v′ h)
  wrapLℰ k ρ A (wf-down eq sf-id↓) v v′ h =
    idStepL k ρ A (id-conceal v) v v′ h
  wrapLℰ k ρ A (wf-down eq (sf-↦↓ c d)) v v′ h =
    ℰ-val k (v ↓ fun) v′ (wrapL𝒱 k ρ A (id-↦↓ eq c d) v v′ h)
  wrapLℰ k ρ A (wf-down eq (sf-∀↓ c)) v v′ h =
    ℰ-val k (v ↓ all) v′ (wrapL𝒱 k ρ A (id-∀↓ eq c) v v′ h)

  wrapL𝒱 : ∀ k {m n} {w : World k m n} (ρ : Interp Δ m n) (A : Ty Δ)
    {V W : Term m} {V′ : Term n}
    → IdStep (substᵗ (σL ρ) A) V W → Value V → Value V′ → 𝒱 k w ρ A V V′
    → 𝒱 k w ρ A W V′
  wrapL𝒱 zero ρ A st v v′ h = tt
  wrapL𝒱 (suc k) ρ (＇ X) st v v′ h = 𝒱-wrapL (suc k) ρ X st h
  wrapL𝒱 (suc k) ρ (‵ ι) (id-↦ () rc rd) v v′ h
  wrapL𝒱 (suc k) ρ (‵ ι) (id-∀ () rc) v v′ h
  wrapL𝒱 (suc k) ρ (‵ ι) (id-↦↑ () c d) v v′ h
  wrapL𝒱 (suc k) ρ (‵ ι) (id-∀↑ () c) v v′ h
  wrapL𝒱 (suc k) ρ (‵ ι) (id-↦↓ () c d) v v′ h
  wrapL𝒱 (suc k) ρ (‵ ι) (id-∀↓ () c) v v′ h
  wrapL𝒱 (suc k) ρ ★ (id-↦ () rc rd) v v′ h
  wrapL𝒱 (suc k) ρ ★ (id-∀ () rc) v v′ h
  wrapL𝒱 (suc k) ρ ★ (id-↦↑ () c d) v v′ h
  wrapL𝒱 (suc k) ρ ★ (id-∀↑ () c) v v′ h
  wrapL𝒱 (suc k) ρ ★ (id-↦↓ () c d) v v′ h
  wrapL𝒱 (suc k) ρ ★ (id-∀↓ () c) v v′ h
  wrapL𝒱 (suc k) ρ (A ⇒ B) st v v′ h = wrapL⇒ k ρ A B st v v′ h
  wrapL𝒱 (suc k) ρ (`∀ B) st v v′ h = wrapL∀ k ρ B st v v′ h

  wrapL⇒ : ∀ k {m n} {w : World (suc k) m n} (ρ : Interp Δ m n)
    (A B : Ty Δ) {V W : Term m} {V′ : Term n}
    → IdStep (substᵗ (σL ρ) (A ⇒ B)) V W → Value V → Value V′
    → 𝒱 (suc k) w ρ (A ⇒ B) V V′ → 𝒱 (suc k) w ρ (A ⇒ B) W V′
  wrapL⇒ k {w = w} ρ A B {V} {W} {V′} st v v′ (h₀ , hf) =
    wrapL𝒱 k ρ (A ⇒ B) st v v′ h₀ , up (λ {m′} {n′} → fun′ {m′} {n′})
    where
    fun′ : ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
      (X : Term m′) (X′ : Term n′) → Value X → Value X′
      → 𝒱 (suc k) w′ (ρ ↑ᴵ e) A X X′
      → ℰ (suc k) w′ (ρ ↑ᴵ e) B (wkTm (leL e) W · X) (wkTm (leR e) V′ · X′)
    fun′ w′ e X X′ u u′ hX =
      ℰ-antiL k (pure-step (Dec⇒.step d))
        (ℰ-bindL k (Dec⇒.F₂ d)
          (ℰ-bind k (app₂ (wkTm p V) wv) (app₂ (wkTm q V′) wv′)
            (wrapLℰ k (ρ ↑ᴵ e) A
              (WrapF-ty (sym (subst-wkL p q ρ A)) (Dec⇒.wf₁ d))
              u u′ (𝒱-down A hX))
            (Cont-app₂ k ⌊ w′ ⌋ (ρ ↑ᴵ e) wv wv′
              (𝒱-down (A ⇒ B) (mono𝒱 (suc k) e ρ (A ⇒ B) (h₀ , hf)))))
          (contWrapL k (ρ ↑ᴵ e) B
            (WrapF-ty (sym (subst-wkL p q ρ B)) (Dec⇒.wf₂ d))))
      where
      p = leL e
      q = leR e
      wv = renameᵗᵐ-preserves-Value (emb p) v
      wv′ = renameᵗᵐ-preserves-Value (emb q) v′
      d = dec⇒ (IdStep-wk p st) wv u

  wrapL∀ : ∀ k {m n} {w : World (suc k) m n} (ρ : Interp Δ m n)
    (B : Ty (suc Δ)) {V W : Term m} {V′ : Term n}
    → IdStep (substᵗ (σL ρ) (`∀ B)) V W → Value V → Value V′
    → 𝒱 (suc k) w ρ (`∀ B) V V′ → 𝒱 (suc k) w ρ (`∀ B) W V′
  wrapL∀ k ρ B (id-↦ () rc rd) v v′ h
  wrapL∀ k ρ B (id-↦↑ () c d) v v′ h
  wrapL∀ k ρ B (id-↦↓ () c d) v v′ h
  wrapL∀ zero ρ B (id-∀ refl rc) v v′ (h₀ , hf) =
    tt , up (λ {m′} {n′} w′ e T T′ R κ →
      ℰ-antiL zero
        (pure-step (∀ᶜ-step (renameᵗᵐ-preserves-Value (emb (leL e)) v)
          (trans (cong (renameᵗ (extᵗ (wkFin (leL e)))) (sym (Refl-eq rc)))
            (exts-wkL′ (leL e) (leR e) ρ B))))
        tt)
  wrapL∀ (suc k) {w = w} ρ B {V} {_} {V′} (id-∀ {μ = μ} {c = c} refl rc)
      v v′ (h₀ , hf) =
    wrapL∀ k ρ B (id-∀ refl rc) v v′ h₀
    , up (λ {m′} {n′} w′ e T T′ R κ →
        ℰ-antiL (suc k)
          (pure-step (∀ᶜ-step (renameᵗᵐ-preserves-Value (emb (leL e)) v)
            (trans (cong (renameᵗ (extᵗ (wkFin (leL e)))) (sym (Refl-eq rc)))
              (exts-wkL′ (leL e) (leR e) ρ B))))
          (ℰ-bindL (suc k) (cast _)
            (ℰ-cong refl
              (cong (λ C → wkTm (leL e) V ⦂∀ C [ T ])
                (sym (exts-wkL′ (leL e) (leR e) ρ B)))
              refl
              (down (snd h₀) ⌊ w′ ⌋ ⌊ e ⌋ᵉ T T′ R κ))
            (contWrapL (suc k) (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) B
              (wfInst e T T′ R κ))))
    where
    wfInst : ∀ {m′ n′} {w′ : World (suc (suc k)) m′ n′} (e : w′ ⊒ w)
      (T : Ty m′) (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
      → WrapF (substᵗ (σL (ρ ↑ᴵ e ,ᴵ sem T T′ R κ)) B) (cast _)
    wfInst e T T′ R κ =
      wf-cast
        (trans (cong (_[ T ]ᵗ) (exts-wkL′ p q ρ B))
          (open-σL (ρ ↑ᴵ e) (sem T T′ R κ) B))
        (Refl-[] T
          (Refl-ren {μ′ = extᵐ (renameEnv∼ (emb p) μ)}
            (extᵗ (wkFin p))
            (extᵐ-rename (wkFin p) (renameEnv∼-preserves (emb p) μ))
            rc))
      where
      p = leL e
      q = leR e
  wrapL∀ zero ρ B (id-∀↑ refl sf) v v′ (h₀ , hf) =
    tt , up (λ {m′} {n′} w′ e T T′ R κ →
        allocL∀ zero ρ B v h₀ e T T′ R κ (reveal _)
          (wf-up refl (SealFree↑-ren (extᵗ (wkFin (leL e))) sf))
          (reveal-∀-step (renameᵗᵐ-preserves-Value (emb (leL e)) v)
            (trans (cong (renameᵗ (extᵗ (wkFin (leL e)))) (sym (SF↑-eq sf)))
              (exts-wkL′ (leL e) (leR e) ρ B))))
  wrapL∀ (suc k) {w = w} ρ B {V} {_} {V′} (id-∀↑ {c = c} refl sf)
      v v′ (h₀ , hf) =
    wrapL∀ k ρ B (id-∀↑ refl sf) v v′ h₀
    , up (λ {m′} {n′} w′ e T T′ R κ →
        allocL∀ (suc k) ρ B v h₀ e T T′ R κ (reveal _)
          (wf-up refl (SealFree↑-ren (extᵗ (wkFin (leL e))) sf))
          (reveal-∀-step (renameᵗᵐ-preserves-Value (emb (leL e)) v)
            (trans (cong (renameᵗ (extᵗ (wkFin (leL e)))) (sym (SF↑-eq sf)))
              (exts-wkL′ (leL e) (leR e) ρ B))))
  wrapL∀ zero ρ B (id-∀↓ refl sf) v v′ (h₀ , hf) =
    tt , up (λ {m′} {n′} w′ e T T′ R κ →
        allocL∀ zero ρ B v h₀ e T T′ R κ (conceal _)
          (wf-down refl (SealFree↓-ren (extᵗ (wkFin (leL e))) sf))
          (conceal-∀-step (renameᵗᵐ-preserves-Value (emb (leL e)) v)
            (trans (cong (renameᵗ (extᵗ (wkFin (leL e)))) (sym (SF↓-eq sf)))
              (exts-wkL′ (leL e) (leR e) ρ B))))
  wrapL∀ (suc k) {w = w} ρ B {V} {_} {V′} (id-∀↓ {c = c} refl sf)
      v v′ (h₀ , hf) =
    wrapL∀ k ρ B (id-∀↓ refl sf) v v′ h₀
    , up (λ {m′} {n′} w′ e T T′ R κ →
        allocL∀ (suc k) ρ B v h₀ e T T′ R κ (conceal _)
          (wf-down refl (SealFree↓-ren (extᵗ (wkFin (leL e))) sf))
          (conceal-∀-step (renameᵗᵐ-preserves-Value (emb (leL e)) v)
            (trans (cong (renameᵗ (extᵗ (wkFin (leL e)))) (sym (SF↓-eq sf)))
              (exts-wkL′ (leL e) (leR e) ρ B))))

  -- the left allocates a name β for the type application of a value
  -- under a seal-free `∀↑`/`∀↓`; the inner conversion is the frame F
  allocL∀ : ∀ j {m n} {w : World (suc j) m n} (ρ : Interp Δ m n)
    (B : Ty (suc Δ)) {V : Term m} {V′ : Term n} → Value V
    → 𝒱 j ⌊ w ⌋ ρ (`∀ B) V V′
    → ∀ {m′ n′} {w′ : World (suc j) m′ n′} (e : w′ ⊒ w)
      (T : Ty m′) (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
      (F : Frame (suc m′))
    → WrapF (renameᵗ (extᵗ (wkFin (leL e))) (substᵗ (extsᵗ (σL ρ)) B)) F
    → ∀ {M : Term m′}
    → M —→[ bind T ]
        (plug F (⇑ᵗᵐ (wkTm (leL e) V) ⦂∀ bind T ▷ᵇ
            renameᵗ (extᵗ (wkFin (leL e))) (substᵗ (extsᵗ (σL ρ)) B)
            [ ＇ zero ])
          ↑ 〖 zero , ⇑ᵗ T ↑ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) B 〗)
    → ℰ (suc j) w′ (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) B M
        (wkTm (leR e) V′ ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) B [ T′ ])
  allocL∀ zero ρ B v h₀ e T T′ R κ F wf s = ℰ-antiL zero s tt
  allocL∀ (suc k) ρ B {V} {V′} v h₀ {m′} {n′} {w′} e T T′ R κ F wf s =
    ℰ-antiL (suc k) s
      (ℰ-cong (stepNew p q ρ T T′ R κ) eqL eqR
        (revLℰ kitSL (suc k)
          (SetupL-new p q ρ Em Eo refl refl (∉-step ≼-refl T))
          (spNew T T′ R κ) B
          (ℰ-bindL (suc k) F h₃
            (contWrapL (suc k) (Em ∷ ρ₁) B
              (WrapF-ty (sym (exts-wkL p q ρ Em refl B)) wf)))))
    where
    p = leL e
    q = leR e
    w₁ = allocL ⌊ w′ ⌋
    e₁ : w₁ ⊒ _
    e₁ = ⊒-trans ⊒-allocL ⌊ e ⌋ᵉ
    T₁ = wkTy (≼-step ≼-refl) T
    Em = NewL T T′ R κ
    Eo = sem T₁ T′ R κ
    ρ₁ = wkᴵ (≼-step p) q ρ
    C₁ = renameᵗ (extᵗ (wkFin p)) (substᵗ (extsᵗ (σL ρ)) B)
    -- the value's ∀ clause at the new name
    h₃ : ℰ (suc k) w₁ (Em ∷ ρ₁) B
           (wkTm (≼-step p) V ⦂∀ substᵗ (extsᵗ (σL ρ₁)) B [ ＇ zero ])
           (wkTm q V′ ⦂∀ substᵗ (extsᵗ (σR ρ₁)) B [ T′ ])
    h₃ = down (snd h₀) w₁ e₁ (＇ zero) T′ _ (SealedL-kripke m′ T₁ κ)
    eqL : plug F (wkTm (≼-step p) V ⦂∀ substᵗ (extsᵗ (σL ρ₁)) B [ ＇ zero ])
            ↑ 〖 zero , T₁ ↑ substᵗ (σL (Em ∷ ρ₁)) B 〗
        ≡ plug F (⇑ᵗᵐ (wkTm p V) ⦂∀ bind T ▷ᵇ C₁ [ ＇ zero ])
            ↑ 〖 zero , ⇑ᵗ T ↑ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) B 〗
    eqL =
      trans
        (cong₂ (λ N C → plug F (N ⦂∀ C [ ＇ zero ])
                          ↑ 〖 zero , T₁ ↑ substᵗ (σL (Em ∷ ρ₁)) B 〗)
          (sym (wkTm-trans p (≼-step ≼-refl) V))
          (sym (trans (bind-ann p T _) (exts-wkL′ (≼-step p) q ρ B))))
        (cong₂ (λ S C → plug F (⇑ᵗᵐ (wkTm p V) ⦂∀ bind T ▷ᵇ C₁ [ ＇ zero ])
                          ↑ 〖 zero , S ↑ C 〗)
          (wkTy-s T) (exts-σ p q ρ Em refl B))
    eqR : wkTm q V′ ⦂∀ substᵗ (extsᵗ (σR ρ₁)) B [ T′ ]
        ≡ wkTm q V′ ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) B [ T′ ]
    eqR = cong (λ C → wkTm q V′ ⦂∀ C [ T′ ])
            (σR-agree (≼-step p) p q {ρ} {ρ} (λ X → refl) B)

  -- the wrapper as a frame, in every future world
  contWrapL : ∀ k {m n} {w : World k m n} (ρ : Interp Δ m n) (A : Ty Δ)
    {F : Frame m} → WrapF (substᵗ (σL ρ) A) F → ContL k w ρ A ρ A F
  contWrapL zero ρ A wf = tt
  contWrapL (suc k) ρ A wf =
    up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
         wrapLℰ (suc k) (ρ ↑ᴵ e) A
           (WrapF-ty (sym (subst-wkL (leL e) (leR e) ρ A))
             (WrapF-wk (leL e) wf))
           v v′ h)
    , contWrapL k ρ A wf
