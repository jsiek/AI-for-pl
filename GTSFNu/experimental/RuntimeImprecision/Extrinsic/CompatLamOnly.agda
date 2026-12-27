module experimental.RuntimeImprecision.Extrinsic.CompatLamOnly where

-- File Charter:
--   * `proof.LR.CompatLamOnly` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.List using ([])
open import Data.Nat
  renaming (zero to zeroℕ; suc to sucℕ)
open import Data.Vec using ()
  renaming ([] to []ᵛ)
open import Types
import CastTerms as CT
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

-- `★` against `★`
core★ : ∀ {ΘL ΘR} → RImp ΘL ΘR
core★ = clo (★⊑★ {Φ = []}) closedI

-- a new left name, its contents related at `★⊑★`
no₀ : (w : World) → NewOnly w
no₀ w = newOnly ★ core★ (⊢clo (record { pairs = λ () ; onlys = λ () }))
