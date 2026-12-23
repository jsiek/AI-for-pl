{-# OPTIONS --prop #-}

module All where

-- File Charter:
--   * Type-checking this module type-checks the whole development.
--   * Import policy: TOP-LEVEL modules only — the theorem wrappers and
--     the example suites.  Every `proof/` module is checked
--     transitively through the wrappers, which import their proofs, so
--     no `proof/` module is listed here, except the `proof/DGG`
--     modules no theorem uses (listed last, so `make check` covers
--     them).
--   * The top level is the audit surface: the definitions the theorem
--     statements depend on, and the statements themselves.
------------------------------------------------------------------------
-- Baseline metatheory
------------------------------------------------------------------------

import TypeSafety
import Determinism
import GradualTypeCheck
import ImprecisionProperties
import ImprecisionComposition
import ImprecisionConsistency
import ConsistencyProperties
import CompileTyping

------------------------------------------------------------------------
-- The dynamic gradual guarantee (notes/overview.md)
------------------------------------------------------------------------

import GradualGuarantee

------------------------------------------------------------------------
-- Relational parametricity and free theorems (notes/parametricity.md)
------------------------------------------------------------------------

import Parametricity
import FreeTheorems

------------------------------------------------------------------------
-- Free theorems from the guarantee's own relation
-- (notes/one-relation.md)
------------------------------------------------------------------------

import proof.LR.FreeTheorems
import proof.LR.FreeIter
import proof.LR.FreeK
import proof.LR.FreeComp
import proof.Contextual.FreeComp
import proof.Contextual.Approximation
import proof.Contextual.Running

------------------------------------------------------------------------
-- Example suites (nothing imports these)
------------------------------------------------------------------------

import Example
import GradualTypeCheckExamples
import ConsistencyExamples
import SourceConsistencyExamples
import GradualGuaranteeExamples

------------------------------------------------------------------------
-- proof/DGG modules no theorem imports (they reach the rest of
-- proof/DGG: CastTermImprecision, CtxImp, ExampleTerms, OneStep,
-- Examples2)
------------------------------------------------------------------------

import proof.DGG.CompilePreservesImprecision2
import proof.DGG.CenterRename
