{-# OPTIONS --prop #-}

module All where

-- File Charter:
--   * Type-checking this module type-checks the whole development.
--   * Import policy: TOP-LEVEL modules only — the theorem wrappers and
--     the example suites.  Every `proof/` module is checked
--     transitively through the wrappers, which import their proofs, so
--     no `proof/` module is listed here.
--   * The top level is the audit surface: the definitions the theorem
--     statements depend on, and the statements themselves.
--   * `--prop`: the parametricity modules use it, and it is infective.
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
-- The dynamic gradual guarantee (notes/logrel-dgg.md)
------------------------------------------------------------------------

import GradualGuarantee

------------------------------------------------------------------------
-- Relational parametricity (notes/parametricity.md); --prop is
-- infective, hence the option above
------------------------------------------------------------------------

import Parametricity
import FreeTheorems

------------------------------------------------------------------------
-- Graduality and parametricity composed (notes/merged-relation.md,
-- Section 7)
------------------------------------------------------------------------

import ParametricGraduality

------------------------------------------------------------------------
-- Example suites (nothing imports these)
------------------------------------------------------------------------

import Example
import GradualTypeCheckExamples
import ConsistencyExamples
import SourceConsistencyExamples
import GradualGuaranteeExamples
import ParametricityExamples
import ParametricGradualityExamples
