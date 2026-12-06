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

------------------------------------------------------------------------
-- The dynamic gradual guarantee (notes/logrel-dgg.md)
------------------------------------------------------------------------

import GradualGuarantee

------------------------------------------------------------------------
-- Relational parametricity (notes/parametricity.md); --prop is
-- infective, hence the option above
------------------------------------------------------------------------

import ParamRelation
import proof.Param.Wk
import proof.Param.Mono
import proof.Param.Expr
import proof.Param.PlugInv
import proof.Param.Bind
import proof.Param.BindSide
import proof.Param.Compat
import proof.Param.Pairs
import proof.Param.Pilot
import proof.Param.RevealSyntax
import proof.Param.RevealKit
import proof.Param.Reveal
import proof.Param.RevealR
import proof.Param.RevealPair
import proof.Param.Ren
import proof.Param.CompatTyAbs
import proof.Param.Closure
import proof.Param.ClosureR
import proof.Param.Comp
import proof.Param.CompatTyApp
import proof.Param.CompatConv
import proof.Param.CastVar
import proof.Param.CastFun
import proof.Param.CastTag
import proof.Param.CastInj
import proof.Param.CastAll
import proof.Param.CastGen
import proof.Param.CastInst
import proof.Param.CastLemma

------------------------------------------------------------------------
-- Example suites (nothing imports these)
------------------------------------------------------------------------

import Example
import GradualTypeCheckExamples
import ConsistencyExamples
import SourceConsistencyExamples
import GradualGuaranteeExamples
