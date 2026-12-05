module All where

-- File Charter:
--   * Type-checking this module type-checks the whole development.
--   * Import policy: list the TOP-LEVEL modules only — the baseline
--     metatheory and the main theorem.  Helper modules (the logical
--     relation under LR/ and proof/LR/) are checked transitively through
--     `GradualGuarantee` and are deliberately NOT listed here.
--   * Leaf gates: files that nothing imports (probes, example suites,
--     counterexample records) must be listed in the "Leaf gates" section
--     below or they silently leave the gate.
------------------------------------------------------------------------
-- Baseline metatheory
------------------------------------------------------------------------

import proof.TypeSafety.Progress
import proof.TypeSafety.Preservation
import proof.TypeSafety.InstValue
import GradualTypeCheck
import proof.ImprecisionConsistency
import proof.Imprecision
import ImprecisionComposition
import proof.Consistency
import proof.Consistency2
import proof.Reduction
import proof.Reduction.Determinism

------------------------------------------------------------------------
-- The dynamic gradual guarantee (notes/logrel-dgg.md)
------------------------------------------------------------------------

import GradualGuarantee

------------------------------------------------------------------------
-- Leaf gates: nothing imports these; listed so they stay checked
------------------------------------------------------------------------

-- Example suites
import Example
import GradualTypeCheckExamples
import ConsistencyExamples
import SourceConsistencyExamples

-- Probes and counterexample records of the logical relation
import proof.LR.TimingProbe
import proof.LR.Case6Probe
import proof.LR.Case7Probe
import proof.LR.VarStarProbe
import proof.LR.HardRowsProbe
import proof.LR.ReachProbe
import proof.LR.CaseBAllPairProbe
import proof.LR.LamOnlyProbe
import proof.LR.GuaranteeProbe
