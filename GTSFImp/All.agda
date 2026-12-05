module All where

-- File Charter:
--   * Type-checking this module type-checks the whole development.
--   * Import policy: list the TOP-LEVEL modules only — the finished
--     baseline metatheory, the finished major lemmas (their public
--     Lemma/theorem modules), and the current proof frontier. Helper
--     modules (Def/Proof internals, Support files, workers) are
--     checked transitively and are deliberately NOT listed here.
--   * Leaf gates: files that nothing imports (probes, example suites,
--     catalogs, counterexample records, and checked-but-unconsumed
--     libraries) must be listed in the "Leaf gates" section below or
--     they silently leave the gate.
------------------------------------------------------------------------
-- Baseline metatheory (finished)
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
-- Major lemmas (finished)
------------------------------------------------------------------------

import proof.DGG.CompilePreservesImprecision2
import proof.DGG.GroundingMint
import proof.DGG.GroundingPreserve
import proof.DGG.CastConsistencyViews
import proof.DGG.Inversion.SpineValueProof
import proof.DGG.Parked.ParkedWorldLemma
import proof.DGG.Parked.ParkedD4CheckpointLemma

------------------------------------------------------------------------
-- Current frontier (M4/M5: catch-up lemmas, higher-order)
------------------------------------------------------------------------

import proof.DGG.Catchup.InstCatchupRightProof
import proof.DGG.Catchup.InstCatchupRightRelProof
import proof.DGG.Catchup.InstInversionDef
import proof.DGG.Catchup.InstInversionProof
import proof.DGG.Catchup.InstInversionLambdaProof
import proof.DGG.Catchup.StructuralValueInstantiationStateDef
import proof.DGG.Catchup.StructuralValueInstantiationCastMassDef
import proof.DGG.Catchup.StructuralValueInstantiationRankDef
import proof.DGG.Catchup.StructuralValueInstantiationRankProof
import proof.DGG.Catchup.StructuralValueInstantiationCastMassProof
import proof.DGG.Catchup.StructuralValueInstantiationValueCastMassProof
import proof.DGG.Catchup.StructuralValueInstantiationSpineCastMassProof
import proof.DGG.Catchup.StructuralValueInstantiationPendingCastMassProof
import proof.DGG.Catchup.StructuralValueInstantiationGenCastMassProof
import proof.DGG.Catchup.StructuralValueInstantiationInstCastMassProof
import proof.DGG.Catchup.StructuralValueInstantiationAllCastMassProof
import proof.DGG.Catchup.StructuralFrameOutcomeDef
import proof.DGG.Catchup.StructuralFrameOutcomeProof
import proof.DGG.Catchup.StructuralValueInstantiationReductionProof
import proof.DGG.Catchup.StructuralValueInstantiationViewDef
import proof.DGG.Catchup.StructuralValueInstantiationViewProof
import proof.DGG.Catchup.StructuralValueInstantiationCastProof
import proof.DGG.Catchup.StructuralGeneratedFrameGeometryDef
import proof.DGG.Catchup.StructuralTargetFrameAbsorptionDef
import proof.DGG.Catchup.StructuralSpineTypingDef
import proof.DGG.Catchup.StructuralStrictViewSurfaceDef
import proof.DGG.Catchup.StructuralWorldExtendDef
import proof.DGG.Catchup.StructuralWorldExtendProof
import proof.DGG.Catchup.StructuralRightParkedEvolveProof
import proof.DGG.Catchup.BoundaryValueAdaptersProof
import proof.DGG.Catchup.StructuralWorldRebaseProof
import proof.DGG.Catchup.StructuralWorldTagRebaseDef
import proof.DGG.Catchup.StructuralWorldTagRebaseProof
import proof.DGG.Catchup.StructuralWorldSmartLiftDef
import proof.DGG.Catchup.StructuralWorldSmartLiftProof
import proof.DGG.Catchup.StructuralWorldLiftLeftProof
import proof.DGG.Catchup.StructuralWorldEvidenceProof
import proof.DGG.Catchup.StructuralSourceLambdaReplayProof
import proof.DGG.Catchup.StructuralSourceRebaseReplayProof
import proof.DGG.Catchup.StructuralTargetInstantiationDef
import proof.DGG.Catchup.StructuralTargetInstantiationProof
import proof.DGG.Catchup.StructuralTargetPeelSupportProof
import proof.DGG.Catchup.StructuralTargetSpineStepInversionProof
import proof.DGG.Catchup.StructuralTargetFrameDecompositionProof
import proof.DGG.Catchup.StructuralTargetSourceTransportProof
import proof.DGG.Catchup.StructuralTargetLambdaStepProof
import proof.DGG.Catchup.StructuralTargetGenStepProof
import proof.DGG.Catchup.StructuralTargetInstStepProof
import proof.DGG.Catchup.StructuralTargetInstPeelProof
import proof.DGG.Catchup.StructuralTargetConversionStepProof
import proof.DGG.Catchup.StructuralTargetAllStepProof
import proof.DGG.Catchup.StructuralTargetAllPeelProof
import proof.DGG.Catchup.StructuralTargetLambdaPeelProof
import proof.DGG.Catchup.StructuralTargetGenPeelProof
import proof.DGG.Catchup.StructuralTargetRevealPeelProof
import proof.DGG.Catchup.StructuralTargetConcealPeelProof
import proof.DGG.Catchup.StructuralInstantiationDescentDef
import proof.DGG.Catchup.StructuralInstantiationDescentProof
import proof.DGG.Catchup.StructuralAllDescentProof
import proof.DGG.Catchup.StructuralGenDescentProof
import proof.DGG.Catchup.StructuralInstDescentProof
import proof.DGG.Catchup.StructuralNameInstantiationProof

------------------------------------------------------------------------
-- Current frontier (M6: value catch-up foundation)
------------------------------------------------------------------------

import proof.DGG.Catchup.ValueCatchupRightDef
import proof.DGG.Catchup.FuelSupportProof
import proof.DGG.Catchup.GeneratedProjectionReplacementProof
import proof.DGG.Catchup.TargetCastStepInversionProof
import proof.DGG.Catchup.TagLayerExtractionProof
import proof.DGG.Catchup.ExtraCastRightAtProof
import proof.DGG.Catchup.ValueCatchupRightProof
import proof.DGG.Catchup.StructuralValueKeepProof
import proof.DGG.Catchup.StructuralValueDispatcherProof
import proof.DGG.Catchup.StructuralExtraCastDispatcherProof
import proof.DGG.Catchup.FuelKnotProof
import proof.DGG.Catchup.FuelDischargeProof
import proof.DGG.Catchup.LeftBoundaryCatchupDef
import proof.DGG.Catchup.LeftValueCatchupDef
import proof.DGG.Catchup.LeftSourceOperationsDef
import proof.DGG.Catchup.LeftBlameLiftProof
import proof.DGG.Catchup.LeftValueCatchupProof

------------------------------------------------------------------------
-- Current frontier (M8: higher-order DGG assembly)
------------------------------------------------------------------------

import proof.DGG.SimPrimitiveValuesProof
import proof.DGG.SimCastLayerInversion
import proof.DGG.SimSourceCastValuesProof
import proof.DGG.SimPairedCastValuesProof
import proof.DGG.SimConcealRevealPeel
import proof.DGG.SimSourceRevealValuesProof
import proof.DGG.SimPairedRevealValuesProof
import proof.DGG.SimSourceConcealValuesProof
import proof.DGG.SimPairedConcealValuesProof
import proof.DGG.TransportTermImprecisionProof
import proof.DGG.SimProof
import proof.DGG.SimBackProof
import proof.DGG.MultiSimProof
import proof.DGG.MultiSimBackProof
import proof.DGG.TargetBlameCatchupProof
import proof.DGG.SimConcealRevealPeel
import proof.DGG.CatchupToLessPreciseProof
import proof.DGG.DynamicGradualGuaranteeProof

------------------------------------------------------------------------
-- Logical-relation DGG (notes/logrel-dgg.md): the syntactic layer
------------------------------------------------------------------------

import LR.Meta
import LR.Relation
import LR.Frame
import proof.LR.WorldProps
import proof.TermRename
import proof.LR.InterpProps
import proof.LR.Monotone
import proof.LR.FrameProps
import proof.LR.Expression
import proof.LR.PrecisionUnique
import proof.LR.PrecisionSubst
import proof.LR.SubstLemma
import proof.LR.ConvSyntax
import proof.LR.ConvBase
import proof.LR.ConvLemma
import proof.LR.ConvMain
import proof.LR.StarAgree
import proof.LR.ConvRight
import proof.LR.ConvClose
import proof.LR.ConvLambda
import proof.LR.Replay
import proof.LR.CastLemma
import proof.LR.IdentityCast
import proof.LR.CastSubst
import proof.LR.Case6
import proof.LR.CastCases
import proof.LR.CastCases2
import proof.LR.CastCases3
import proof.LR.CastInduction
import proof.LR.CastLemmaR
import proof.LR.GroundAgree
import LR.Semantic
import proof.LR.CompatTerm
import proof.LR.CompatCast
import proof.LR.CompatLam
import proof.LR.CompatTyApp
import proof.LR.CompatLamOnly
import proof.LR.Fundamental
import LR.Guarantee

------------------------------------------------------------------------
-- Leaf gates: nothing imports these; listed so they stay checked
------------------------------------------------------------------------

-- Example suites and catalogs
import proof.DGG.WorldSnapshot
import proof.DGG.ImpLadder
import proof.DGG.Example12Worlds
import Example
import GradualTypeCheckExamples
import ConsistencyExamples
import SourceConsistencyExamples
import proof.DGG.ReachabilityCatalog
import proof.DGG.CompileImageShape
import proof.DGG.Phase3DeepDives
import proof.DGG.GroundCastTargetExamples
import proof.DGG.SmartCommaWitness

-- Probes and counterexample records (design decisions, kept checked)
import proof.DGG.SourceStarProbe
import proof.DGG.CenterCrossingProbe
import proof.DGG.TerminusRebuildProbe
import proof.DGG.StarRepChainProbe
import proof.DGG.SealPeelProbe
import proof.DGG.LambdaImpProbe
import proof.DGG.MovedLinkProbe
import proof.DGG.ChainRideProbe
import proof.DGG.TagBoundaryProbe
import proof.LR.TimingProbe
import proof.LR.Case6Probe
import proof.LR.Case7Probe
import proof.LR.VarStarProbe
import proof.LR.HardRowsProbe
import proof.LR.ReachProbe
import proof.LR.CaseBAllPairProbe
import proof.LR.LamOnlyProbe
import proof.LR.GuaranteeProbe

-- Checked libraries currently without consumers (candidates for M7+)
import proof.DGG.CenterRename
import proof.DGG.Occupancy
import proof.DGG.WorldSupport
import proof.DGG.TargetExtend
import proof.DGG.TargetBindLift
