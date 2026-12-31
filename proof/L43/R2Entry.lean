import SHEUnified.R2.AdaptedSource
import SHEUnified.R2.BandFieldOrder
import SHEUnified.R2.CanonicalHeat
import SHEUnified.R2.CapInheritance
import SHEUnified.R2.CapRemoval
import SHEUnified.R2.CausalEstimate
import SHEUnified.R2.CausalFull
import SHEUnified.R2.CoefficientVersion
import SHEUnified.R2.CoincidentInserts
import SHEUnified.R2.ComparisonCoefficient
import SHEUnified.R2.CutInputValue
import SHEUnified.R2.DensityExcess
import SHEUnified.R2.ExcessMeasure
import SHEUnified.R2.FiniteSource
import SHEUnified.R2.FreeEmission
import SHEUnified.R2.FreeTestComposition
import SHEUnified.R2.HorizonRestriction
import SHEUnified.R2.ImpulseExcess
import SHEUnified.R2.ImpulseReadExcess
import SHEUnified.R2.InitialImpulse
import SHEUnified.R2.InsertOutput
import SHEUnified.R2.InsertionAtoms
import SHEUnified.R2.InsertionMeasure
import SHEUnified.R2.KilledExtension
import SHEUnified.R2.LargerInserts
import SHEUnified.R2.OpeningMass
import SHEUnified.R2.OriginalRemoval
import SHEUnified.R2.RecoveredCaps
import SHEUnified.R2.RestartAtom
import SHEUnified.R2.RestartList
import SHEUnified.R2.RestartMask
import SHEUnified.R2.RestartNoise
import SHEUnified.R2.RestartStates
import SHEUnified.R2.StableLinearCapRemoval
import SHEUnified.R2.StableMatchedPair
import SHEUnified.R2.StablePair
import SHEUnified.R2.StablePostInsert
import SHEUnified.R2.StableSources
import SHEUnified.R2.StableVersionPair
import SHEUnified.R2.StoppedNoise
import SHEUnified.R2.StrictInserts
import SHEUnified.R2.Superposition
import SHEUnified.R2.SupportedRemoval
import SHEUnified.R2.UnitEndpoint
import SHEUnified.R2.UnitMatched
import SHEUnified.R2.ZeroComparison
import SHEUnified.R2.ZeroStrip
import Unified.Theory10.Audit
import Unified.Theory10.ExtensionAudit
import Unified.Theory10.PairingAudit
import Unified.Theory10.SampleRing
import Unified.Theory10.StateAudit
import Unified.Theory10.UniquenessAudit
import Unified.LinearInputs16.AnalyticActualStop
import L43.All

/-! Smoke test using all R2, Theory10 and LinearInputs16 import lines
from the ordinary SHEUnified.lean of 1c2ee46, in their original order. -/
#print axioms SHEUnified.R2.stable_pair_from_matched
#print axioms Unified.Theory11.BandClosure.inserted_original
#print axioms Unified.Theory11.BandClosure.inserted_order_of_bands
#print axioms Unified.Theory11.BandClosure.killed_predictable_limit
#print axioms Unified.Theory11.BandClosure.killed_caps_without_moments
