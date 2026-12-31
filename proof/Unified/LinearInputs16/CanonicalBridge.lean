import Unified.LinearInputs16.KilledCanonical
import SHEUnified.R2.CanonicalHeat
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16
open Unified.Theory10 SHEUnified.R2

/-- Rebind the constructed rows to the repository's exact canonical heat
object, not to an independently supplied arbitrary semigroup. -/
def stableIntervalRows (I : ℝ × ℝ) : Rows (stableHeat (some I)) :=
  canonicalRows (openInterval I)

theorem stableIntervalRows_dom (I : ℝ × ℝ) : Unique.KernelDom (stableIntervalRows I) :=
  canonicalRows_dom (openInterval I)

theorem stableIntervalRows_test (I : ℝ × ℝ) (f : ℝ → ℝ)
    (t s : ℝ≥0) {y : ℝ} (hy : y ∈ spatialDomain (some I)) :
    Unique.propTest (spatialDomain (some I)) (stableIntervalRows I) f t s y =
      stableTest (some I) t f (s,y) :=
  canonicalRows_test (openInterval I) f t s hy

theorem stableIntervalRows_transition (I : ℝ × ℝ) (t s : ℝ≥0) (y : ℝ) (hs : s < t) :
    volume.withDensity (fun z => ‖(stableIntervalRows I).kernel (t,y) (s,z)‖ₑ) =
      (openInterval I).trans canonicalWiener ((t:ℝ)-s,y) :=
  canonicalRows_transition (openInterval I) t s y hs

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.stableIntervalRows
#print axioms Unified.LinearInputs16.stableIntervalRows_dom
#print axioms Unified.LinearInputs16.stableIntervalRows_test
#print axioms Unified.LinearInputs16.stableIntervalRows_transition
