import StableCriticalKernelSum
import Unified.L15Boundary.ScalarSplit

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive

/-- Exact original single-time stable critical ScalarSplit, using the
unconditional critical kernel convolution proved on the completed product
of the two actual solution laws. All finite Borel regions and all real
continuous linear scalar test functionals are retained. -/
theorem stable_critical_scalar_split (a : Stable.Index)
    (hg : 1 / orderedAlpha (some a) ≤ 1/a.val ∧ 1/a.val < 1)
    (t : ℝ≥0) : ScalarSplit (orderedKernel.{0} (some a) hg) t := by
  intro ν δ nv nd I L
  letI : ∀ s, IsMarkovKernel (orderedKernel.{0} (some a) hg s) :=
    atStart.markov (actual_states (ordered_actual.{0} hg)).1
  have h := SHEUnified.Group19.Triangle.stable_critical_kernel_sum a hg t nv nd
  change ((orderedKernel.{0} (some a) hg t ν).prod
    (orderedKernel.{0} (some a) hg t δ)).map sumStates =
      orderedKernel.{0} (some a) hg t (ν+δ) at h
  rw [← h,characteristic_sum]

theorem stable_critical_scalar_split_1023 (a : Stable.Index) :
    ScalarSplit (orderedKernel.{0} (some a) (γ:=1/a.val)
      ⟨le_rfl,(div_lt_one (zero_lt_one.trans a.property.1)).mpr a.property.1⟩)
      (1023/1024 : ℝ≥0) :=
  stable_critical_scalar_split a _ _

end SHEUnified.BoundaryFive
#print axioms SHEUnified.BoundaryFive.stable_critical_scalar_split
#print axioms SHEUnified.BoundaryFive.stable_critical_scalar_split_1023
