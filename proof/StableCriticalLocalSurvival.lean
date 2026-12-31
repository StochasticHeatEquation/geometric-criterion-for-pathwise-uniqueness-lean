import StableCriticalScalarSplit
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive

/-- The exact original critical stable local survival coupling, obtained
by the already proved R14 scalar-to-convolution-to-local-survival route.
No extra driver or law assumption. -/
theorem stable_critical_local_survival (a : Stable.Index)
    (hg : 1 / orderedAlpha (some a) ≤ 1/a.val ∧ 1/a.val < 1)
    {b : ℝ} (hb : b∈Ioo (0:ℝ) 1) :
    localSurvival (orderedKernel.{0} (some a) hg)
      (powerIndex a.val (1/a.val)) b :=
  local_of_scalar (i:=some a) ⟨a.property.1,a.property.2.le⟩ hg hb
    (stable_critical_scalar_split a hg _)

theorem stable_critical_local_survival_1024 (a : Stable.Index) :
    localSurvival (orderedKernel.{0} (some a) (γ:=1/a.val)
      ⟨le_rfl,(div_lt_one (zero_lt_one.trans a.property.1)).mpr a.property.1⟩)
      (powerIndex a.val (1/a.val)) (1/1024 : ℝ) :=
  stable_critical_local_survival a _ (by norm_num)

end SHEUnified.BoundaryFive
#print axioms SHEUnified.BoundaryFive.stable_critical_local_survival
#print axioms SHEUnified.BoundaryFive.stable_critical_local_survival_1024

