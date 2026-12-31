import Unified.LinearInputs16.ProjectLift
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project
open Unified.Conv Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

def readB : Space →L[ℝ] VSpatial →L[ℝ] Spatial :=
  ContinuousLinearMap.compLpL₂ 2 volume (innerSL ℝ)

theorem readB_apply (x : Space) : readB x = read x := rfl

theorem lift_read_all (Q : Spatial →L[ℝ] Spatial) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (X : VSpatial) (x : Space) : read x (lift Q X) = Q (read x X) := by
  let L : Space →L[ℝ] Spatial := (ContinuousLinearMap.apply ℝ Spatial (lift Q X)).comp readB
  let R : Space →L[ℝ] Spatial := Q.comp ((ContinuousLinearMap.apply ℝ Spatial X).comp readB)
  have hh (i : Conv.indices) : L (Conv.basis i) = R (Conv.basis i) := lift_read Q hQ X i
  have hs := L.hasSum (Conv.basis.hasSum_repr x)
  have ht := R.hasSum (Conv.basis.hasSum_repr x)
  have he (i : Conv.indices) : L (Conv.basis.repr x i • Conv.basis i) =
      R (Conv.basis.repr x i • Conv.basis i) := by rw [map_smul,map_smul,hh]
  simp only [he] at hs
  exact hs.unique ht

end Unified.LinearInputs16.Project
#print axioms Unified.LinearInputs16.Project.lift_read_all
