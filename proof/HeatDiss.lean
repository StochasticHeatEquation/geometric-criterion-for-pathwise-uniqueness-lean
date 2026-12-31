import MarkedCommon
import Unified.Local16.StoppedMass
import Unified.TailStableProj

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

theorem outside_shift {v : State I} (hv : 0 ≤ v) (k : ℤ) :
    (∑ i : I, Unified.Theory11.ext0 v (i.val+k)) ≤ ∑ i, v i := by
  classical
  let B := (Finset.univ : Finset I).image (fun i => i.val+k)
  have e : (∑ i : I, Unified.Theory11.ext0 v (i.val+k)) =
      ∑ z ∈ B, Unified.Theory11.ext0 v z := by
    symm
    exact Finset.sum_image (fun i _ j _ he => Subtype.ext (add_right_cancel he))
  rw [e]
  calc
    _ ≤ ∑ z ∈ B ∪ I, Unified.Theory11.ext0 v z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro z _ _
      unfold Unified.Theory11.ext0
      split
      · exact hv _
      · exact le_rfl
    _ = ∑ z ∈ I, Unified.Theory11.ext0 v z := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro z _ hz
      simp [Unified.Theory11.ext0,hz]
    _ = _ := by
      rw [← Finset.sum_attach]
      simp [Unified.Theory11.ext0]

theorem finite_heat_dissipation (M : Model I) {v : State I} (hv : 0 ≤ v) :
    ∑ i : I, heat M v i ≤ 0 := by
  simp only [heat,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp only [sub_eq_add_neg]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith only [outside_shift hv (-1),outside_shift hv 1]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.outside_shift
#print axioms Unified.Theory12.DC30.outside_shift
#check Unified.Theory12.DC30.finite_heat_dissipation
#print axioms Unified.Theory12.DC30.finite_heat_dissipation
