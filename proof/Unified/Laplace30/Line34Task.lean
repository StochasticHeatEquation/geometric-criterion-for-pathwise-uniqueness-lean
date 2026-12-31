import Unified.Laplace30.Line34Free
import Unified.Laplace30.OrderPhysical

/- Continuum side of OrderSides. All starts and thresholds use the prescribed
   physical input, and the strip is quantified before either choice. -/
open MeasureTheory Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Laplace30.DualOrder
open Unified.Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {T : ℝ≥0} {U : FiniteMeasure ℝ → Paths.Process Ω}

/-- The actual positive-time capped line task for every shared strip. -/
theorem Physical.lineTask (h : Physical (.marked D) b γ U)
    (ok : RootAux.Admissible δ.val γ) (ht : 0 < T) :
    LineTask D b ok T U := by
  intro C hC ν k
  obtain ⟨u,x⟩ := h ν
  have hm : 0 < (k:ℝ)+1 := by positivity
  obtain ⟨f,⟨η,hη,hw⟩,hf⟩ := Line34.solve_cap D b ok T ν hm
  have i := Line34.frame_mem hη hw
  exact ⟨⟨f,hf.1,i,Line34.free_row ok ht hC hm hf i,Line34.observed ok ht x hC hf i⟩⟩

end Unified.Laplace30.DualOrder
end
