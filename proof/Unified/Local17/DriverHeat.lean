import Unified.MildIdentities
import Unified.Local17.WindowBridge

/-! Fixed-time smoothed observations of the actual Gaussian and stable
power solutions. Only the centered integrals at the terminal time enter. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem gaussian_read (sol : Gaussian.Solution W γ μ X u)
    (T : ℝ≥0) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    ∃ (h : PredictableField F (Gaussian.integrand γ u
          (Mild.onTime T (MildKernel.φ (T+d) y))))
      (l : LocallySquareIntegrable P (Gaussian.integrand γ u
          (Mild.onTime T (MildKernel.φ (T+d) y)))),
      ∀ᵐ ω ∂P, HeatStart.evolve (X T ω) d y = HeatStart.evolve μ (T+d) y +
        Real.sqrt 2 * localIntegral W h l T ω := by
  simpa only [add_sub_cancel_left] using sol.smoothed T (lt_add_of_pos_right (T:ℝ) hd) y

theorem stable_read (sol : Stable.LocalSolution D γ μ X u)
    (T : ℝ≥0) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    ∃ I, Stable.Compensated D (Stable.timeMarkField γ u
      (Mild.onTime T (MildKernel.φ (T+d) y))) I ∧
      ∀ᵐ ω ∂P, HeatStart.evolve (X T ω) d y = HeatStart.evolve μ (T+d) y + I T ω := by
  simpa only [add_sub_cancel_left] using sol.smoothed T (lt_add_of_pos_right (T:ℝ) hd) y

end Unified.Local17.Physical

#check Unified.Local17.Physical.gaussian_read
#print axioms Unified.Local17.Physical.gaussian_read
#check Unified.Local17.Physical.stable_read
#print axioms Unified.Local17.Physical.stable_read
