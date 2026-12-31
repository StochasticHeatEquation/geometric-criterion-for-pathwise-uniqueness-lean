import DF5R8Compare
import L16R5.DF5R4Positive

/-! Comparison on each physical window. The Gaussian positive-start
solution and the two space-time moment estimates are constructed. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5
open SHEClosed.Actual.Regularity
set_option maxHeartbeats 950000

universe w z r
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}
    {E R : ℕ → ℝ → ℝ → Ω → ℝ}


theorem white_positive_all (γ : ℝ) : WhitePositiveInput.{w} γ := by
  intro S mS Q iQ G rg cg W ν A f _
  exact Local20.Window.White.positive_windows_actual W

theorem linear_input_white_actual [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {ν : FiniteMeasure ℝ}
    (hx : Gaussian.Solution W γ μ X u) (hy : Gaussian.Solution W γ ν Y v)
    {B : ℝ} (hb : 0 < B) (hu : B ≤ Local20.whiteThreshold) :
    linearInput P F X Y u v 2 γ B (SHEClosed.Joint.scaling 2 γ) :=
  Local20.Window.White.linear_input_white_closed hx hy hb hu

theorem white_window_linear (γ : ℝ) : WindowLinear.{w} .white γ Local20.whiteThreshold :=
  white_windows (white_data (white_positive_all γ))

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_positive_all
#print axioms CriticalGeometry.DF5.white_positive_all
#check @CriticalGeometry.DF5.linear_input_white_actual
#print axioms CriticalGeometry.DF5.linear_input_white_actual
#check @CriticalGeometry.DF5.white_window_linear
#print axioms CriticalGeometry.DF5.white_window_linear
