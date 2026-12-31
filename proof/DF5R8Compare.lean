import DF5R8Positive
import DF5R4WhiteMean

/-! The physical signed-window witness for arbitrary initial measures
on the given W and usual filtration. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window.White
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ B k : ℝ} {μ ν : FiniteMeasure ℝ}

theorem positive_windows_actual (W : WhiteNoise P F) : PositiveWindows W := by
  intro s d hd x ι inst e
  exact DC30.l16_white_positive
    (unitWhite W (τ:=fun _ => s) (isStoppingTime_const F s) hd x) e

theorem physical_signed_window (px : Gaussian.Solution W γ μ X u)
    (py : Gaussian.Solution W γ ν Y v)
    {l d : ℝ} (hl : 0 < l) (hd : 0 < d) (x : ℝ)
    (hB : 0 < B) (hsmall : B ≤ whiteThreshold) :
    let k := exponent 2 γ
    witness (F (l-400*d).toNNReal) (F l.toNNReal) P
      (height u d k (fun _ => l) x - height v d k (fun _ => l) x)
      (variationHeat (startAt (X l.toNNReal) (Y l.toNNReal) d k x))
      (rawClock u v 2 γ B k d (fun _ => l) x) 2 (errorCost (Tail.gaussConst 1)) :=
  linear_no_space px py (positive_windows_actual W) hl hd x
    (white_balance px.admissible.2) hB hsmall

theorem linear_input_white_closed (px : Gaussian.Solution W γ μ X u)
    (py : Gaussian.Solution W γ ν Y v)
    (hB : 0 < B) (hsmall : B ≤ whiteThreshold) :
    linearInput P F X Y u v 2 γ B (exponent 2 γ) :=
  linear_input_white px py (positive_windows_actual W) (white_space_mean px)
    (white_space_mean py) hB hsmall

end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.positive_windows_actual
#print axioms Unified.Local20.Window.White.positive_windows_actual
#check @Unified.Local20.Window.White.physical_signed_window
#print axioms Unified.Local20.Window.White.physical_signed_window
#check @Unified.Local20.Window.White.linear_input_white_closed
#print axioms Unified.Local20.Window.White.linear_input_white_closed
