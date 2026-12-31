import Unified.DotTakeover.G04Laplace.G04SmoothJointR1
import Unified.DotTakeover.G04Laplace.G04FwdStableBackwardR1
import Unified.DotTakeover.G04Laplace.G04FwdGaussBackwardR2
open MeasureTheory ProbabilityTheory Set Filter Topology Unified Stable SheTheorem
open Unified.Local16 Unified.Mild Theory05.Walsh
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 2000000
namespace G04.Dual.Grid
open Smooth Forward

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}
    {s t : ℝ≥0} {B : Set Ω}

/-- Smoothed forward payment on the true stable compensated integral.
The rate is the exact physical powerRate, not a substitute. -/
def stablePayment (a : Index) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (γ : ℝ) (s t : ℝ≥0) (B : Set Ω) (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioc s t, ∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair (h+(t:ℝ)-r) (X r ω) ν)) *
    ENNReal.ofReal ((powerRate a (stableBackwardAmplitude u γ ((t:ℝ)+h/2) t
      (test ν (h/2) (half_pos hh))) (r,ω)).toReal) ∂P ∂timeMeasure

def gaussianPayment (X : Paths.Process Ω) (u : Paths.Field Ω)
    (γ : ℝ) (s t : ℝ≥0) (B : Set Ω) (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioc s t, ∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair (h+(t:ℝ)-r) (X r ω) ν)) *
    ENNReal.ofReal ((Forward.gaussianRate (Gaussian.integrand γ u (backward t ((t:ℝ)+h/2)
      (test ν (h/2) (half_pos hh)))) (r,ω)).toReal) ∂P ∂timeMeasure

/-- Deterministic transport of the original scalar backward generator form.
Keeping rate as a parameter makes the proof independent of the driver. -/
theorem transport_forward_cell (X : Paths.Process Ω) (s t : ℝ≥0) (B : Set Ω)
    (hst : s ≤ t) (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ)
    (rate : ℝ≥0 × Ω → ℝ≥0∞)
    (hgen :
      let Y := fun r ω => ENNReal.ofReal (Real.exp (-(Gaussian.pair (X r ω)
        (Mild.heat (test ν (h/2) (half_pos hh)) ((t:ℝ)+h/2-r)))))
      (∫⁻ ω in B, Y t ω ∂P) = (∫⁻ ω in B, Y s ω ∂P) +
        ∫⁻ r in Ioc s t, ∫⁻ ω in B, Y r ω * ENNReal.ofReal ((rate (r,ω)).toReal) ∂P ∂timeMeasure) :
    (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair h (X t ω) ν)) ∂P) =
      (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair (h+(t:ℝ)-s) (X s ω) ν)) ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair (h+(t:ℝ)-r) (X r ω) ν)) *
        ENNReal.ofReal ((rate (r,ω)).toReal) ∂P ∂timeMeasure := by
  let Y := fun r ω => ENNReal.ofReal (Real.exp (-(Gaussian.pair (X r ω)
    (Mild.heat (test ν (h/2) (half_pos hh)) ((t:ℝ)+h/2-r)))))
  have hEq (r : ℝ≥0) (hr : r≤t) (ω : Ω) :
      Y r ω = ENNReal.ofReal (Real.exp (-pair (h+(t:ℝ)-r) (X r ω) ν)) := by
    have hlag : 0 < (t:ℝ)+h/2-r := by linarith [NNReal.coe_le_coe.mpr hr]
    unfold Y
    rw [heat_pair (X r ω) ν (half_pos hh) hlag,
      show (t:ℝ)+h/2-r+h/2 = h+t-r by ring]
  have ht : (fun ω => Y t ω) = fun ω => ENNReal.ofReal (Real.exp (-pair h (X t ω) ν)) := by
    funext ω; rw [hEq t le_rfl,show h+(t:ℝ)-t=h by ring]
  calc
    _ = ∫⁻ ω in B, Y t ω ∂P := lintegral_congr fun ω => (congrFun ht ω).symm
    _ = (∫⁻ ω in B, Y s ω ∂P) + ∫⁻ r in Ioc s t, ∫⁻ ω in B,
      Y r ω * ENNReal.ofReal ((rate (r,ω)).toReal) ∂P ∂timeMeasure := hgen
    _ = _ := by
      apply congrArg₂ (fun a b : ℝ≥0∞ => a+b)
      · exact lintegral_congr (hEq s hst)
      · apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        apply lintegral_congr
        intro ω
        rw [hEq r hr.2]

theorem stable_smoothed_cell {a : Index} {D : MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution D γ μ X u) (hst : s ≤ t) (hB : MeasurableSet[F s] B)
    (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair h (X t ω) ν)) ∂P) =
      (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair (h+(t:ℝ)-s) (X s ω) ν)) ∂P) +
      stablePayment (P:=P) a X u γ s t B h hh ν := by
  let rate := powerRate a (stableBackwardAmplitude u γ ((t:ℝ)+h/2) t (test ν (h/2) (half_pos hh)))
  have hR : (t:ℝ) < (t:ℝ)+h/2 := by linarith
  exact transport_forward_cell X s t B hst h hh ν rate
    (stable_backward_generator (T:=t) hx hR _ (test_integrable ν (half_pos hh))
      (test_nonneg ν (half_pos hh)) hst le_rfl hB)

theorem gaussian_smoothed_cell {D : WhiteNoise P F}
    (hx : Gaussian.WeakSolution D γ μ X u) (hst : s ≤ t) (hB : MeasurableSet[F s] B)
    (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair h (X t ω) ν)) ∂P) =
      (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair (h+(t:ℝ)-s) (X s ω) ν)) ∂P) +
      gaussianPayment (P:=P) X u γ s t B h hh ν := by
  let rate := Forward.gaussianRate (Gaussian.integrand γ u (backward t ((t:ℝ)+h/2) (test ν (h/2) (half_pos hh))))
  have hR : (t:ℝ) < (t:ℝ)+h/2 := by linarith
  exact transport_forward_cell X s t B hst h hh ν rate
    (gaussian_backward_generator (T:=t) hx hR _ (test_integrable ν (half_pos hh))
      (test_nonneg ν (half_pos hh)) hst le_rfl hB)

end G04.Dual.Grid
#print axioms G04.Dual.Grid.stable_smoothed_cell
#print axioms G04.Dual.Grid.gaussian_smoothed_cell
