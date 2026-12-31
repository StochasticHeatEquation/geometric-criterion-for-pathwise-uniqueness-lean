import RectangleUniform
import Unified.Local16.RegBoundsActual
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

def box (L : ℝ) : Set (Measure ℝ) :=
  {ν | L⁻¹ ≤ Localized.heat ν 1 0 ∧ Localized.heat ν 128 0 ≤ L}

theorem eval_zoom (μ : FiniteMeasure ℝ) {s D : ℝ} (hs : 0 < s) (hD : 0 < D) (k x : ℝ) :
    Localized.heat (zoom s k x μ) D 0 =
      s^(-k) * Localized.heat μ (D*s) x := by
  have h (z : ℝ) : heatKernel D (0 - (z-x)/Real.sqrt s) =
      Real.sqrt s * heatKernel (D*s) (x-z) := by
    simpa only [mul_zero,add_zero,mul_comm s D] using
      Local18.Focus.heatZoomKernel hs hD x 0 z
  unfold Localized.heat zoom
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (by fun_prop) (show AEStronglyMeasurable (fun y => heatKernel D (0-y)) _ from ((continuous_heatKernel hD).comp ((continuous_const (y:=(0:ℝ))).sub continuous_id)).aestronglyMeasurable)]
  simp_rw [h,integral_const_mul]
  rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hs,sub_add_cancel]

def atBox (U : Paths.Process Ω) (b k L u y : ℝ) (i : ℕ) : Set Ω :=
  {z | zoom (b^i) k y (U (clock b u i) z) ∈ box L}

def Rtest (U : Paths.Process Ω) (b k u y : ℝ) (n i : ℕ) (z : Ω) :=
  (b^n)^(-k) * Localized.heat (U (clock b u i) z) (127*b^n + b^i) y

def pass (U : Paths.Process Ω) (b k K θ u y : ℝ) (n i : ℕ) : Set Ω :=
  {z | Rtest U b k u y n (i+1) z ≤
    Rtest U b k u y n i z + (1 + Rtest U b k u y n i z) * (K * θ^(i-n))}

def tests (U : Paths.Process Ω) (b k L K θ u y : ℝ) : ℕ → Set Ω
  | 0 => atBox U b k L u y 0
  | i+1 => atBox U b k L u y (i+1) ∩ ⋂ n ≤ i, pass U b k K θ u y n i

theorem atBox_meas (ad : Adapted F U) (hb : 0 < b) (k L u y : ℝ) (i : ℕ) :
    MeasurableSet[F (clock b u i)] (atBox U b k L u y i) := by
  letI := F (clock b u i)
  have ev (D : ℝ) (hd : 0 < D) :
      Measurable[F (clock b u i)] (fun z =>
        Localized.heat (zoom (b^i) k y (U (clock b u i) z)) D 0) := by
    simp_rw [eval_zoom _ (pow_pos hb i) hd]
    exact measurable_const.mul (Shift.Endpoint.measurable_evolve (ad _) (mul_pos hd (pow_pos hb i)) y)
  exact (measurableSet_le measurable_const (ev 1 (by norm_num))).inter
    (measurableSet_le (ev 128 (by norm_num)) measurable_const)

theorem test_meas (ad : Adapted F U) (hb : 0 < b) (k u y : ℝ) (n i : ℕ) :
    Measurable[F (clock b u i)] (Rtest U b k u y n i) := by
  letI := F (clock b u i)
  exact measurable_const.mul (Shift.Endpoint.measurable_evolve (ad _) (by positivity :
    0 < 127*b^n + b^i) y)

theorem pass_meas (ad : Adapted F U) (hb : 0 < b) (hb' : b < 1) (k K θ u y : ℝ) (n i : ℕ) :
    MeasurableSet[F (clock b u (i+1))] (pass U b k K θ u y n i) := by
  have m := (test_meas ad hb k u y n i).mono (F.mono (clock_mono hb hb' u (Nat.le_succ i))) le_rfl
  exact measurableSet_le (test_meas ad hb k u y n (i+1))
    (m.add ((measurable_const.add m).mul measurable_const))

theorem tests_meas (ad : Adapted F U) (hb : 0 < b) (hb' : b < 1)
    (k L K θ u y : ℝ) (i : ℕ) :
    MeasurableSet[F (clock b u i)] (tests U b k L K θ u y i) := by
  cases i with
  | zero => exact atBox_meas ad hb k L u y 0
  | succ i => exact (atBox_meas ad hb k L u y (i+1)).inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => pass_meas ad hb hb' k K θ u y n i)

#print axioms eval_zoom
#print axioms tests_meas
end RectangleScreen
