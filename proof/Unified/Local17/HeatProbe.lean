import Unified.HeatStart
import Unified.Local17.TwoWeights
import Unified.Local17.ResolventDivergence

/-! The physical state and the small-set term of the spectral drift.
The moment is definitionally CriticalGeometry.heatMoment (24c8b2aa, OffBox).
The zero measure is omitted only from the weighted norm. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

abbrev FM := FiniteMeasure ℝ
abbrev State := {μ : FM // μ ≠ 0}

theorem inhabited_state : Nonempty State := by
  refine ⟨⟨⟨Measure.dirac (0 : ℝ), inferInstance⟩, ?_⟩⟩
  intro h
  have e : Measure.dirac (0 : ℝ) = 0 := congrArg (fun μ : FM => μ.toMeasure) h
  simpa using congrArg (fun m : Measure ℝ => m univ) e

def moment (μ : FM) (t : ℝ) := ∫ z, heatKernel t z ∂(μ : Measure ℝ)
def Y (μ : State) := moment μ.val 128
def Z (μ : State) := moment μ.val 1
def V := mainWeight Y Z
def J := probe ∘ Z

theorem moment_int (μ : FM) {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel t) (μ : Measure ℝ) := by
  simpa only [zero_sub, heatKernel_neg] using HeatStart.slice_integrable μ ht 0

theorem moment_meas {t : ℝ} (ht : 0 < t) : Measurable (fun μ : FM => moment μ t) := by
  have h := (continuous_heatKernel ht).measurable
  have m : Measurable (fun μ : FM => (μ : Measure ℝ)) := measurable_subtypeVal
  convert ((Measure.measurable_lintegral h.ennreal_ofReal).comp m).ennreal_toReal using 1
  funext μ
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    h.aestronglyMeasurable

theorem moment_pos (μ : State) {t : ℝ} (ht : 0 < t) : 0 < moment μ.val t := by
  rw [moment, integral_pos_iff_support_of_nonneg (fun _ => heatKernel_nonneg _ _)
    (moment_int _ ht), show Function.support (heatKernel t) = univ by
      ext y; simp [(heatKernel_pos ht y).ne']]
  exact pos_of_ne_zero (Measure.measure_univ_ne_zero.mpr fun e => μ.property (Subtype.ext e))

theorem my : Measurable Y := (moment_meas (by norm_num : (0:ℝ) < 128)).comp measurable_subtypeVal
theorem mz : Measurable Z := (moment_meas zero_lt_one).comp measurable_subtypeVal
theorem yp (μ : State) : 0 < Y μ := moment_pos μ (by norm_num)
theorem zp (μ : State) : 0 < Z μ := moment_pos μ zero_lt_one
theorem zn (μ : State) : 0 ≤ Z μ := (zp μ).le

theorem narrow_le (μ : State) : Z μ ≤ Real.sqrt 128 * Y μ := by
  unfold Z Y moment
  rw [← integral_const_mul]
  refine integral_mono (moment_int _ zero_lt_one)
    ((moment_int _ (by norm_num : (0:ℝ) < 128)).const_mul _) ?_
  intro z
  change heatKernel 1 z ≤ Real.sqrt 128 * heatKernel 128 z
  rw [heatKernel, ite_eq_left zero_lt_one, heatKernel, ite_eq_left (by norm_num : (0:ℝ) < 128),
    mul_one, Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), mul_inv_rev, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel₀ (by positivity : Real.sqrt 128 ≠ 0), one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z]))
    (by positivity)

theorem weight_formula (μ : State) :
    V μ = moment μ.val 128 ^ (1/4 : ℝ) * (1 + moment μ.val 1) ^ (-8 : ℝ) := by
  change Y μ ^ (1/4 : ℝ) / (1 + Z μ)^8 = Y μ ^ (1/4 : ℝ) * (1 + Z μ)^(-8 : ℝ)
  rw [Real.rpow_neg (by linarith [zp μ] : 0 ≤ 1 + Z μ), div_eq_mul_inv,
    show (8:ℝ) = ((8:ℕ) : ℝ) by norm_num, Real.rpow_natCast]

def floorJ (M : ℝ) := M⁻¹ * Real.exp (-(Real.sqrt 128 * M))

theorem probe_box {M : ℝ} (hm : 0 < M) :
    0 < floorJ M ∧ ∀ μ ∈ box Y Z M, floorJ M ≤ J μ := by
  refine ⟨mul_pos (inv_pos.mpr hm) (Real.exp_pos _), ?_⟩
  intro μ h
  have z := (narrow_le μ).trans (mul_le_mul_of_nonneg_left h.1 (Real.sqrt_nonneg _))
  exact mul_le_mul h.2 (Real.exp_le_exp.mpr (neg_le_neg z)) (Real.exp_pos _).le (zn μ)

theorem probe_main : ∃ A : ℝ, 0 ≤ A ∧ ∀ μ, J μ ≤ A * V μ := by
  obtain ⟨A, ha, he⟩ := probe_le_aux yp zn narrow_le (show (1/4:ℝ) ∈ Icc (0:ℝ) 1 by
    constructor <;> norm_num)
  refine ⟨A, ha, fun μ => (he μ).trans (mul_le_mul_of_nonneg_left ?_ ha)⟩
  simpa only [V, sub_self, Real.rpow_zero, one_mul] using ratio_aux yp zn (1/4) μ

end Unified.Local17.Physical
