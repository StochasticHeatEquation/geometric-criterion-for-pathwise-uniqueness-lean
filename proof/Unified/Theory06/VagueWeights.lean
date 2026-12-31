import Unified.HeatStart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The finite states and exact weight of weighted-vague-compactness.
The projection names correspond to CriticalGeometry.heatMoment,
wide and hitBox at 24c8b2aa. -/
noncomputable section
open MeasureTheory Real SheTheorem Set
namespace Unified.Theory06.Vague

abbrev State := FiniteMeasure ℝ
def moment (ν : State) (t : ℝ) := ∫ z, heatKernel t z ∂(ν : Measure ℝ)
def Y (ν : State) := moment ν 128
def Z (ν : State) := moment ν 1
def V (ν : State) := Y ν ^ (1/4:ℝ) * (1+Z ν)^(-8:ℝ)
def box (L : ℝ) (ν : State) := L⁻¹ ≤ Z ν ∧ Y ν ≤ L
def level (L : ℝ) := {ν : State | Y ν ≤ L}

theorem moment_int (ν : State) {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel t) (ν : Measure ℝ) := by
  simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable ν ht 0

/-- Same support argument as Geometry.WeightRatio.heatMomentStrict. -/
theorem moment_pos {ν : State} (nz : ν ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < moment ν t := by
  rw [moment,integral_pos_iff_support_of_nonneg (fun _ => heatKernel_nonneg _ _) (moment_int ν ht),
    show Function.support (heatKernel t) = univ by ext y; simp [(heatKernel_pos ht y).ne']]
  exact pos_of_ne_zero (Measure.measure_univ_ne_zero.mpr (fun h => nz (Subtype.ext h)))

theorem y_nonneg (ν : State) : 0 ≤ Y ν := integral_nonneg fun _ => heatKernel_nonneg _ _
theorem z_nonneg (ν : State) : 0 ≤ Z ν := integral_nonneg fun _ => heatKernel_nonneg _ _
theorem y_pos {ν : State} (nz : ν ≠ 0) : 0 < Y ν := moment_pos nz (by norm_num)
theorem z_pos {ν : State} (nz : ν ≠ 0) : 0 < Z ν := moment_pos nz zero_lt_one
theorem v_pos {ν : State} (nz : ν ≠ 0) : 0 < V ν :=
  mul_pos (Real.rpow_pos_of_pos (y_pos nz) _)
    (Real.rpow_pos_of_pos (add_pos zero_lt_one (z_pos nz)) _)

theorem v_zero : V 0 = 0 := by simp [V,Y,moment]

theorem v_nonneg (ν : State) : 0 ≤ V ν :=
  mul_nonneg (Real.rpow_nonneg (y_nonneg ν) _)
    (Real.rpow_nonneg (add_nonneg zero_le_one (z_nonneg ν)) _)

theorem compare_heat (x : ℝ) : heatKernel 1 x ≤ √128 * heatKernel 128 x := by
  rw [heatKernel,ite_eq_left zero_lt_one,heatKernel,ite_eq_left (by norm_num : (0:ℝ) < 128),
    ← mul_assoc, mul_one, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2*π),mul_inv,
    mul_left_comm (√128),mul_inv_cancel₀ (by positivity : (√128 : ℝ) ≠ 0),mul_one,mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith [sq_nonneg x])

theorem compare (ν : State) : Z ν ≤ √128 * Y ν := by
  unfold Z Y moment
  rw [← integral_const_mul]
  exact integral_mono (moment_int ν zero_lt_one)
    ((moment_int ν (by norm_num : (0:ℝ) < 128)).const_mul _) compare_heat

theorem v_upper {ν : State} {L : ℝ} (h : Y ν ≤ L) : V ν ≤ L^(1/4:ℝ) := by
  have e : 1 ≤ 1+Z ν := le_add_of_nonneg_right (z_nonneg ν)
  have b := Real.rpow_le_rpow_of_nonpos zero_lt_one e (by norm_num : (-8:ℝ) ≤ 0)
  rw [Real.one_rpow] at b
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (y_nonneg ν) _) b).trans
    (Real.rpow_le_rpow (y_nonneg ν) h (by norm_num))

def floorV (a A : ℝ) := a^(1/4:ℝ) * (1+√128*A)^(-8:ℝ)
def boxFloor (L : ℝ) := floorV (L⁻¹/√128) L

theorem floor_pos {a A : ℝ} (ha : 0 < a) (hA : 0 ≤ A) : 0 < floorV a A := by
  unfold floorV; positivity

theorem boxFloor_pos {L : ℝ} (h : 0 < L) : 0 < boxFloor L :=
  floor_pos (by positivity) h.le

theorem floor_le {a A : ℝ} {ν : State} (ha : 0 ≤ a) (l : a ≤ Y ν) (h : Y ν ≤ A) :
    floorV a A ≤ V ν := by
  have z := (compare ν).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  have p : 0 < 1+Z ν := add_pos_of_pos_of_nonneg zero_lt_one (z_nonneg ν)
  exact mul_le_mul (Real.rpow_le_rpow ha l (by norm_num))
    (Real.rpow_le_rpow_of_nonpos p (by linarith only [z]) (by norm_num))
      (Real.rpow_nonneg (by linarith only [z,p]) _) (Real.rpow_nonneg (y_nonneg ν) _)

theorem box_lower {L : ℝ} (h : 0 < L) {ν : State} (b : box L ν) : boxFloor L ≤ V ν := by
  refine floor_le (by positivity) ?_ b.2
  rw [div_le_iff₀ (by positivity : 0 < (√128:ℝ)),mul_comm]
  exact b.1.trans (compare ν)

#print axioms compare
#print axioms v_pos
#print axioms box_lower
end Unified.Theory06.Vague
