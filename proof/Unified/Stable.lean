import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
Deterministic intensity from the original unified.tex, lines 274–289.
Marks are real coordinates supported on (0, ∞). No PRM or stochastic
integral construction is assumed here.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace Unified.Stable

/-- This construction excludes the Gaussian endpoint. -/
abbrev Index := Ioo (1 : ℝ) 2

variable (a : Index)

def coefficient : ℝ := a.val * (a.val - 1) / Real.Gamma (2 - a.val)

theorem coefficient_pos : 0 < coefficient a :=
  div_pos (mul_pos (lt_trans zero_lt_one a.property.1) (sub_pos.mpr a.property.1))
    (Real.Gamma_pos_of_pos (sub_pos.mpr a.property.2))

def density (z : ℝ) : ℝ := coefficient a * z ^ (-1 - a.val)

theorem density_pos {z : ℝ} (hz : 0 < z) : 0 < density a z :=
  mul_pos (coefficient_pos a) (Real.rpow_pos_of_pos hz _)

theorem measurable_density : Measurable (density a) :=
  by unfold density; fun_prop

def marks : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun z ↦ ENNReal.ofReal (density a z))

instance sigmaFinite_marks : SigmaFinite (marks a) := by
  unfold marks
  infer_instance

theorem marks_nonpositive : marks a (Iic 0) = 0 := by
  rw [marks, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic, Ioc_eq_empty_of_le le_rfl, Measure.restrict_empty, lintegral_zero_measure]

/-- Lebesgue time on the nonnegative half-line, Lebesgue space, then positive marks. -/
def intensity : Measure (ℝ≥0 × ℝ × ℝ) :=
  ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)).prod
    ((volume : Measure ℝ).prod (marks a))

instance sigmaFinite_intensity : SigmaFinite (intensity a) := by
  unfold intensity
  have : SigmaFinite ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)) :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  infer_instance

theorem intensity_rectangle (T : Set ℝ≥0) (B C : Set ℝ) :
    intensity a (T ×ˢ B ×ˢ C) =
      ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)) T * (volume B * marks a C) := by
  rw [intensity, Measure.prod_prod, Measure.prod_prod]

theorem moment_iff (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ Ioi 0) :
    IntegrableOn (fun z : ℝ ↦ z ^ p) s (marks a) ↔
      IntegrableOn (fun z : ℝ ↦ z ^ (-1 - a.val + p)) s := by
  rw [IntegrableOn, marks, restrict_withDensity hs, Measure.restrict_restrict hs,
    inter_eq_self_of_subset_left h,
    integrable_withDensity_iff_integrable_smul' (measurable_density a).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine Iff.trans ?_ (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (coefficient_pos a).ne') (fun z : ℝ ↦ z ^ (-1 - a.val + p)))
  apply integrableOn_congr_fun _ hs
  intro z hz
  have hz' : 0 < z := h hz
  simp only [ENNReal.toReal_ofReal (density_pos a hz').le, smul_eq_mul]
  rw [density, Real.rpow_add hz', mul_assoc]

theorem small_moment_iff (p : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : ℝ ↦ z ^ p) (Ioo 0 r) (marks a) ↔ a.val < p := by
  rw [moment_iff a p measurableSet_Ioo Ioo_subset_Ioi_self,
    intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  constructor <;> intro h <;> linarith

theorem large_moment_iff (p : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : ℝ ↦ z ^ p) (Ioi r) (marks a) ↔ p < a.val := by
  rw [moment_iff a p measurableSet_Ioi (Ioi_subset_Ioi hr.le), integrableOn_Ioi_rpow_iff hr]
  constructor <;> intro h <;> linarith

theorem small_square {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : ℝ ↦ z ^ 2) (Ioo 0 r) (marks a) := by
  simpa [Real.rpow_two] using (small_moment_iff a 2 hr).mpr a.property.2

theorem large_first {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : ℝ ↦ z) (Ioi r) (marks a) := by
  simpa using (large_moment_iff a 1 hr).mpr a.property.1

end Unified.Stable
