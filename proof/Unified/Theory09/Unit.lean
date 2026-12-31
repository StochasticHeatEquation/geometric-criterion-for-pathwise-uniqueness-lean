import Unified.Theory09.Actual

open MeasureTheory Filter Real SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory09

/-- Density in the unit heat coordinates of the pointwise noise calculation. -/
def unitProfile (h k x : ℝ) (v : ℝ → ℝ) (y : ℝ) := h ^ (-k) * v (x + √h*y)

theorem unit_heat (y : ℝ) :
    heatKernel 1 y = (1 / √(2*π)) * exp (-y^2 / 2) := by
  simp [SheTheorem.heatKernel]

theorem rescale_weight {h : ℝ} (hh : 0 < h) (k x : ℝ) (v : ℝ → ℝ) (y : ℝ) :
    heatKernel 1 y * unitProfile h k x v y =
      √h * (weight h k x (x + √h*y) * v (x + √h*y)) := by
  have hs := sqrt_pos.mpr hh
  rw [unit_heat,weight,SheTheorem.heatKernel,ite_eq_left hh,
    sqrt_mul (by positivity : 0 ≤ 2*π),show x - (x + √h*y) = -(√h*y) by ring,
    neg_sq,mul_pow,Real.sq_sqrt hh.le,show -(h*y^2)/(2*h) = -y^2/2 by field_simp]
  unfold unitProfile
  field_simp

theorem unit_mass {h : ℝ} (hh : 0 < h) (k x : ℝ) (v : ℝ → ℝ) :
    (∫ y, heatKernel 1 y * unitProfile h k x v y) = ∫ y, weight h k x y * v y := by
  simp_rw [rescale_weight hh k x v]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => weight h k x (x+y) * v (x+y)),
    integral_add_left_eq_self (fun y => weight h k x y * v y),
    abs_of_pos (inv_pos.mpr (sqrt_pos.mpr hh)),smul_eq_mul,mul_inv_cancel_left₀
      (sqrt_pos.mpr hh).ne']

theorem unit_shape {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (k x z : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    normalized (√(c/h)) x z (weight h k x) v t =
      heatKernel 1 (t / √c) * unitProfile h k x v (t / √c) / (z * √c) := by
  rw [rescale_weight hh,normalized,sqrt_div hc.le,inv_div,
    show √h / √c * t = √h * (t / √c) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} {a h : ℝ} {n : ℕ}

theorem stopped_L1 (H : Paths.PathData P F α μ X u) (σ : Ω → WithTop ℝ≥0) :
    ∀ᵐ p ∂stopped P σ, Integrable (leftField u p) volume := by
  apply ae_restrict_of_ae
  filter_upwards [H.leftDensity] with p hp
  have hm : Measurable (u p.2.toNNReal p.1) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := H.predictable
    exact hm.comp ((measurable_const (a := (p.2.toNNReal,p.1))).prodMk measurable_id)
  have hi : Integrable (fun _ => (1:ℝ)) (Paths.densityMeasure (u p.2.toNNReal p.1)) := by
    rw [← hp]
    exact integrable_const _
  simpa only [NNReal.smul_def,smul_eq_mul,mul_one] using!
    (integrable_withDensity_iff_integrable_smul hm).mp hi

/-- The four density inputs of the unit-coordinate pointwise formulas are
simultaneously valid at almost every pre-stop state. -/
theorem stopped_unit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (hh : a ≤ h) (γ k x : ℝ)
    (hn : 0 < n) (T t : ℝ≥0) :
    ∀ᵐ p ∂stopped P (shapeStop X u a (α*γ) n T t),
      let U := unitProfile h k x (leftField u p)
      let z := weightedMass u (weight h k x) p
      0 < z ∧ (∀ y, 0 ≤ U y) ∧ Integrable U volume ∧
        Integrable (fun y => U y ^ 2) volume ∧ (∫ y, heatKernel 1 y * U y) = z := by
  have ht := ha.trans_le hh
  have hz := (shape_coefficients H ha hh (α*γ) k x hn T t).1
  have hle : shapeStop X u a (α*γ) n T t ≤ SheTheorem.energyStop (rootRate u 2) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..)))
  have h2 := (stopped_square (P := P) H.predictable (shapeStop_time H ha (α*γ) n T t) hle).1
  filter_upwards [hz,stopped_L1 H _,h2] with p hp hi hs
  have haff (v : ℝ → ℝ) (hv : Integrable v volume) :
      Integrable (fun y => v (x + √h*y)) volume :=
    ((measurePreserving_add_left volume x).integrable_comp_of_integrable hv).comp_mul_left'
      (sqrt_pos.mpr ht).ne'
  refine ⟨hp,fun y => mul_nonneg (rpow_nonneg ht.le _) (NNReal.coe_nonneg _),
    (haff _ hi).const_mul _,?_,unit_mass ht k x _⟩
  simp only [unitProfile,mul_pow]
  exact (haff _ hs.integrable_sq).const_mul _


/-- Exact spatial change of variables for the relative marks, including
the clock power and the Jacobian. -/
theorem unit_rate {h : ℝ} (hh : 0 < h) (k x j : ℝ) (v R : ℝ → ℝ)
    (hv : ∀ y, 0 ≤ v y) :
    (∫ y, unitProfile h k x v y ^ j * R (x + √h*y)) =
      (h ^ (-k)) ^ j * (√h)⁻¹ * ∫ y, v y ^ j * R y := by
  have he (y) : unitProfile h k x v y ^ j * R (x + √h*y) =
      (h ^ (-k)) ^ j * (v (x + √h*y) ^ j * R (x + √h*y)) := by
    rw [unitProfile,Real.mul_rpow (Real.rpow_nonneg hh.le _) (hv _),mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => v (x+y)^j * R (x+y)),
    integral_add_left_eq_self (fun y => v y^j * R y),
    abs_of_pos (inv_pos.mpr (sqrt_pos.mpr hh)),smul_eq_mul,mul_assoc]

theorem unit_square_clock [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (hh : a ≤ h) (γ k x : ℝ)
    (n : ℕ) (T t : ℝ≥0) :
    Integrable (fun p => ∫ y, unitProfile h k x (leftField u p) y ^ 2)
      (stopped P (shapeStop X u a (α*γ) n T t)) := by
  have hle : shapeStop X u a (α*γ) n T t ≤ energyStop (rootRate u 2) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..)))
  have hi := (stopped_square (P := P) H.predictable (shapeStop_time H ha (α*γ) n T t) hle).2
  refine (hi.const_mul ((h ^ (-k)) ^ (2:ℕ) * (√h)⁻¹)).congr (.of_forall fun p => ?_)
  simpa only [mul_one,Real.rpow_two] using
    (unit_rate (ha.trans_le hh) k x 2 (leftField u p) (fun _ => 1)
      (fun _ => NNReal.coe_nonneg _)).symm

end Unified.Theory09
