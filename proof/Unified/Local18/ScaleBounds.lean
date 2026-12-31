import Unified.Local18.ScalePaths
import Unified.RegularCosts
import Unified.RegularLift

/-!
The nonlinear source has exponent j whereas the centered increment
has exponent q ≥ j. Rescaling by a factor r ≤ 1 therefore preserves
the driver estimates, including the constant term.
-/
noncomputable section
open MeasureTheory Set Filter
open Unified.Shift Unified.Regular Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → WithTop ℝ≥0} {X : Paths.Process Ω} {ξ : Ω → FM} {u : Paths.Field Ω}
    {r : ℝ≥0} {D : ℝ≥0} {a j q H : ℝ} {C : ℝ≥0∞}

omit m in
theorem scale_power (r : ℝ≥0) (hj : 0 ≤ j) (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) :
    Clock.power (scaledU r u) j ω p = (r : ℝ≥0∞)^j * Clock.power u j ω p := by
  rw [Clock.power, Clock.power, scaledU, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hj]

theorem scale_cost (r : ℝ≥0) (hj : 0 ≤ j) (W : ℝ × ℝ → ℝ≥0∞)
    (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω) (D : ℝ≥0) :
    (∫⁻ p, W p * Regular.moment P τ (scaledU r u) j p ∂Clock.spaceTime D) =
      (r : ℝ≥0∞)^j * ∫⁻ p, W p * Regular.moment P τ u j p ∂Clock.spaceTime D := by
  have hf := (ENNReal.rpow_lt_top_of_nonneg (x := (r : ℝ≥0∞)) hj ENNReal.coe_ne_top).ne
  unfold Regular.moment
  simp_rw [scale_power r hj, lintegral_const_mul' _ _ hf, mul_left_comm (W _) ((r : ℝ≥0∞)^j)]
  rw [lintegral_const_mul' _ _ hf]

theorem scale_test (hr : r ≤ 1) (hj : 0 ≤ j) (hjq : j ≤ q)
    {E : Set Ω} {f : Ω → ℝ} {Z : ℝ≥0∞}
    (h : (∫⁻ ω in E, ENNReal.ofReal |f ω| ^ q ∂P) ≤ C * (1+Z)) :
    (∫⁻ ω in E, ENNReal.ofReal |(r : ℝ) * f ω| ^ q ∂P) ≤
      C * (1 + (r : ℝ≥0∞)^j * Z) := by
  have hq := hj.trans hjq
  have hr' : (r : ℝ≥0∞) ≤ 1 := by exact_mod_cast hr
  have he (ω : Ω) : ENNReal.ofReal |(r : ℝ) * f ω| ^ q =
      (r : ℝ≥0∞)^q * ENNReal.ofReal |f ω| ^ q := by
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg r), ENNReal.ofReal_mul (NNReal.coe_nonneg r),
      ENNReal.ofReal_coe_nnreal, ENNReal.mul_rpow_of_nonneg _ _ hq]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq ENNReal.coe_ne_top).ne]
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_left_comm, mul_add, mul_one]
  exact mul_le_mul_right (add_le_add (ENNReal.rpow_le_one hr' hq)
    (mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_ge hr' hjq) _)) _

theorem scale_valueBound (hr : r ≤ 1) (hj : 0 ≤ j) (hjq : j ≤ q)
    (hv : ValueBound P τ ξ X u D a j q C) :
    ValueBound P τ (fun ω => r • ξ ω) (scaledX r X) (scaledU r u) D a j q C := by
  intro T ht ε he x
  simp only [scaledX, evolve_scale, ← mul_sub, scale_cost r hj]
  exact scale_test hr hj hjq (hv T ht ε he x)

theorem scale_incrementBound (hr : r ≤ 1) (hj : 0 ≤ j) (hjq : j ≤ q)
    (hi : IncrementBound P τ ξ X u D a j q H C) :
    IncrementBound P τ (fun ω => r • ξ ω) (scaledX r X) (scaledU r u) D a j q H C := by
  intro x z ε hx he
  simp only [scaledX, evolve_scale, ← mul_sub, mul_div_assoc, scale_cost r hj]
  exact scale_test hr hj hjq (hi x z ε hx he)

theorem scale_clock (hr : r ≤ 1) (hj : 0 ≤ j)
    (h : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime T) < ∞) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, Clock.power (scaledU r u) j ω p ∂Clock.spaceTime T) < ∞ := by
  filter_upwards [h] with ω hω
  intro T
  refine lt_of_le_of_lt (lintegral_mono fun p => ?_) (hω T)
  rw [scale_power r hj]
  exact mul_le_of_le_one_left' (ENNReal.rpow_le_one (by exact_mod_cast hr) hj)

end Unified.Local18
