import Unified.Laplace30.Profile
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Real Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Unified.Laplace30.Coarse.Smooth
set_option maxHeartbeats 1500000

def radius (ε x : ℝ) := Real.sqrt (x^2+ε^2)
def plus (ε x : ℝ) := (x+radius ε x)/2
def plusOne (ε x : ℝ) := (1+x/radius ε x)/2
def plusTwo (ε x : ℝ) := ε^2/(2*radius ε x^3)

variable {ε x : ℝ}

theorem radius_pos (hε : 0 < ε) (x : ℝ) : 0 < radius ε x :=
  Real.sqrt_pos.2 (by positivity)

theorem radius_sq (ε x : ℝ) : radius ε x ^ 2 = x^2+ε^2 :=
  Real.sq_sqrt (by positivity)

theorem abs_le_radius (ε x : ℝ) : |x| ≤ radius ε x := by
  have h₁ : 0 ≤ radius ε x := Real.sqrt_nonneg (x^2+ε^2)
  have h₂ := radius_sq ε x
  have h₃ := sq_abs x
  apply (sq_le_sq₀ (abs_nonneg x) h₁).mp
  rw [h₃,h₂]
  nlinarith [sq_nonneg ε]

theorem plus_smooth (hε : 0 < ε) : ContDiff ℝ ∞ (plus ε) := by
  have hr : ContDiff ℝ ∞ (radius ε) := by
    unfold radius
    apply ((contDiff_id.pow 2).add contDiff_const).sqrt
    intro x
    positivity
  exact (contDiff_id.add hr).div_const _

theorem radius_deriv (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (radius ε) (x / radius ε x) x := by
  have h := (((hasDerivAt_id' x).pow 2).add_const (ε^2)).sqrt (by positivity : x^2+ε^2 ≠ 0)
  convert h using 1
  · rfl
  · simp [radius]
    field_simp

theorem plus_deriv (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (plus ε) (plusOne ε x) x := by
  exact ((hasDerivAt_id' x).add (radius_deriv hε x)).div_const 2

theorem plusOne_deriv (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (plusOne ε) (plusTwo ε x) x := by
  have hr := radius_pos hε x
  have h := ((hasDerivAt_const x (1:ℝ)).add
    ((hasDerivAt_id' x).div (radius_deriv hε x) hr.ne')).div_const 2
  convert h using 1
  · rfl
  unfold plusTwo
  simp only [one_mul,zero_add]
  field_simp
  nlinarith [radius_sq ε x]

theorem plus_bounds (hε : 0 < ε) (x : ℝ) : 0 ≤ plus ε x ∧ plus ε x ≤ radius ε x := by
  have hh := abs_le_radius ε x
  have hl := (abs_le.mp hh).1
  have hu := (abs_le.mp hh).2
  unfold plus
  constructor <;> linarith

theorem plusOne_bounds (hε : 0 < ε) (x : ℝ) :
    0 ≤ plusOne ε x ∧ plusOne ε x ≤ 1 := by
  have hr := radius_pos hε x
  have hh := abs_le_radius ε x
  have hl : -1 ≤ x / radius ε x := by
    rw [le_div_iff₀ hr]
    simpa using (abs_le.mp hh).1
  have hu : x / radius ε x ≤ 1 := by
    rw [div_le_iff₀ hr]
    simpa using (abs_le.mp hh).2
  unfold plusOne
  constructor <;> linarith

theorem plusTwo_nonneg (hε : 0 < ε) (x : ℝ) : 0 ≤ plusTwo ε x := by
  unfold plusTwo
  have hr := radius_pos hε x
  positivity

theorem plus_mul_second (hε : 0 < ε) (x : ℝ) :
    plus ε x * plusTwo ε x ≤ 1/2 := by
  have hr := radius_pos hε x
  refine (mul_le_mul_of_nonneg_right (plus_bounds hε x).2 (plusTwo_nonneg hε x)).trans ?_
  unfold plusTwo
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul_of_nonneg_right (show ε^2 ≤ radius ε x^2 by rw [radius_sq]; nlinarith) hr.le]

def eps (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
theorem eps_limit : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem radius_limit (x : ℝ) : Tendsto (fun n => radius (eps n) x) atTop (𝓝 |x|) := by
  have h := (tendsto_const_nhds (x := x^2)).add (eps_limit.pow 2)
  have h' := (Real.continuous_sqrt.tendsto _).comp h
  simpa [radius,Function.comp_def,Real.sqrt_sq_eq_abs] using h'

theorem plus_limit (x : ℝ) : Tendsto (fun n => plus (eps n) x) atTop (𝓝 (max x 0)) := by
  have h := ((tendsto_const_nhds (x := x)).add (radius_limit x)).div_const 2
  have he : (x+|x|)/2 = max x 0 := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,max_eq_left h]; ring
    · rw [abs_of_nonpos h,max_eq_right h]; ring
  simpa only [plus,he] using h

theorem plusOne_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n => plusOne (eps n) x) atTop (𝓝 (if 0 < x then 1 else 0)) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x:=x)).div (radius_limit x) (abs_ne_zero.mpr hx))).div_const 2
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have he : (1 + x / |x|) / 2 = 0 := by rw [abs_of_neg hneg]; field_simp; ring
    simpa [plusOne,hneg.not_gt,he] using h
  · have he : (1 + x / |x|) / 2 = 1 := by rw [abs_of_pos hpos]; field_simp; ring
    simpa [plusOne,hpos,he] using h

theorem plusTwo_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n => plusTwo (eps n) x) atTop (𝓝 0) := by
  have h := (eps_limit.pow 2).div
    ((tendsto_const_nhds (x := (2:ℝ))).mul ((radius_limit x).pow 3))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (abs_ne_zero.mpr hx)))
  change Tendsto (fun n => eps n ^ 2 / (2 * radius (eps n) x ^ 3)) atTop (𝓝 ((0:ℝ)^2 / (2 * |x|^3))) at h
  simpa [plusTwo] using h

end Unified.Laplace30.Coarse.Smooth
#print axioms Unified.Laplace30.Coarse.Smooth.plus_smooth
#print axioms Unified.Laplace30.Coarse.Smooth.plusOne_deriv
#print axioms Unified.Laplace30.Coarse.Smooth.plus_mul_second
#print axioms Unified.Laplace30.Coarse.Smooth.plus_limit
#print axioms Unified.Laplace30.Coarse.Smooth.plusOne_limit
#print axioms Unified.Laplace30.Coarse.Smooth.plusTwo_limit
