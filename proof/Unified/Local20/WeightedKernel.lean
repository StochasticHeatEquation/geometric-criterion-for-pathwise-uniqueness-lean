import SheTheorem.HeatKernel
import Mathlib.Tactic.Linarith

/-!
25b7dffd, components/weighted-noise-kernel-proof.tex, first paragraph.
Use p_t² = p_{2t}(0) p_{t/2} and the existing free heat semigroup
to integrate in space. The emitting point is (v,z), output (r,y).
-/

open MeasureTheory Set Real SheTheorem
noncomputable section
namespace Unified.Local20

/-- Same weight as CriticalGeometry.heatWeight at 24c8b2aa. -/
def weight (p : ℝ × ℝ) : ℝ := heatKernel (4 - 2 * p.1) p.2

/-- The kernel is zero for r ≤ v by the project's definition of heatKernel. -/
def weightedKernel (v z : ℝ) (p : ℝ × ℝ) : ℝ :=
  weight p * heatKernel (p.1 - v) (p.2 - z)

theorem weight_pos {r : ℝ} (hr : r ≤ 1) (y : ℝ) : 0 < weight (r,y) :=
  heatKernel_pos (show 0 < 4 - 2 * r by linarith) _

private theorem kernel_square {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x ^ 2 = (2 * π * t)⁻¹ * exp (-(x ^ 2) / t) := by
  rw [heatKernel, ite_eq_left ht, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    pow_two, ← Real.exp_add,
    show -(x ^ 2) / (2 * t) + -(x ^ 2) / (2 * t) = -(x ^ 2) / t by ring]

theorem square_half_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x ^ 2 = heatKernel (2 * t) 0 * heatKernel (t / 2) x := by
  rw [kernel_square ht, heatKernel, ite_eq_left (show 0 < 2 * t by positivity),
    heatKernel, ite_eq_left (half_pos ht)]
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one,
    show 2 * (t / 2) = t by ring]
  rw [← mul_assoc, ← mul_inv, ← Real.sqrt_mul (by positivity),
    show 2 * π * (2 * t) * (2 * π * (t / 2)) = (2 * π * t)^2 by ring,
    Real.sqrt_sq (by positivity)]

/-- Exact squared spatial mass, with integrability to avoid totalized integrals. -/
theorem slice_identity {B t : ℝ} (hB : 0 < B) (ht : 0 < t) (z : ℝ) :
    Integrable (fun y => (heatKernel B y * heatKernel t (y - z))^2) volume ∧
    (∫ y, (heatKernel B y * heatKernel t (y - z))^2) =
      heatKernel (2 * t) 0 * (heatKernel (2 * B) 0 * heatKernel ((B+t)/2) z) := by
  have eq (y : ℝ) : (heatKernel B y * heatKernel t (y - z))^2 =
      (heatKernel (2 * t) 0 * heatKernel (2 * B) 0) *
        (heatKernel (B/2) (0-y) * heatKernel (t/2) (y-z)) := by
    rw [mul_pow, square_half_time hB, square_half_time ht, zero_sub, heatKernel_neg]
    ring
  simp_rw [eq]
  refine ⟨(integrable_heatKernel_mul_heatKernel (half_pos hB) (half_pos ht) 0 z).const_mul _, ?_⟩
  rw [integral_const_mul, integral_heatKernel_mul_heatKernel (half_pos hB) (half_pos ht),
    zero_sub, heatKernel_neg, add_div, mul_assoc]

/-- Squared ratio p_{A-t}(z)²/p_A(z)², before integrating in the lag. -/
theorem variance_ratio {A t : ℝ} (hA : A ≤ 4) (ht : 0 < t) (hB : 2 ≤ A-2*t)
    (z : ℝ) :
    heatKernel (A-t) z ^ 2 ≤
      2 * exp (-(t * z^2) / 16) * heatKernel A z ^ 2 := by
  have ha : 0 < A := by linarith
  have hc : 0 < A-t := by linarith
  have hn : (2 * π * (A-t))⁻¹ ≤ 2 * (2 * π * A)⁻¹ := by
    rw [← one_div, ← one_div, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ A-2*t by linarith)]
  have hd : A * (A-t) ≤ 16 := by
    exact (mul_le_mul hA (show A-t ≤ 4 by linarith) hc.le (by norm_num : (0:ℝ) ≤ 4)).trans
      (by norm_num)
  have he : -(z^2)/(A-t) ≤ -(t*z^2)/16 + -(z^2)/A := by
    have e : -(z^2)/(A-t) = -(t*z^2)/(A*(A-t)) + -(z^2)/A := by
      field_simp
      ring
    rw [e]
    simp only [neg_div]
    exact add_le_add_left (neg_le_neg (div_le_div_of_nonneg_left (by positivity)
      (by positivity) hd)) _
  rw [kernel_square hc, kernel_square ha]
  calc
    _ ≤ (2 * (2 * π * A)⁻¹) * exp (-(t*z^2)/16 + -(z^2)/A) :=
      mul_le_mul hn (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

private theorem zero_ratio {B t : ℝ} (hB : 2 ≤ B) (ht : 0 < t) (ht' : t ≤ 1) :
    heatKernel (2*B) 0 ≤ 2 * heatKernel (2*(B+t)) 0 := by
  have hb : 0 < B := by linarith
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (heatKernel_nonneg _ _))
  rw [mul_pow, kernel_square (by positivity : 0 < 2*B),
    kernel_square (by positivity : 0 < 2*(B+t))]
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [← one_div, ← one_div, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 3*B-t by linarith)]

theorem slice_bound {v r : ℝ} (hv : 0 ≤ v) (hvr : v < r) (hr : r ≤ 1) (z : ℝ) :
    Integrable (fun y => weightedKernel v z (r,y)^2) volume ∧
    (∫ y, weightedKernel v z (r,y)^2) ≤
      4 * weight (v,z)^2 * (heatKernel (2*(r-v)) 0 * exp (-((r-v)*z^2)/16)) := by
  let B := 4 - 2*r
  let A := 4 - 2*v
  let t := r-v
  have hb : 2 ≤ B := by unfold B; linarith
  have hp : 0 < B := by linarith
  have ht : 0 < t := sub_pos.mpr hvr
  have he : B+t = A-t := by unfold A B t; ring
  refine ⟨(slice_identity hp ht z).1, ?_⟩
  change (∫ y, (heatKernel B y * heatKernel t (y - z))^2) ≤
    4 * heatKernel A z ^ 2 * (heatKernel (2*t) 0 * exp (-(t*z^2)/16))
  rw [(slice_identity hp ht z).2]
  have hr' := variance_ratio (A := A) (by unfold A; linarith) ht
    (by unfold A t; linarith) z
  calc
    _ ≤ heatKernel (2*t) 0 *
          ((2 * heatKernel (2*(B+t)) 0) * heatKernel ((B+t)/2) z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (zero_ratio hb ht (by unfold t; linarith)) (heatKernel_nonneg _ _))
        (heatKernel_nonneg _ _)
    _ = heatKernel (2*t) 0 * (2 * heatKernel (A-t) z ^ 2) := by
      rw [mul_assoc (2:ℝ), ← square_half_time (add_pos hp ht), he]
    _ ≤ heatKernel (2*t) 0 * (2 * (2 * exp (-(t*z^2)/16) * heatKernel A z ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' (by norm_num))
        (heatKernel_nonneg _ _)
    _ = _ := by ring

end Unified.Local20

#print axioms Unified.Local20.slice_bound
