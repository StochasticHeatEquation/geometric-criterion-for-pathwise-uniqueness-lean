module

public import SheTheorem.HeatKernel

/-! Spatial estimate for heat-translation. Compare Gaussian increments
to wider Gaussians at their two endpoints. -/
@[expose] public section
open MeasureTheory SheTheorem Real
noncomputable section
namespace Unified.Spatial

private theorem gauss {u v d : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hd : v - u ≤ d) :
    |exp (-(u ^ 2) / 2) - exp (-(v ^ 2) / 2)| ≤
      2 * min 1 d * exp (-(u ^ 2) / 4) := by
  have h₀ := sub_nonneg.mpr hv
  have h₁ := pow_le_pow_left₀ hu hv 2
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
  have fac : exp (-(u ^ 2) / 2) - exp (-(v ^ 2) / 2) =
      (1 - exp ((u ^ 2 - v ^ 2) / 2)) * exp (-(u ^ 2) / 2) := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    congr 2
    ring
  rw [fac, show -(u ^ 2) / 2 = -(u ^ 2) / 4 + -(u ^ 2) / 4 by ring,
    Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rcases le_total 1 d with h | h
  · rw [min_eq_left h]
    linarith [Real.exp_pos ((u^2 - v^2) / 2), Real.add_one_le_exp (u^2/4), sq_nonneg u]
  rw [min_eq_right h]
  calc
    _ ≤ (v ^ 2 - u ^ 2) / 2 := by linarith [Real.add_one_le_exp ((u^2 - v^2)/2)]
    _ = (v - u) * ((u + v)/2) := by ring
    _ ≤ d * (2 * exp (u ^ 2 / 4)) := by
      apply mul_le_mul hd _ (by linarith) (h₀.trans hd)
      nlinarith [Real.add_one_le_exp (u^2/4), sq_nonneg (u-1)]
    _ = _ := by ring

private theorem scaled (r x : ℝ) (hr : 0 < r) :
    heatKernel r x = (√(2 * π * r))⁻¹ * exp (-((|x| / √r) ^ 2) / 2) ∧
    heatKernel (2*r) x = (√(2 * π * r))⁻¹ / √2 * exp (-((|x| / √r) ^ 2) / 4) := by
  have h : √(2 * π * (2*r)) = √2 * √(2 * π * r) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  simp only [heatKernel, ite_eq_left hr, ite_eq_left (by positivity : 0 < 2*r),
    div_pow, sq_abs, Real.sq_sqrt hr.le, h]
  constructor
  · congr 2
    ring
  · rw [mul_inv_rev, div_eq_mul_inv]
    congr 2
    ring

private theorem ordered {r x z : ℝ} (hr : 0 < r) (h : |x| ≤ |z|) :
    |heatKernel r x - heatKernel r z| ≤
    2 * √2 * min 1 (|x-z| / √r) * heatKernel (2*r) x := by
  have h₀ : 0 < √r := Real.sqrt_pos.mpr hr
  have hd : |z| / √r - |x| / √r ≤ |x-z| / √r := by
    rw [← sub_div, abs_sub_comm x z]
    exact div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub z x) h₀.le
  have g := gauss (by positivity) (div_le_div_of_nonneg_right h h₀.le) hd
  rw [(scaled r x hr).1, (scaled r z hr).1, (scaled r x hr).2, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < (√(2*π*r))⁻¹)]
  apply (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (√(2*π*r))⁻¹)).trans_eq
  field_simp

def C (a : ℝ) := 2 * (2 * √2) ^ a * ((√(4 * π))⁻¹) ^ (a-1)

theorem C_pos (a : ℝ) : 0 < C a := by unfold C; positivity

private theorem max_power {r : ℝ} (hr : 0 < r) (a : ℝ) :
    heatKernel (2*r) 0 ^ (a-1) = ((√(4 * π))⁻¹) ^ (a-1) * r ^ (-(a-1)/2) := by
  rw [heatKernel, ite_eq_left (show 0 < 2*r by positivity),
    show 2*π*(2*r) = 4*π*r by ring, Real.sqrt_mul (by positivity)]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, exp_zero, mul_one]
  rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (Real.sqrt_nonneg r),
    Real.sqrt_eq_rpow r, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le,
    show -(1/2*(a-1)) = -(a-1)/2 by ring]

private theorem power {r x z : ℝ} (hr : 0 < r) (h : |x| ≤ |z|) {a : ℝ} (ha : 1 ≤ a) :
    |heatKernel r x - heatKernel r z| ^ a ≤
      (2 * √2 * min 1 (|x-z| / √r)) ^ a *
      heatKernel (2*r) 0 ^ (a-1) * (heatKernel (2*r) x + heatKernel (2*r) z) := by
  have ht : 0 < 2*r := by positivity
  have hx := heatKernel_nonneg (2*r) x
  have hz := heatKernel_nonneg (2*r) z
  have hmax := heatKernel_nonneg (2*r) 0
  apply (Real.rpow_le_rpow (abs_nonneg _) (ordered hr h) (by linarith : 0 ≤ a)).trans
  rw [Real.mul_rpow (by positivity) hx, mul_assoc _ (heatKernel (2*r) 0 ^ (a-1))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = heatKernel (2*r) x ^ (a-1) * heatKernel (2*r) x := by
      rw [← Real.rpow_add_one (heatKernel_pos ht x).ne', sub_add_cancel]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx (heatKernel_le_at_zero ht x) (sub_nonneg.mpr ha))
      (le_add_of_nonneg_right hz) hx (by positivity)

/-- The spatial translation bound with the explicit Gaussian constant.
The first conjunct ensures the real integral is never a default value. -/
theorem estimate {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) (x z : ℝ) :
    Integrable (fun y => |heatKernel r (x-y) - heatKernel r (z-y)| ^ a) ∧
    (∫ y, |heatKernel r (x-y) - heatKernel r (z-y)| ^ a) ≤
      C a * r ^ (-(a-1)/2) * (min 1 (|x-z| / √r)) ^ a := by
  let B := (2 * √2 * min 1 (|x-z| / √r)) ^ a * heatKernel (2*r) 0 ^ (a-1)
  let f := fun y => |heatKernel r (x-y) - heatKernel r (z-y)| ^ a
  let g := fun y => B * (heatKernel (2*r) (x-y) + heatKernel (2*r) (z-y))
  have bound (y : ℝ) : f y ≤ g y := by
    rcases le_total |x-y| |z-y| with h | h
    · simpa only [f, g, B, sub_sub_sub_cancel_right] using power hr h ha
    · rw [show f y = |heatKernel r (z-y) - heatKernel r (x-y)| ^ a by
        unfold f; rw [abs_sub_comm]]
      simpa only [g, B, sub_sub_sub_cancel_right, abs_sub_comm z x,
        add_comm (heatKernel (2*r) (z-y))] using power hr h ha
  have ht : 0 < 2*r := by positivity
  have hx := integrable_heatKernel_sub ht x
  have hz := integrable_heatKernel_sub ht z
  have hg : Integrable g := (hx.add hz).const_mul B
  have hc : Continuous f :=
    (((continuous_heatKernel hr).comp (continuous_const.sub continuous_id')).sub
      ((continuous_heatKernel hr).comp (continuous_const.sub continuous_id'))).abs.rpow_const
        (fun _ => Or.inr (by linarith))
  have hf : Integrable f := hg.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold f; positivity : 0 ≤ f y)]
    exact bound y)
  refine ⟨hf, (integral_mono hf hg bound).trans_eq ?_⟩
  unfold g
  rw [integral_const_mul, integral_add hx hz, integral_heatKernel_sub ht,
    integral_heatKernel_sub ht]
  unfold B C
  rw [max_power hr, Real.mul_rpow (by positivity) (by positivity)]
  ring

end Unified.Spatial
#print axioms Unified.Spatial.estimate
