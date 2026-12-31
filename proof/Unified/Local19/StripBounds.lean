import Unified.Local19.Strip

/-! Explicit complex discs in cert-quadrature-proof, 25b7dffd.
The radius 33/20 is used only for the shifted basis. -/

noncomputable section
open Real Metric

namespace Unified.Local19

private theorem cos_twice {u c : ℝ} (hc : 0 ≤ c) (h : c ≤ cos u) :
    2 * c ^ 2 - 1 ≤ cos (2 * u) := by
  rw [cos_two_mul]
  linarith [pow_le_pow_left₀ hc h 2]

theorem cos_shift_lower : 0.677 ≤ cos (1.65 / 2) := by
  rw [show (1.65 : ℝ) / 2 = 2 * (2 * (33 / 160)) by norm_num]
  have h := cos_twice (by norm_num : (0 : ℝ) ≤ 1 - (33 / 160) ^ 2 / 2)
    (one_sub_sq_div_two_le_cos (x := 33 / 160))
  exact le_trans (by norm_num) (cos_twice (by norm_num) h)

theorem exp_shift_upper : exp (-6 * (-1.65)) ≤ (2.719 : ℝ) ^ 10 := by
  calc
    _ ≤ exp (10 * 1) := exp_le_exp.mpr (by norm_num)
    _ = exp 1 ^ 10 := exp_ofNat_mul 10 1
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _

variable {v : ℝ}

theorem shift_disc {s : Set ℝ} {b L A : ℝ} (hv : v ∈ Set.Icc 0 1) (i : Fin 20)
    (hb : b < π) (hl : ∀ x ∈ s, L ≤ x - b)
    (ha : 1 / cos (b / 2) ^ 25 * max 1 (exp (-6 * L)) ≤ A) :
    DiscBound s (shifted v i) b A := by
  intro x hx
  have him (z : ℂ) (hz : z ∈ ball (x : ℂ) b) : |z.im| < b := by
    simpa using (Complex.abs_im_le_norm (z - x)).trans_lt (mem_ball_iff_norm.mp hz)
  refine ⟨shiftC v i, fun z hz => shiftC_analytic hv i ((him z hz).trans hb),
    ?_, fun y _ _ => shiftC_real v i y⟩
  intro z hz
  have hr : |z.re - x| < b := by
    simpa using (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.mp hz)
  have hc : 0 < cos (b / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (z.re - x), pi_pos], by linarith⟩
  refine (shiftC_strip hv i hb (him z hz).le).trans (le_trans ?_ ha)
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
    (exp_le_exp.mpr (by linarith [(abs_lt.mp hr).1, hl x hx]))) (by positivity)

theorem shift_unit_disc (hv : v ∈ Set.Icc 0 1) (i : Fin 20) :
    DiscBound shiftedPanel.interval (shifted v i) 1.65 (4 * 10 ^ 8) := by
  refine shift_disc (L := -1.65) hv i (by linarith [pi_gt_three]) ?_ ?_
  · intro x hx
    change x ∈ Set.Icc (0 : ℝ) 1 at hx
    linarith [hx.1]
  · have hc := one_div_le_one_div_of_le (by norm_num : 0 < (0.677 : ℝ) ^ 25)
      (pow_le_pow_left₀ (by norm_num) cos_shift_lower 25)
    exact (mul_le_mul hc (max_le (by norm_num) exp_shift_upper)
      (by positivity) (by positivity)).trans (by norm_num)

theorem shift_dyadic_disc (hv : v ∈ Set.Icc 0 1) (i : Fin 20)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    DiscBound (Set.Icc a (2*a)) (shifted v i) (7*a/8) 16 := by
  refine shift_disc (L := 0) hv i (by linarith [pi_gt_three]) (fun x hx => by
    linarith [hx.1]) ?_
  have hc : 0.9 ≤ cos (7*a/8 / 2) :=
    le_trans (by norm_num) ((one_sub_sq_div_two_le_cos (x := 7/16)).trans
      (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_gt_three])
        (by linarith)))
  rw [mul_zero, exp_zero, max_self, mul_one]
  exact (one_div_le_one_div_of_le (by norm_num : 0 < (0.9 : ℝ) ^ 25)
    (pow_le_pow_left₀ (by norm_num) hc 25)).trans (by norm_num)

theorem shift_large_disc (hv : v ∈ Set.Icc 0 1) (i : Fin 20) {l : ℝ} (hl : 2 ≤ l) :
    DiscBound (Set.Icc l (l + 3/2)) (shifted v i) (7/5) 1000 := by
  refine shift_disc (L := 0) hv i (by linarith [pi_gt_three]) (fun x hx => by
    linarith [hx.1]) ?_
  have hc : 0.76 ≤ cos (7/5 / 2) := by
    rw [show (7 : ℝ)/5 / 2 = 2 * (7/20) by norm_num]
    exact le_trans (by norm_num) (cos_twice (by norm_num)
      (one_sub_sq_div_two_le_cos (x := 7/20)))
  rw [mul_zero, exp_zero, max_self, mul_one]
  exact (one_div_le_one_div_of_le (by norm_num : 0 < (0.76 : ℝ) ^ 25)
    (pow_le_pow_left₀ (by norm_num) hc 25)).trans (by norm_num)

theorem shift_unit_error (hv : v ∈ Set.Icc 0 1) (i : Fin 20)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    |shifted v i s - shiftedPanel.apply (shifted v i) s| ≤ 8 * 10 ^ 8 * (5 / 33) ^ 32 :=
  shifted_error (shift_unit_disc hv i) hs

end Unified.Local19
