import Unified.Theory12.Exit

noncomputable section
open MeasureTheory Filter Real Topology
namespace Unified.Theory12

theorem orthogonal (j k : ℤ) :
    (∫ w in (-π)..π, cos (w*k - w*j)) = if k = j then 2*π else 0 := by
  by_cases he : k = j
  · subst k
    simp
    ring
  rw [ite_eq_right he]
  have hn : ((↑(k-j : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr he
  have eq (w : ℝ) : w*k - w*j = (↑(k-j : ℤ) : ℝ)*w := by push_cast; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_mul_left cos hn, integral_cos]
  simp only [mul_neg, sin_neg, sin_int_mul_pi, neg_zero, sub_zero, smul_zero]

theorem inversion_prob {a : ℝ} (ha : 0 ≤ a) (i j : ℤ) :
    (∫ w in (-π)..π, cos (w*i-w*j) * exp (a*(cos w-1))) =
      2*π * prob Set.univ a i j := by
  let F (k : ℤ) (w : ℝ) := prob Set.univ a i k * cos (w*k-w*j)
  let S := Set.Ioc (-π) π
  have hp : -π ≤ π := by linarith [pi_pos]
  have hi (k : ℤ) : IntegrableOn (F k) S := by
    exact (show Continuous (F k) by unfold F; fun_prop).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hs : Summable (fun k => ∫ w in S, ‖F k w‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      ?_ ((free_mass ha i).summable.mul_left (volume.real S))
    intro k
    have hc : IntegrableOn (fun _ : ℝ => prob Set.univ a i k) S :=
      integrableOn_const (by simp [S])
    refine (integral_mono (hi k).norm hc ?_).trans_eq ?_
    · intro w
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prob_nonneg ha _ _ _)]
      exact mul_le_of_le_one_right (prob_nonneg ha _ _ _) (abs_cos_le_one _)
    · rw [setIntegral_const, smul_eq_mul]
  have h (w : ℝ) : cos (w*i-w*j) * exp (a*(cos w-1)) = ∑' k, F k w :=
    (prob_cos ha i w (-(w*j))).tsum_eq.symm
  simp_rw [h]
  rw [intervalIntegral.integral_of_le hp, ← integral_tsum_of_summable_integral_norm hi hs,
    tsum_eq_single j]
  · change (∫ w in Set.Ioc (-π) π, prob Set.univ a i j * cos (w*j-w*j)) = _
    rw [← intervalIntegral.integral_of_le hp, intervalIntegral.integral_const_mul, orthogonal,
      ite_eq_left rfl, mul_comm]
  · intro k hk
    change (∫ w in Set.Ioc (-π) π, prob Set.univ a i k * cos (w*k-w*j)) = 0
    rw [← intervalIntegral.integral_of_le hp, intervalIntegral.integral_const_mul, orthogonal,
      ite_eq_right hk, mul_zero]

def band (l : ℝ) := Set.Ioc (-π/l) (π/l)

def integrand (l t z : ℝ) : ℝ → ℝ :=
  (band l).indicator (fun r => cos (r*z) * exp (-t * symbol l r))

theorem inversion {t l : ℝ} (ht : 0 ≤ t) (hl : 0 < l) (i j : ℤ) :
    kernel Set.univ l t i j =
      (∫ r, integrand l t (l*i-l*j) r) / (2*π) := by
  let g (w : ℝ) := cos (w*i-w*j) * exp (t/l^2 * (cos w-1))
  have eq : (fun r => cos (r*(l*i-l*j)) * exp (-t * symbol l r)) =
      (fun r => g (l*r)) := by
    funext r
    unfold g symbol
    rw [show r*(l*i-l*j) = l*r*i-l*r*j by ring,
      show -t*((1-cos (l*r))/l^2) = t/l^2*(cos (l*r)-1) by ring]
  have hp : -π/l ≤ π/l := div_le_div_of_nonneg_right (by linarith [pi_pos]) hl.le
  rw [integrand, band, integral_indicator measurableSet_Ioc, eq,
    ← intervalIntegral.integral_of_le hp, intervalIntegral.integral_comp_mul_left g hl.ne',
    mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne']
  unfold g kernel
  rw [inversion_prob (div_nonneg ht (sq_nonneg _)), smul_eq_mul]
  field_simp

theorem integrand_bound {t l : ℝ} (ht : 0 ≤ t) (hl : 0 < l) (z r : ℝ) :
    ‖integrand l t z r‖ ≤ exp (-(2*t/π^2)*r^2) := by
  by_cases hr : r ∈ band l
  · have hw : |l*r| ≤ π := by
      rw [abs_le, mul_comm]
      exact ⟨((div_lt_iff₀ hl).mp hr.1).le, (le_div_iff₀ hl).mp hr.2⟩
    rw [integrand, Set.indicator_of_mem hr, Real.norm_eq_abs, abs_mul,
      abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)).trans
      (gaussian_control ht hl hw)
  · rw [integrand, Set.indicator_of_notMem hr, norm_zero]
    exact (exp_pos _).le

theorem integrand_measurable (l t z : ℝ) : Measurable (integrand l t z) := by
  unfold integrand symbol band
  apply Measurable.indicator _ measurableSet_Ioc
  fun_prop

theorem uniform_estimate {t l : ℝ} (ht : 0 < t) (hl : 0 < l) (D : Set ℤ) (i j : ℤ) :
    kernel D l t i j ≤ √(π/(2*t/π^2))/(2*π) := by
  have h : kernel D l t i j ≤ kernel Set.univ l t i j :=
    div_le_div_of_nonneg_right (prob_le_free (div_nonneg ht.le (sq_nonneg _)) D i j) hl.le
  refine h.trans ?_
  rw [inversion ht.le hl, ← integral_gaussian]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hg := integrable_exp_neg_mul_sq (show 0 < 2*t/π^2 by positivity)
  have hb := integrand_bound ht.le hl (l*i-l*j)
  exact integral_mono (hg.mono' (integrand_measurable _ _ _).aestronglyMeasurable
    (ae_of_all _ hb)) hg (fun r => (le_abs_self _).trans (by simpa using hb r))

end Unified.Theory12
