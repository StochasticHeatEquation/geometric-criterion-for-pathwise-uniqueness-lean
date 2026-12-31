import Unified.Theory12.HeatAbsorbedProfileCore
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12
namespace HAP

variable {g u : ℝ → ℝ} {s t r δ M ε γ : ℝ} {I : Set ℝ}

variable {n : ℕ}

theorem large_box (hI : IsCompact I) :
    ∃ n : ℕ, 4 ≤ (n:ℝ) ∧ ∀ x ∈ I, 2*|x| ≤ n := by
  obtain ⟨C,hC⟩ := hI.exists_bound_of_continuousOn (continuous_id (X:=ℝ)).continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (max 4 (2*C))
  refine ⟨n,(le_max_left _ _).trans hn.le,fun x hx => ?_⟩
  have hu : |x| ≤ C := hC x hx
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans
    ((le_max_right _ _).trans hn.le)

theorem ratio {x y : ℝ} (hs : 0 < s) (ht : s ≤ 1/2)
    (hy : 4 ≤ |y|) (hx : 2*|x| ≤ |y|) :
    heatKernel s (x-y) ≤ Real.sqrt 128 * Real.sqrt s * heatKernel 128 y := by
  have sub : |y| ≤ 2*|x-y| := by
    have a := abs_sub_le y x 0
    rw [sub_zero,sub_zero,abs_sub_comm y x] at a
    linarith
  have sq : y^2 ≤ 4*(x-y)^2 := by
    have e := pow_le_pow_left₀ (abs_nonneg _) sub 2
    rw [mul_pow,sq_abs,sq_abs] at e
    linarith
  have big : 16 ≤ y^2 := by nlinarith [sq_abs y]
  have ex : -((x-y)^2)/(2*s) ≤ -(y^2)/(2*128) + -(1/s) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg y)]
  have b : Real.exp (-(1/s)) ≤ s := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/s)) hs.le
    rw [add_mul,div_mul_cancel₀ _ hs.ne'] at a
    nlinarith
  rw [heatKernel,ite_eq_left hs,heatKernel,ite_eq_left (by norm_num : (0:ℝ)<128)]
  refine (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ex).trans
    ((Real.exp_add _ _).trans_le (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le)))
    (by positivity : 0 ≤ (Real.sqrt (2*Real.pi*s))⁻¹)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]
  field_simp
  nlinarith [Real.sq_sqrt hs.le]

theorem cut_tail (hg : Integrable g) (hp : 0 ≤ᵐ[volume] g) (hn : 4 ≤ (n:ℝ))
    (hs : 0 < s) (ht : s ≤ 1/2) {x : ℝ} (hx : 2*|x| ≤ n) :
    |heat s g x - heat s ((box n).indicator g) x| ≤
      Real.sqrt 128 * Real.sqrt s * mass128 g := by
  have m : MeasurableSet (box n) := measurableSet_Icc
  rw [heat_sub hg (hg.indicator m) hs.le]
  refine (heat_abs hs _ _).trans ?_
  rw [heat,ite_eq_right hs.ne',mass128,← integral_const_mul]
  refine integral_mono_ae (slice (hg.sub (hg.indicator m)).abs hs x)
    ((mass_int hg).const_mul _) ?_
  filter_upwards [hp] with y hy
  change 0 ≤ g y at hy
  simp only [Pi.sub_apply]
  by_cases e : y ∈ box n
  · rw [indicator_of_mem e,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (heatKernel_nonneg _ _) hy)
  have hu : (n:ℝ) ≤ |y| := le_of_not_ge fun h => e (abs_le.mp h)
  rw [indicator_of_notMem e,sub_zero,abs_of_nonneg hy,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ratio hs ht (hn.trans hu) (hx.trans hu)) hy

theorem in_box {x : ℝ} (hx : 2*|x| ≤ n) : x ∈ box n :=
  abs_le.mp (by linarith [abs_nonneg x])

theorem mass_pos (hp : 0 ≤ᵐ[volume] g) : 0 ≤ mass128 g :=
  integral_nonneg_of_ae (hp.mono fun _ h => mul_nonneg (heatKernel_nonneg _ _) h)

end HAP
end Unified.Theory12
