import Unified.Local19.Physical
import Unified.Local19.Tails

/-! Justify the decomposition into the two omitted tails, the 91 dyadic
intervals, and the 24 intervals of length 3/2 in cert-quadrature-proof. -/

noncomputable section
open Real MeasureTheory Finset

namespace Unified.Local19

variable {x β v : ℝ}

theorem integrand_integrable (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) (hv : v ∈ Set.Icc 0 1) (i : Fin 20) :
    IntegrableOn (integrand x β v i) (Set.Ioi 0) := by
  have hc : ContinuousOn (integrand x β v i) (Set.Ioi 0) := by
    have hd := (rectangle_bounds hx hβ).1
    let d := (2-β)*x
    let t := d+β-1
    let F := fun z => kernelC d t z * shiftC v i z
    have he : Set.EqOn (integrand x β v i) (fun s : ℝ => (F s).re) (Set.Ioi 0) := by
      intro s hs
      simp only [F, t, d, integrand, kernelC_real hd hs, shiftC_real,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    refine ContinuousOn.congr ?_ he
    intro s hs
    have hF : AnalyticAt ℂ F (s : ℂ) :=
      (kernelC_analytic hd (by simpa using (show 0 < s from hs) : 0 < (s : ℂ).re) t).mul
        (shiftC_analytic hv i (by simp [Real.pi_pos]))
    exact hF.differentiableAt.hasDerivAt.real_of_complex.continuousAt.continuousWithinAt
  rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  constructor
  · have hg : IntegrableOn (fun s : ℝ => 4/3 * s ^ (-1/3 : ℝ)) (Set.Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by norm_num : (-1 : ℝ) < -1/3)).1).const_mul _
    refine Integrable.mono' hg ((hc.mono (show Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 from fun _ hs => hs.1)).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [integrand, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (shifted_le_one hv i hs.1.le)).trans
      (kernel_near_zero hx hβ hs.1 hs.2)
  · refine Integrable.mono' (integrableOn_exp_neg_Ioi 1)
      ((hc.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 1 < s at hs
    rw [integrand, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (shifted_le_one hv i (by linarith))).trans
      (kernel_at_infinity hx hβ hs.le)

def remainderAt (f : ℝ → ℝ) (a : ℝ) := ∫ s in Set.Ioi a, f s

theorem remainder_sub {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    remainderAt f a - remainderAt f b = ∫ s in Set.Ioc a b, f s := by
  have hl : IntegrableOn f (Set.Ioc a b) := hf.mono_set (fun _ hs => ha.trans_lt hs.1)
  have hr := hf.mono_set (Set.Ioi_subset_Ioi (ha.trans hab))
  have hd : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ hs ht => (not_lt_of_ge hs.2) ht
  unfold remainderAt
  rw [← Set.Ioc_union_Ioi_eq_Ioi hab, setIntegral_union hd measurableSet_Ioi hl hr,
    add_sub_cancel_right]

/-- Small panels in increasing order, hence opposite to the exponents. -/
theorem telescoping_dyadic (P : ℝ → ℝ) :
    ∑ j, (P (smallLeft j) - P (2 * smallLeft j)) = P cutoff - P 1 := by
  have he (j : ℕ) : 2 * (1/2 : ℝ) ^ (j + 1) = (1/2 : ℝ) ^ j := by
    rw [pow_succ]; ring
  let F := fun j : ℕ => P ((1/2 : ℝ) ^ j)
  unfold smallLeft
  simp_rw [he]
  rw [Equiv.sum_comp Fin.revPerm (fun k : Fin 90 => F (k.val + 1) - F k.val),
    Fin.sum_univ_eq_sum_range (fun k => F (k+1) - F k), sum_range_sub]
  simp [F, cutoff]

namespace Rule19

theorem telescoping_last (P : ℝ → ℝ) :
    ∑ j, (P (lastLeft j) - P (lastLeft j + lastWidth j)) = P 1 - P 38 := by
  let F := fun k : ℕ => P (2 + k * (3/2 : ℝ))
  rw [Fin.sum_univ_succ]
  have he (k : Fin 24) : P (lastLeft k.succ) - P (lastLeft k.succ + lastWidth k.succ) =
      -(F (k.val+1) - F k.val) := by
    simp [lastLeft, lastWidth, F, add_mul, add_assoc]
  simp_rw [he]
  rw [sum_neg_distrib, Fin.sum_univ_eq_sum_range (fun k => F (k+1) - F k), sum_range_sub]
  norm_num [F, lastLeft, lastWidth]

end Rule19
end Unified.Local19
