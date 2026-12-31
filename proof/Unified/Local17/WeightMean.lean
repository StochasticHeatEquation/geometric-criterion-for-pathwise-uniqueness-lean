import Unified.Local17.HeatMargin

/-! A small relative first moment controls the weight at all the
required powers. No higher moment of the solution is needed. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem weight_mean {p : Measure State} {q u : ℝ} (mass : p univ ≤ 1)
    (i : Integrable Y p) (hq : 0 < q) (e : (∫ x, Y x ∂p) ≤ q)
    (hu : u ∈ Icc (1/8:ℝ) (3/8)) (m : ℕ) :
    (∫ x, weight Y Z u m x ∂p) ≤ 2 * q^u := by
  have : IsFiniteMeasure p := ⟨mass.trans_lt ENNReal.one_lt_top⟩
  have r : p.real univ ≤ 1 := by
    simpa only [Measure.real,ENNReal.toReal_one] using
      (ENNReal.toReal_mono ENNReal.one_ne_top mass)
  have a (x : State) : weight Y Z u m x ≤ q^u * (1 + Y x/q) := by
    have h := yp x
    exact ((weight_le yp zn u m x).trans
      (scaled_power hq h.le (show u ∈ Icc (0:ℝ) (1/2) from
        ⟨by linarith [hu.1],by linarith [hu.2]⟩))).trans
      (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
          (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity))
  have j : Integrable (fun x => q^u * (1 + Y x/q)) p :=
    ((integrable_const (1:ℝ)).add (i.div_const q)).const_mul _
  have iw : Integrable (weight Y Z u m) p := by
    refine j.mono' (measurable_weight my mz u m).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (weight_pos yp zn u m x).le]
    exact a x
  refine (integral_mono iw j a).trans ?_
  rw [integral_const_mul,integral_add (integrable_const _) (i.div_const q),integral_const,
    smul_eq_mul,mul_one,integral_div,mul_comm (2:ℝ)]
  have t : (∫ x, Y x ∂p) / q ≤ 1 := (div_le_iff₀ hq).mpr (by simpa using e)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem drift_of_mean {K : Law} {k b α L η : ℝ}
    (hb : 0 < b) (heat : ∀ μ, heatRead K b μ) (hl : 0 < L) (ha : 0 < α)
    (he : η ∈ Ioc (0:ℝ) 1) (small : 2*η ≤ α/(1+L)^12)
    (μ : State) (z : Z μ ≤ L)
    (e : b^(-k) * moment μ.val (1+127*b) ≤ η^8 * Y μ)
    (u : ℝ) (hu : u ∈ Icc (1/8:ℝ) (3/8)) (m : ℕ) (hm : m ≤ 12) :
    act (transition K k b) (weight Y Z u m) μ ≤ α * weight Y Z u m μ := by
  have y := yp μ
  have n := zn μ
  have ep := he.1
  obtain ⟨i,q⟩ := act_Y hb μ (heat μ.val) k
  have w := weight_mean (subprob (fun x => (heat x.val).1) k μ) i
    (mul_pos (pow_pos ep 8) y) (q.trans_le e) hu m
  rw [Real.mul_rpow (by positivity) y.le,← Real.rpow_natCast_mul ep.le,← mul_assoc] at w
  have up : η ^ ((↑(8:ℕ):ℝ) * u) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_ge ep he.2
      (by push_cast; linarith [hu.1] : (1:ℝ) ≤ ↑(8:ℕ)*u)).trans_eq (Real.rpow_one _)
  have den : (1+Z μ)^m ≤ (1+L)^12 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl z) m).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hl.le) hm)
  have f := (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 2)).trans small
  refine w.trans ((mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ Y μ ^ u)).trans ?_)
  unfold weight
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) den) ha.le

end Unified.Local17.Physical

#check Unified.Local17.Physical.weight_mean
#print axioms Unified.Local17.Physical.weight_mean
#check Unified.Local17.Physical.drift_of_mean
#print axioms Unified.Local17.Physical.drift_of_mean
