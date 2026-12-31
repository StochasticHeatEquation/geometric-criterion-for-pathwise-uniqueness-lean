import Group07.Closure

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.Group07

def directBound (R m K S : ℝ≥0∞) (p q : ℝ) (tail start e : ℝ≥0∞) :=
  R*start + e*m + (2*((4*R^2)*(tail^p*K^q) + (4*e^2)*(S^p*K^q)))^(1/2:ℝ)

theorem directBound_zero {R m K S : ℝ≥0∞} {p q : ℝ}
    (hr : R ≠ ∞) (hm : m ≠ ∞) (hk : K ≠ ∞) (hs : S ≠ ∞)
    (hp : 0 < p) (hq : 0 ≤ q) {tail start e : ℝ → ℝ≥0∞}
    (ht : Tendsto tail atTop (𝓝 0)) (hi : Tendsto start atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun r => directBound R m K S p q (tail r) (start r) (e r)) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a:=R) hi (.inr hr)
  have h2 := ENNReal.Tendsto.mul_const (b:=m) he (.inr hm)
  have h3 := (ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp ht
  have h4 := ENNReal.Tendsto.mul_const h3 (b:=K^q) (.inr (ENNReal.rpow_ne_top_of_nonneg hq hk))
  have h5 := ENNReal.Tendsto.const_mul (a:=4 * R^2) h4 (.inr (by finiteness))
  have hsq : Tendsto (fun r => e r ^ 2) atTop (𝓝 ((0:ℝ≥0∞) ^ 2)) := by
    simpa only [Function.comp_def,ENNReal.rpow_two] using
      (ENNReal.continuous_rpow_const (y:=(2:ℝ))).continuousAt.tendsto.comp he
  have h6 := ENNReal.Tendsto.const_mul (a:=4) hsq (.inr (by finiteness))
  have h7 := ENNReal.Tendsto.mul_const h6 (b:=S^p*K^q)
    (.inr (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hs)
      (ENNReal.rpow_ne_top_of_nonneg hq hk)))
  have h8 := ENNReal.Tendsto.const_mul (a:=2) (h5.add h7) (.inr (by finiteness))
  have h9 := (ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto.comp h8
  simpa [directBound,Function.comp_def,ENNReal.zero_rpow_of_pos hp,
    ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using (h1.add h2).add h9

theorem square_sum (x y : ℝ≥0∞) : (x+y)^2 ≤ 4*x^2 + 4*y^2 := by
  have dup (z : ℝ≥0∞) : (z+z)^2 = 4*z^2 := by
    rw [← two_mul,mul_pow]
    norm_num
  rcases le_total x y with h|h
  · exact (pow_le_pow_left (add_le_add h le_rfl) 2).trans ((dup y).le.trans le_add_self)
  · exact (pow_le_pow_left (add_le_add le_rfl h) 2).trans ((dup x).le.trans le_self_add)

theorem clock_square {M V B : ℝ≥0∞} {γ : ℝ}
    (h : B ≤ M^((2-2*γ)/2) * V^(2*(2*γ-1)/2)) :
    B^2 ≤ M^(2-2*γ) * (V^2)^(2*γ-1) := by
  refine (pow_le_pow_left h 2).trans_eq ?_
  rw [mul_pow,← ENNReal.rpow_mul_natCast,← ENNReal.rpow_mul_natCast,← ENNReal.rpow_natCast_mul]
  ring_nf

theorem direct_noise_bound {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : Measure Ω} [IsProbabilityMeasure P]
    {R m K S tail start e : ℝ≥0∞} {p q : ℝ}
    (hr : R ≠ ∞) (he : e ≠ ∞)
    {X : Ω → H} {A : H →L[ℝ] H} {d : H} {out all cost : Ω → ℝ≥0∞}
    (xm : AEStronglyMeasurable X P) (om : Measurable out)
    (init : ‖A d‖ₑ ≤ R*start + e*m)
    (noise : (∫⁻ ω, ‖A (X ω - d)‖ₑ^2 ∂P) ≤ 2 * (∫⁻ ω, cost ω ∂P))
    (split : ∀ ω, cost ω ^ (1/2:ℝ) ≤ R*out ω + e*all ω)
    (outside : (∫⁻ ω, out ω ^ 2 ∂P) ≤ tail^p*K^q)
    (whole : (∫⁻ ω, all ω ^ 2 ∂P) ≤ S^p*K^q) :
    (∫⁻ ω, ‖A (X ω)‖ₑ ∂P) ≤ directBound R m K S p q tail start e := by
  have b : (∫⁻ ω, cost ω ∂P) ≤ (4*R^2)*(tail^p*K^q) + (4*e^2)*(S^p*K^q) := by
    refine (lintegral_mono (g:=fun ω => (4*R^2)*(out ω ^ 2) + (4*e^2)*(all ω ^ 2)) ?_).trans ?_
    · intro ω
      have l := (pow_le_pow_left (split ω) 2).trans (square_sum _ _)
      rw [← ENNReal.rpow_mul_natCast,show (1/2:ℝ) * ↑(2:ℕ) = 1 by norm_num,
        ENNReal.rpow_one,mul_pow,mul_pow,← mul_assoc,← mul_assoc] at l
      exact l
    · rw [lintegral_add_left ((om.pow_const (2:ℕ)).const_mul _),
        lintegral_const_mul' _ _ (show 4*R^2 ≠ ∞ by finiteness),
        lintegral_const_mul' _ _ (show 4*e^2 ≠ ∞ by finiteness)]
      exact add_le_add (mul_le_mul_right outside _) (mul_le_mul_right whole _)
  refine (lintegral_mono (g:=fun ω => ‖A d‖ₑ + ‖A (X ω - d)‖ₑ) ?_).trans ?_
  · intro ω
    simpa only [map_sub,add_sub_cancel] using eNorm_add_le (A d) (A (X ω - d))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  refine add_le_add init ?_
  have am : AEStronglyMeasurable (fun ω => A (X ω - d)) P := A.continuous.comp_aestronglyMeasurable (xm.sub (aestronglyMeasurable_const (b:=d)))
  rw [← eLpNorm_one_eq_lintegral_eNorm am]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) am,ENNReal.toReal_ofNat]
  simp only [Function.comp_apply,Pi.sub_apply,ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow (noise.trans (mul_le_mul_right b _)) (by norm_num)

end Unified.Group07

#check Unified.Group07.directBound_zero
#print axioms Unified.Group07.directBound_zero
#check Unified.Group07.square_sum
#print axioms Unified.Group07.square_sum
#check Unified.Group07.clock_square
#print axioms Unified.Group07.clock_square
#check Unified.Group07.direct_noise_bound
#print axioms Unified.Group07.direct_noise_bound
