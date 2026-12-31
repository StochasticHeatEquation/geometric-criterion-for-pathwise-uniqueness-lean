import Unified.Local16.FractionRate

/-! A positive Laplace mixture for powers below one. The identity at zero
uses the empty interval, so no positivity under the original law is assumed. -/
open MeasureTheory Set Filter Real Unified.Stable
open scoped ENNReal
noncomputable section
namespace Unified.Local16

def fracWt (q c : ℝ) := ENNReal.ofReal (c^(-q) / c)

theorem fractional_primitive {x c q : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    (∫ u in Ioc (0:ℝ) x, c^(-q) * exp (-(c*u))) =
      c^(-q) / c * (1 - exp (-(c*x))) := by
  let f := fun u : ℝ => -(c^(-q)/c) * exp (-(c*u))
  have hd (u : ℝ) (_ : u ∈ uIcc 0 x) : HasDerivAt f (c^(-q) * exp (-(c*u))) u := by
    convert (((hasDerivAt_id' u).const_mul c).neg.exp.const_mul (-(c^(-q)/c))) using 1
    simp only [Pi.neg_apply]
    field_simp
  have hi : Continuous (fun u : ℝ => c^(-q) * exp (-(c*u))) := by fun_prop
  rw [← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  simp only [f,mul_zero,neg_zero,exp_zero]
  ring

theorem fraction_integral {q x : ℝ} (hq : 0 < q) (hq' : q < 1) (hx : 0 ≤ x) :
    (∫⁻ c in Ioi (0:ℝ), fracWt q c * ENNReal.ofReal (1 - exp (-(c*x)))) =
      ENNReal.ofReal (fracNorm q) * ENNReal.ofReal (x^q) := by
  let G := fun (c u : ℝ) => ENNReal.ofReal (c^(-q) * exp (-(c*u)))
  have hm : Measurable (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have h₁ := sub_pos.mpr hq'
  have h₂ := Gamma_pos_of_pos h₁
  have h₃ : -1 < q-1 := by linarith
  calc
    _ = ∫⁻ c in Ioi (0:ℝ), ∫⁻ u in Ioc (0:ℝ) x, G c u := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
      have hc' : 0 < c := hc
      have hi : Continuous (fun u : ℝ => c^(-q) * exp (-(c*u))) := by fun_prop
      unfold fracWt
      rw [← ENNReal.ofReal_mul (by positivity),← fractional_primitive hx hc']
      exact ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (hi.intervalIntegrable _ _))
        (ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg hc'.le _) (exp_pos _).le)
    _ = ∫⁻ u in Ioc (0:ℝ) x, ENNReal.ofReal (Gamma (1-q) * u^(q-1)) := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      simpa only [G,show 1-q-1 = -q by ring,show -(1-q) = q-1 by ring]
        using gamma_mix h₁ hu.1
    _ = _ := by
      have hi : IntegrableOn (fun u : ℝ => Gamma (1-q) * u^(q-1)) (Ioc 0 x) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
          (intervalIntegral.intervalIntegrable_rpow' h₃)).const_mul _
      have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] (fun u : ℝ => Gamma (1-q) * u^(q-1)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact mul_nonneg h₂.le (Real.rpow_nonneg hu.1.le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,
        ← intervalIntegral.integral_of_le hx,integral_rpow (.inl h₃),sub_add_cancel,
        Real.zero_rpow hq.ne',← ENNReal.ofReal_mul (fracNorm_pos hq hq').le]
      unfold fracNorm
      congr 1
      ring

end Unified.Local16
