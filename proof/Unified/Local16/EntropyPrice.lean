import Unified.Local16.EntropyIntegral
import Unified.Local16.LogCost
import Unified.ResolvePoissonBase

/-! Identify the entropy drift constant without separating divergent
linear terms in the Lévy integral. -/
open MeasureTheory Set Filter Real Unified.Stable Unified.Stable.Laplace
open scoped ENNReal
noncomputable section
namespace Unified.Local16

variable (a : Index)

def entropyPrice (x : ℝ) :=
  ∫⁻ c in Ioi (0:ℝ), ENNReal.ofReal (exp (-(c*x)) * c^a.val / c^2)

theorem entropyPrice_gamma {x : ℝ} (hx : 0 < x) :
    entropyPrice a x = ENNReal.ofReal ((1/x) ^ (a.val-1) * Gamma (a.val-1)) := by
  have ha := sub_pos.mpr a.property.1
  let g := fun c : ℝ => c^(a.val-1-1) * exp (-(x*c))
  have h : (∫ c in Ioi (0:ℝ), g c) = (1/x) ^ (a.val-1) * Gamma (a.val-1) :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx
  have hi : IntegrableOn g (Ioi (0:ℝ)) :=
    Integrable.of_integral_ne_zero (h.trans_ne
      (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hx) _) (Real.Gamma_pos_of_pos ha)).ne')
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hc) _) (exp_pos _).le
  rw [← h,ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  have hp : 0 < c := hc
  simp only [g,show a.val-1-1 = a.val-2 by ring,Real.rpow_sub hp,Real.rpow_two,mul_comm c x]
  congr 1
  ring

theorem entropyPrice_one : entropyPrice a 1 = ENNReal.ofReal (c₁ a) := by
  let G := fun (z c : ℝ) => ENNReal.ofReal (remainderTest (1+z) c / c^2)
  have hm : Measurable (Function.uncurry G) := by unfold G Function.uncurry remainderTest; fun_prop
  have h (z : ℝ) (hz : 0 < z) :
      (∫⁻ c in Ioi (0:ℝ), G z c) = ENNReal.ofReal (logDrift z) := by
    have heq : entropy (1+z) = logDrift z := by unfold entropy logDrift; ring
    rw [← heq]
    exact entropy_integral (by linarith)
  have hn : 0 ≤ᵐ[marks a] logDrift := (marks_pos a).mono fun _ hz => (logDrift_pos hz).le
  rw [c₁,ofReal_integral_eq_lintegral_ofReal (logDrift_integrable a) hn,
    ← lintegral_congr_ae ((marks_pos a).mono h),lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  have hp : 0 < c := hc
  have he (z : ℝ) : G z c =
      ENNReal.ofReal (exp (-c) / c^2) * ENNReal.ofReal (psi (c*z)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold G remainderTest psi
    rw [show -(c*(1+z)) = -c + -(c*z) by ring,Real.exp_add]
    congr 1
    ring
  obtain ⟨hi,hi'⟩ := laplace_compensator a hp.le
  have hi₁ : Integrable (fun z => psi (c*z)) (marks a) := hi
  have hi₂ : (∫ z, psi (c*z) ∂marks a) = c^a.val := hi'
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi₁ (ae_of_all _ fun _ => psi_nonneg _),
    hi₂,← ENNReal.ofReal_mul (by positivity),mul_one]
  congr 1
  ring

theorem entropy_constant : c₁ a = Gamma (a.val-1) := by
  have h := (entropyPrice_one a).symm.trans (entropyPrice_gamma a zero_lt_one)
  rw [div_one,Real.one_rpow,one_mul] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (log_constants a).1.le
    (Real.Gamma_pos_of_pos (sub_pos.mpr a.property.1)).le).mp h

theorem entropyPrice_pos {x : ℝ} (hx : 0 < x) :
    entropyPrice a x = ENNReal.ofReal (c₁ a * (x / x^a.val)) := by
  rw [entropyPrice_gamma a hx,entropy_constant,one_div,Real.inv_rpow hx.le,
    ← Real.rpow_neg hx.le,neg_sub,Real.rpow_sub hx,Real.rpow_one,mul_comm]

end Unified.Local16
