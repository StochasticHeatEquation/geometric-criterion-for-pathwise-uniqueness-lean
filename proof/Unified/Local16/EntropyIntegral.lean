import Unified.Local16.EntropyScalar

/-! A positive double integral recovers x log x minus its tangent at 1. -/
open MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace Unified.Local16

theorem inv_integrable {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun u => |x-u| * u⁻¹) (Ioo (min x 1) (max x 1)) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    refine (integrableOn_const (measure_Ioo_lt_top (μ := volume) (a := min (0:ℝ) 1)
      (b := max (0:ℝ) 1)).ne (C := (1:ℝ))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h : 0 < u := by simpa using hu.1
    simp [abs_of_pos h,h.ne']
  have hn : ∀ u ∈ uIcc x 1, id u ≠ 0 :=
    fun _ hu => ((lt_min h zero_lt_one).trans_le hu.1).ne'
  have hc : ContinuousOn (fun u => |x-u| * u⁻¹) (uIcc x 1) :=
    (continuous_const.sub continuous_id).abs.continuousOn.mul (continuousOn_id.inv₀ hn)
  exact (hc.integrableOn_compact isCompact_uIcc).mono_set Ioo_subset_Icc_self

theorem entropy_integral {x : ℝ} (hx : 0 ≤ x) :
    (∫⁻ c in Ioi (0:ℝ), ENNReal.ofReal (remainderTest x c / c^2)) =
      ENNReal.ofReal (entropy x) := by
  let S := Ioo (min x 1) (max x 1)
  let G := fun (c u : ℝ) => ENNReal.ofReal (|x-u| * exp (-(c*u)))
  have hm : Measurable (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have hpos (u : ℝ) (hu : u ∈ S) : 0 < u := (le_min hx zero_le_one).trans_lt hu.1
  calc
    _ = ∫⁻ c in Ioi (0:ℝ), ∫⁻ u in S, G c u := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
      have hi : IntegrableOn (fun u => |x-u| * exp (-(c*u))) S := by
        have h : Continuous (fun u => |x-u| * exp (-(c*u))) := by fun_prop
        exact (h.continuousOn.integrableOn_compact (isCompact_Icc
          (a := min x 1) (b := max x 1))).mono_set Ioo_subset_Icc_self
      rw [← exponential_remainder x hc,← oriented_integral x (fun u => exp (-(c*u)))]
      exact ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (exp_pos _).le)
    _ = ∫⁻ u in S, ENNReal.ofReal (|x-u| * u⁻¹) := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hp := neg_lt_zero.mpr (hpos u hu)
      have hi := (integrableOn_exp_mul_Ioi hp 0).const_mul |x-u|
      have he : ∀ c, G c u = ENNReal.ofReal (|x-u| * exp ((-u)*c)) :=
        fun c => by simp only [G,neg_mul,mul_comm u c]
      simp_rw [he]
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (exp_pos _).le),
        integral_const_mul,integral_exp_mul_Ioi hp]
      simp
    _ = _ := by
      have hn : 0 ≤ᵐ[volume.restrict S] (fun u => |x-u| * u⁻¹) :=
        (ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
          mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (hpos u hu).le)
      rw [← ofReal_integral_eq_lintegral_ofReal (inv_integrable hx) hn,
        oriented_integral x (fun u => u⁻¹),inv_remainder hx]

end Unified.Local16
