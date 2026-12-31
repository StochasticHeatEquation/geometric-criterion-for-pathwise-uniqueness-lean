import DotStopRank
import Unified.ResolveUntiltFTC

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
set_option maxHeartbeats 1500000

theorem signed_exp {a b C : ℝ} (hab : a ≤ b) (hc : 0 ≤ C) {p : ℝ → ℝ}
    (hi : IntegrableOn p (Ioc a b)) (hb : ∫ v in Ioc a b, |p v| ≤ C) :
    (∫ v in Ioc a b, exp (∫ x in Ioc v b, p x) * p v) =
      exp (∫ v in Ioc a b, p v) - 1 := by
  let H := fun v => ∫ x in b..v, -p x
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi.neg
  have h0 : b ∈ uIcc a b := right_mem_uIcc
  have hh' : AbsolutelyContinuousOnInterval H a b :=
    hh.absolutelyContinuousOnInterval_intervalIntegral h0
  have heq (v : ℝ) (hv : v ≤ b) : H v = ∫ x in Ioc v b, p x := by
    rw [show H v = ∫ x in b..v, -p x from rfl, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le hv,integral_neg,neg_neg]
  have hr : MapsTo H (uIcc a b) (Icc (-C) C) := by
    rw [uIcc_of_le hab]
    intro v hv
    rw [heq v hv.2]
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact (setIntegral_mono_set hi.abs (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ (fun _ hx => Ioc_subset_Ioc_left hv.1 hx))).trans hb
  obtain ⟨_,hK⟩ := (contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-C) C) isCompact_Icc
  have he := (hK.comp_absolutelyContinuousOnInterval hr hh').integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab] at he
  have h1 : H b = 0 := by simp [H]
  simp only [Function.comp_apply,h1,heq a hab,exp_zero] at he
  rw [← neg_sub 1 (exp _),← he,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hh.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioc]
    with x hx hx'
  have hd : HasDerivAt H (-p x) x := hx (by
    rw [uIcc_of_le hab]; exact ⟨hx'.1.le,hx'.2⟩) b h0
  rw [show deriv (exp ∘ H) x = exp (H x) * -p x from hd.exp.deriv,heq _ hx'.2,mul_neg,neg_neg]

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
end
