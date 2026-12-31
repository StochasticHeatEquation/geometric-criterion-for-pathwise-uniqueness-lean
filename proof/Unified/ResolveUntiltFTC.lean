import Unified.ResolveCharge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Unified.Resolve.Untilt

theorem exp_primitive {t : ℝ} (ht : 0 ≤ t) {p : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hi : IntegrableOn p (Ioc 0 t)) :
    (∫ v in Ioc 0 t, exp (∫ x in Ioc 0 v, p x) * p v) =
      exp (∫ v in Ioc 0 t, p v) - 1 := by
  let H := fun v => ∫ x in (0:ℝ)..v, p x
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi
  have h0 : (0:ℝ) ∈ uIcc 0 t := by simp
  have hc : AbsolutelyContinuousOnInterval H 0 t :=
    hh.absolutelyContinuousOnInterval_intervalIntegral h0
  have hr : MapsTo H (uIcc 0 t) (Icc 0 (H t)) := by
    rw [uIcc_of_le ht]
    intro x hx
    unfold H
    rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le ht]
    exact ⟨integral_nonneg hp,setIntegral_mono_set hi (ae_of_all _ hp)
      (ae_of_all _ fun _ ha => Ioc_subset_Ioc_right hx.2 ha)⟩
  obtain ⟨_,hK⟩ := (contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc 0 (H t)) isCompact_Icc
  have he := (hK.comp_absolutelyContinuousOnInterval hr hc).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at he
  have h1 : H 0 = 0 := by simp [H]
  have h2 : H t = ∫ x in Ioc 0 t, p x := intervalIntegral.integral_of_le ht
  simp only [Function.comp_apply,h1,h2,exp_zero] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hh.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioc]
    with x hx hx'
  have hd : HasDerivAt H (p x) x := hx (by
    rw [uIcc_of_le ht]; exact ⟨hx'.1.le,hx'.2⟩) 0 h0
  rw [← intervalIntegral.integral_of_le hx'.1.le]
  exact hd.exp.deriv.symm

end Unified.Resolve.Untilt
