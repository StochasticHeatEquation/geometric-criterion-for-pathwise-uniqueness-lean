import Unified.Theory09.RemoveCap
import Unified.Theory09.ProductLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Unified.Theory09.RightNode
import Unified.Theory09.LeftTime

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

def clockPrimitive (p : ℝ → ℝ) (t : ℝ) := ∫ x in Ioc 0 t, p x
def multiplier (p : ℝ → ℝ) (t : ℝ) := Real.exp (clockPrimitive p t)

variable {p : ℝ → ℝ} {l r K : ℝ}

theorem clockPrimitive_bound (hi : IntegrableOn p (Ioc 0 r))
    (hb : (∫ x in Ioc 0 r, |p x|) ≤ K) {t : ℝ} (ht : t ≤ r) : |clockPrimitive p t| ≤ K :=
  (abs_integral_le_integral_abs).trans ((setIntegral_mono_set hi.abs
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ hx => Ioc_subset_Ioc_right ht hx)).trans hb)

theorem clockPrimitive_cont (hi : ∀ t, IntegrableOn p (Ioc 0 t)) :
    Continuous (fun t : ℝ≥0 => clockPrimitive p t) := by
  rw [continuous_iff_continuousAt]
  intro t
  let r := (t:ℝ) + 1
  have hc : IntegrableOn p (Icc 0 r) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (hi r)
  have ht : (t:ℝ) < r := by unfold r; linarith
  have he : Tendsto NNReal.toReal (𝓝 t) (𝓝[Icc 0 r] (t:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.tendsto t,?_⟩
    filter_upwards [(NNReal.continuous_coe.tendsto t).eventually (gt_mem_nhds ht)] with x hx
    exact ⟨x.2,hx.le⟩
  exact (intervalIntegral.continuousOn_primitive hc _ ⟨t.2,ht.le⟩).tendsto.comp he

theorem signed_primitive (hr : 0 ≤ r) (hi : IntegrableOn p (Ioc 0 r)) :
    (∫ v in Ioc 0 r, multiplier p v * p v) = multiplier p r - 1 := by
  let H := fun v => ∫ x in (0:ℝ)..v, p x
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr hi
  have h0 : (0:ℝ) ∈ uIcc 0 r := by simp
  have hc : AbsolutelyContinuousOnInterval H 0 r :=
    hh.absolutelyContinuousOnInterval_intervalIntegral h0
  let C := ∫ x in Ioc 0 r, |p x|
  have hm : MapsTo H (uIcc 0 r) (Icc (-C) C) := by
    rw [uIcc_of_le hr]
    intro x hx
    unfold H
    rw [intervalIntegral.integral_of_le hx.1]
    exact abs_le.mp (clockPrimitive_bound hi le_rfl hx.2)
  obtain ⟨_,hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-C) C) isCompact_Icc
  have he := (hK.comp_absolutelyContinuousOnInterval hm hc).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hr] at he
  have h1 : H 0 = 0 := by simp [H]
  have h2 : H r = clockPrimitive p r := intervalIntegral.integral_of_le hr
  simp only [Function.comp_apply,h1,h2,Real.exp_zero] at he
  unfold multiplier
  rw [← he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hh.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioc]
    with x hx hx'
  have hd : HasDerivAt H (p x) x := hx (by
    rw [uIcc_of_le hr]; exact ⟨hx'.1.le,hx'.2⟩) 0 h0
  rw [clockPrimitive,← intervalIntegral.integral_of_le hx'.1.le]
  exact hd.exp.deriv.symm

end Unified.Theory09
