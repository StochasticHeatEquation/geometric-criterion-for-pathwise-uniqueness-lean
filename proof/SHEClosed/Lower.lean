module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Prod

/-! Finite energy and local Hausdorff dimension, from dimension-lower.tex. -/

open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped ENNReal NNReal Topology

namespace SHEClosed

/-- Normalize a potential sublevel measure. The division estimate permits zero
diameter because the potential bound is finite. -/
private theorem potential_bound (ν : Measure ℝ) {s : ℝ} (hs : 0 < s)
    {M : ℝ≥0∞} (hM : M ≠ 0) (hfin : M ≠ ∞)
    {E : Set ℝ} (hE : MeasurableSet E)
    (hV : ∀ x ∈ E, (∫⁻ y, (edist x y ^ s)⁻¹ ∂ν) ≤ M) :
    M⁻¹ • ν.restrict E ≤ hausdorffMeasure s := by
  apply le_hausdorffMeasure s _ 1 zero_lt_one
  intro t _
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hE, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul (.inl hM) (.inl hfin)]
  rcases (t ∩ E).eq_empty_or_nonempty with ht | ⟨x, hxt, hxE⟩
  · simp [ht]
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inr hfin) (.inr hM)]
  calc
    ν (t ∩ E) / ediam t ^ s ≤ ν (closure t) / ediam t ^ s :=
      ENNReal.div_le_div_right (measure_mono (inter_subset_left.trans subset_closure)) _
    _ = ∫⁻ _ in closure t, (ediam t ^ s)⁻¹ ∂ν := by
      rw [setLIntegral_const, div_eq_mul_inv, mul_comm]
    _ ≤ ∫⁻ y in closure t, (edist x y ^ s)⁻¹ ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with y hy
      apply ENNReal.inv_le_inv.mpr
      apply ENNReal.rpow_le_rpow _ hs.le
      exact (edist_le_ediam_of_mem (subset_closure hxt) hy).trans_eq (ediam_closure t)
    _ ≤ _ := (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hV x hxE)

/-- Every open set meeting the support has dimension at least the energy
exponent on its intersection with the support. This includes all open intervals. -/
public theorem dimension_lower (B : Measure ℝ) [IsLocallyFiniteMeasure B] {s : ℝ} (hs : 0 < s)
    (energy : ∀ a b : ℝ,
      (∫⁻ x in Icc a b, ∫⁻ y in Icc a b, (edist x y ^ s)⁻¹ ∂B ∂B) < ∞)
    {I : Set ℝ} (hI : IsOpen I) (hit : (B.support ∩ I).Nonempty) :
    ENNReal.ofReal s ≤ dimH (B.support ∩ I) := by
  obtain ⟨x, hx, hxi⟩ := hit
  obtain ⟨a, b, _, hk, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds hxi)
  let ν := B.restrict (Icc a b)
  have hp : 0 < ν univ := by
    unfold ν
    rw [Measure.restrict_apply_univ]
    exact (Measure.mem_support_iff_forall x).mp hx _ hk
  let V := fun z : ℝ => ∫⁻ y, (edist z y ^ s)⁻¹ ∂ν
  have hV : Measurable V := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    exact (ENNReal.continuous_rpow_const.comp (continuous_fst.edist continuous_snd)).measurable.inv
  have hv : ∀ᵐ z ∂ν, V z < ∞ := ae_lt_top hV (energy a b).ne
  let d : ℝ≥0 := ⟨s, hs.le⟩
  rw [show ENNReal.ofReal s = ↑d by change ENNReal.ofReal (d : ℝ) = ↑d; simp]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hz
  change hausdorffMeasure s (B.support ∩ I) = 0 at hz
  have small (n : ℕ) : ∀ᵐ z ∂ν, z ∈ B.support ∩ I → ¬ V z ≤ (n : ℝ≥0∞) + 1 := by
    let M : ℝ≥0∞ := n + 1
    have hM : M ≠ 0 := by unfold M; positivity
    have hf : M ≠ ∞ := by simp [M]
    have hm : MeasurableSet {z | V z ≤ M} := measurableSet_le hV measurable_const
    have h := potential_bound ν hs hM hf hm (fun _ h => h) (B.support ∩ I)
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hm, hz] at h
    have hzero := (mul_eq_zero.mp (nonpos_iff_eq_zero.mp h)).resolve_left
      (ENNReal.inv_ne_zero.mpr hf)
    filter_upwards [ae_iff.mpr (show ν {z | ¬ z ∉ (B.support ∩ I) ∩ {z | V z ≤ M}} = 0 by
      simpa only [not_not, ofPred_mem_eq] using hzero)] with z h hz' hv'
    exact h ⟨hz', hv'⟩
  have hnull : ∀ᵐ z ∂ν, False := by
    have hsup : ∀ᵐ z ∂ν, z ∈ B.support := ae_restrict_le Measure.support_mem_ae
    filter_upwards [ae_all_iff.mpr small, hv, hsup, ae_restrict_mem measurableSet_Icc]
      with z hn htop hsupport hz'
    obtain ⟨n, hn'⟩ := ENNReal.exists_nat_gt htop.ne
    exact hn n ⟨hsupport, hsub hz'⟩ (hn'.le.trans le_self_add)
  exact hp.ne' (by simpa using ae_iff.mp hnull)

end SHEClosed
