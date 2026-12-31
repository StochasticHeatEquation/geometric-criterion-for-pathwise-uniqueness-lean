import Unified.Local20.BandNegative

/-! The predictable scalar test is dominated by the compact coefficient
times the unweighted L² solution. Only the mean of its norm is used. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
open scoped Unified.Conv

variable {B R c : ℝ}

theorem compact_mem {b : Field} (h : Measurable b)
    (hb : ∀ᵐ y ∂slab, 0 ≤ b y ∧ b y ≤ B)
    (hs : ∀ᵐ y ∂slab, R < |y.2| → b y = 0) : MemLp b 2 slab := by
  let S : Set Plane := univ ×ˢ Icc (-R) R
  have hm : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hv : slab S ≠ ∞ := by
    unfold S slab
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) measure_Icc_lt_top.ne
  refine (memLp_indicator_const 2 hm.nullMeasurableSet B (Or.inr hv)).of_le
    h.aestronglyMeasurable ?_
  filter_upwards [hb,hs] with y hy hys
  by_cases hh : |y.2| ≤ R
  · rw [indicator_of_mem (show y ∈ S from ⟨mem_univ _,abs_le.mp hh⟩),
      Real.norm_of_nonneg hy.1]
    exact hy.2.trans (le_abs_self _)
  · rw [hys (not_le.mp hh),norm_zero]
    exact norm_nonneg _

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b u g : Ω → Field}

theorem fee_pred (c : ℝ) (p : Tail.Pred F (readField g)) :
    Tail.Pred F (readField (fun ω => fee c (g ω))) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (p.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst)
  have hg : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => readField g p.1.1 p.1.2 p.2) := p
  exact ((mass_meas c).comp (ht.prodMk measurable_snd)).mul (hg.neg.max measurable_const)

omit m in
theorem scalar_clock (a : ℝ) {ω : Ω} (hm : Measurable (g ω)) :
    Tail.clock a 0 1 (readField g) ω ^ (1/a) = eLpNorm' (g ω) a slab := by
  rw [Tail.clock,NNReal.coe_zero,NNReal.coe_one,eLpNorm',slab_eq,
    lintegral_prod _ (hm.eNorm.pow_const a).aemeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [readField,Real.coe_toNNReal _ hs.1.le]

theorem fee_clock {a : Index} (hc : 0 ≤ c) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : Coefficient P B b) (hs : Supported P R b)
    (hu : ∀ᵐ ω ∂P, Measurable (u ω)) (hm : (∫⁻ ω, eLpNorm (u ω) 2 slab ∂P) < ∞) :
    (∫⁻ ω, Tail.clock a.val 0 1 (readField (fun w => fee c (linearInput b u w))) ω ^
      (1/a.val) ∂P) < ∞ := by
  obtain ⟨C,hC,hd⟩ := truncated_input a.property.1 a.property.2.le hB hR
  have h : ∀ᵐ ω ∂P, Tail.clock a.val 0 1
      (readField (fun w => fee c (linearInput b u w))) ω ^ (1/a.val) ≤
      C * eLpNorm (u ω) 2 slab := by
    filter_upwards [hb.meas,hb.bound,hs,hu] with ω h1 h2 h3 h4
    rw [scalar_clock (g := fun w => fee c (linearInput b u w)) (ω := ω) _ (fee_meas c (h1.mul h4))]
    refine (eLpNorm'_mono_ae (zero_lt_one.trans a.property.1).le
      (ae_of_all _ (fee_le hc (linearInput b u ω)))).trans ?_
    refine (hd (b ω) (u ω) (measurable_weight.smul h4).aestronglyMeasurable
      ((h2.and h3).mono fun _ h => ⟨(abs_of_nonneg h.1.1).trans_le h.1.2,h.2⟩)).trans ?_
    apply mul_le_mul_right
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) h4.aestronglyMeasurable]
    norm_num
    apply eLpNorm'_mono_ae (by norm_num)
    filter_upwards [slab_time_ae] with y hy
    change ‖weight y * u ω y‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_unit hy.2)
  refine (lintegral_mono_ae h).trans_lt ?_
  rw [lintegral_const_mul' _ _ hC.ne]
  exact ENNReal.mul_lt_top hC hm

end Unified.Local20.Band

#check Unified.Local20.Band.fee_clock
#print axioms Unified.Local20.Band.compact_mem
#print axioms Unified.Local20.Band.fee_pred
#print axioms Unified.Local20.Band.fee_clock
