import Unified.Theory09.RemoveCap

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

theorem left_ae_scalar {Y Z : ℝ → ℝ}
    (h : ∀ t, 0 < t → Tendsto Y (𝓝[<] t) (𝓝 (Z t))) :
    ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → Y t = Z t := by
  have ha (s : Set ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ s → 𝓝[s ∩ Iio t] t ≠ ⊥ := by
    filter_upwards [(countable_setOfPred_isolated_left_within (s := s)).ae_notMem
      (volume : Measure ℝ)] with t ht hs he
    exact ht ⟨hs,he⟩
  filter_upwards [ae_all_iff.mpr fun q : ℚ => ha {s | Y s < q},
    ae_all_iff.mpr fun q : ℚ => ha {s | (q:ℝ) < Y s}] with t hlo hhi ht
  rcases lt_trichotomy (Y t) (Z t) with hlt|he|hgt
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
    apply False.elim
    apply hlo q hq
    apply empty_mem_iff_bot.mp
    have hv := (h t ht).eventually (lt_mem_nhds hq')
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_mono t inter_subset_right hv] with s hs hs'
    exact (not_lt_of_ge hs'.le hs.1).elim
  · exact he
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hgt
    apply False.elim
    apply hhi q hq'
    apply empty_mem_iff_bot.mp
    have hv := (h t ht).eventually (gt_mem_nhds hq)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_mono t inter_subset_right hv] with s hs hs'
    exact (not_lt_of_ge hs'.le hs.1).elim

theorem left_ae_pair {Y : Clock.Trajectory} (hy : IsCadlag Y) {f : ℝ → ℝ}
    (hf : Gaussian.IsTest f) :
    ∀ᵐ t ∂(volume : Measure ℝ), 0 < t →
      Gaussian.pair (Y t.toNNReal) f = Gaussian.pair (Function.leftLim Y t.toNNReal) f := by
  apply left_ae_scalar
  intro t ht
  have hu : Tendsto Real.toNNReal (𝓝[<] t) (𝓝[<] t.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (Real.toNNReal_lt_toNNReal_iff ht).mpr hs
  exact ((pair_cont hf).tendsto _).comp ((hy.tendsto_nhdsLT_leftLim _).comp hu)

end Unified.Theory09
