import Unified.AbsorbedSpectral.Compact
import Unified.AbsorbedSpectral.Change

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical

theorem cut_tight {Q : ℕ → ProbabilityMeasure Slice} {R : ProbabilityMeasure Slice}
    (lim : Tendsto Q atTop (𝓝 R)) {τ : ℝ≥0∞} (hτ : 0 < τ) :
    ∃ K : Set Slice, IsCompact K ∧ ∀ n, (Q n : Measure Slice) Kᶜ ≤ τ := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Slice
  have hc : IsCompact (closure (range Q)) :=
    lim.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) lim.isCompact_insert_range.isClosed)
  -- The closure is a closed subset of the compact set containing the limit.
  have ht := isTightMeasureSet_of_isCompact_closure hc
  obtain ⟨K,hK,hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht τ hτ
  exact ⟨K,hK,fun n => hb _ ⟨Q n,mem_range_self n,rfl⟩⟩

theorem cut_compact_profiles {K : Set Slice} (hk : IsCompact K) :
    ∃ A : Set Profile, IsCompact A ∧
      (∀ z ∈ K, z.1.1 ∈ A ∧ z.1.2 ∈ A) := by
  let A := (fun z : Slice => z.1.1) '' K ∪ (fun z : Slice => z.1.2) '' K
  exact ⟨A,(hk.image (continuous_fst.comp continuous_fst)).union
    (hk.image (continuous_snd.comp continuous_fst)),fun z hz =>
      ⟨Or.inl (mem_image_of_mem _ hz),Or.inr (mem_image_of_mem _ hz)⟩⟩

theorem cut_compact_weights {K : Set Slice} (hk : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, z.2.1 ≤ M ∧ z.2.2 ≤ M := by
  obtain ⟨M,hM⟩ := (hk.image ((continuous_fst.comp continuous_snd).max
    (continuous_snd.comp continuous_snd))).bddAbove
  refine ⟨max M 0,le_max_right _ _,fun z hz => ?_⟩
  have h : max z.2.1 z.2.2 ≤ max M 0 := (hM (mem_image_of_mem _ hz)).trans (le_max_left M 0)
  exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.cut_tight
#print axioms Unified.AbsorbedSpectral.cut_compact_profiles
#print axioms Unified.AbsorbedSpectral.cut_compact_weights
