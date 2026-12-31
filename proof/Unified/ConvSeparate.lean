import Unified.MildIdentities
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open MeasureTheory Set Filter Topology TopologicalSpace Metric
noncomputable section
namespace Unified.Conv

private abbrev Block (n : ℕ) :=
  ↥{g : C(ℝ × ℝ, ℝ) | ∀ p ∉ closedBall 0 (n : ℝ), g p = 0}

private instance (n : ℕ) : Nonempty (Block n) := ⟨⟨0, fun _ _ => rfl⟩⟩

private theorem cont_pair (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    Continuous fun g : Block n => ∫ p, g.val p * f p := by
  let K := closedBall (0 : ℝ × ℝ) (n : ℝ)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hi := hf.integrableOn_isCompact hc
  have h (g : Block n) : (∫ p, g.val p * f p) = ∫ p in K, g.val p * f p :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [g.property p hp, zero_mul]).symm
  simp_rw [h]
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (continuous_subtypeVal.tendsto g) K hc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn g.val.continuous.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun p => (B+1)*‖f p‖)
    (.of_forall fun k => k.val.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    ?_ (hi.norm.const_mul _) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with k hk
    filter_upwards [ae_restrict_mem hc.measurableSet] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by
      linarith [norm_sub_norm_le (k.val p) (g.val p), hB p hp, hk p hp,
        dist_comm (g.val p) (k.val p), dist_eq_norm (k.val p) (g.val p)]) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hc.measurableSet] with p hp
    exact (hu.tendsto_at hp).mul_const _

/-- A single event suffices even when each continuous test has its own null set. -/
theorem separate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f k : Ω → ℝ × ℝ → ℝ} (hf : ∀ᵐ ω ∂P, LocallyIntegrable (f ω) volume)
    (hk : ∀ᵐ ω ∂P, LocallyIntegrable (k ω) volume)
    (he : ∀ G : Mild.Source, ∀ᵐ ω ∂P, (∫ p, G.g p * f ω p) = ∫ p, G.g p * k ω p) :
    ∀ᵐ ω ∂P, f ω =ᵐ[volume] k ω := by
  have hh : ∀ᵐ ω ∂P, ∀ n i : ℕ, (∫ p, (denseSeq (Block n) i).val p * f ω p) =
      ∫ p, (denseSeq (Block n) i).val p * k ω p := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ?_
    let g := denseSeq (Block n) i
    exact he ⟨g.val, g.val.continuous, .intro (isCompact_closedBall _ _) g.property⟩
  filter_upwards [hf,hk,hh] with ω h1 h2 h3
  refine ae_eq_of_integral_contDiff_smul_eq h1 h2 fun g hg hs => ?_
  obtain ⟨K,hK,hz⟩ := exists_compact_iff_hasCompactSupport.mpr hs
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall 0).mp hK.isBounded
  obtain ⟨n,hn⟩ := exists_nat_gt r
  let x : Block n := ⟨⟨g,hg.continuous⟩, fun p hp => hz p fun h =>
    hp (closedBall_subset_closedBall hn.le (hr h))⟩
  exact congrFun ((denseRange_denseSeq (Block n)).equalizer (cont_pair n h1)
    (cont_pair n h2) (funext (h3 n))) x

end Unified.Conv
