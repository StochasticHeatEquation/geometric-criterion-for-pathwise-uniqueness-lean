import Unified.DotTakeover.OrdinaryWindowGeometryLR

noncomputable section
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowLR
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) := SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

def relativeFamily (r : ℝ) (M : ℝ≥0) : Set (ℝ × FM) :=
  {p | p.1 ∈ Icc (-2:ℝ) 2 ∧ p.2.mass ≤ M ∧ p.2 (Icc (p.1-r) (p.1+r))ᶜ = 0}

/-- Keep the center-relative support in the compact limit family, not just a larger global box. -/
theorem relative_compact (r : ℝ) (M : ℝ≥0) : IsCompact (relativeFamily r M) := by
  let K := Icc (-2:ℝ) 2 ×ˢ {ν : FM | ν.mass ≤ M ∧ ν (Icc (-2-r) (2+r))ᶜ = 0}
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_setOfPred_finiteMeasure_le_of_isCompact M isCompact_Icc)
  have hsub : relativeFamily r M ⊆ K := by
    intro p hp
    refine ⟨hp.1,hp.2.1,?_⟩
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith [hp.1.1])
      (by linarith [hp.1.2]))) ((FiniteMeasure.null_iff_toMeasure_null _ _).mp hp.2.2)
  have hc : IsClosed (relativeFamily r M) := by
    apply isSeqClosed_iff_isClosed.mp
    intro z p hz hlim
    have hx : Tendsto (fun n => (z n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
    have hv : Tendsto (fun n => (z n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
    have hxmem : p.1 ∈ Icc (-2:ℝ) 2 := isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall fun n => (hz n).1)
    have enlarged (ε : ℝ) (hε : 0 < ε) : p.2.mass ≤ M ∧ p.2 (Icc (p.1-r-ε) (p.1+r+ε))ᶜ = 0 := by
      have hk : IsClosed {ν : FM | ν.mass ≤ M ∧ ν (Icc (p.1-r-ε) (p.1+r+ε))ᶜ = 0} :=
        (isCompact_setOfPred_finiteMeasure_le_of_isCompact M isCompact_Icc).isClosed
      apply hk.mem_of_tendsto hv
      filter_upwards [hx.eventually (lt_mem_nhds (show p.1-ε < p.1 by linarith)),
        hx.eventually (gt_mem_nhds (show p.1 < p.1+ε by linarith))] with n h1 h2
      refine ⟨(hz n).2.1,?_⟩
      apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
      exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) (by linarith)))
        ((FiniteMeasure.null_iff_toMeasure_null _ _).mp (hz n).2.2)
    refine ⟨hxmem,(enlarged 1 zero_lt_one).1,?_⟩
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    have he : (Icc (p.1-r) (p.1+r))ᶜ = ⋃ n : ℕ, (Icc (p.1-r-1/(n+1)) (p.1+r+1/(n+1)))ᶜ := by
      ext y
      constructor
      · intro h
        rcases not_and_or.mp (show ¬(p.1-r ≤ y ∧ y ≤ p.1+r) from h) with h|h
        · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge h))
          exact mem_iUnion.mpr ⟨n,fun e => by linarith [e.1]⟩
        · obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge h))
          exact mem_iUnion.mpr ⟨n,fun e => by linarith [e.2]⟩
      · intro h e
        obtain ⟨n,hn⟩ := mem_iUnion.mp h
        exact hn ⟨by linarith [e.1,show 0 ≤ (1:ℝ)/(n+1) by positivity],
          by linarith [e.2,show 0 ≤ (1:ℝ)/(n+1) by positivity]⟩
    rw [he,measure_iUnion_null_iff]
    intro n
    exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp (enlarged (1/(n+1)) (by positivity)).2
  exact hK.of_isClosed_subset hc hsub

theorem cut_relative {H R L B : ℝ} (hH : 0 < H) (hR : 1 ≤ R) (hL : 0 ≤ L) :
    ∃ M : ℝ≥0, IsCompact (relativeFamily (cutRadius H R L) M) ∧
      ∀ (μ : FM) (x : ℝ), x ∈ Icc (-2:ℝ) 2 → HeatStart.evolve μ H x ≤ B →
        (x,cut μ H R L x) ∈ relativeFamily (cutRadius H R L) M := by
  let M := (B/heatKernel H (cutRadius H R L)).toNNReal
  refine ⟨M,relative_compact _ _,fun μ x hx hB => ⟨hx,?_,?_⟩⟩
  · simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal (cut_mass μ hH hR hL hB)
  · apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    change (μ.toMeasure.restrict (Icc (x-cutRadius H R L) (x+cutRadius H R L)))
      (Icc (x-cutRadius H R L) (x+cutRadius H R L))ᶜ = 0
    rw [Measure.restrict_apply measurableSet_Icc.compl,compl_inter_self,measure_empty]

end Unified.DotTakeover.OrdinaryWindowLR
#print axioms Unified.DotTakeover.OrdinaryWindowLR.relative_compact
#print axioms Unified.DotTakeover.OrdinaryWindowLR.cut_relative
