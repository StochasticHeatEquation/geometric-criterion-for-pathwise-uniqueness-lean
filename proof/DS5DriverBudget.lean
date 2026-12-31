import DS5StopBudget
import DS5CutRows

/-! Obtain the required right limit from the original driver of the label.
    The jump integral is identified with the cadlag representative by
    indistinguishability, not by equality at each deterministic time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable SheTheorem
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Cut
set_option maxHeartbeats 2200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ}
    {p : Trial P F q H a K A h}

variable [F.IsComplete P] [F.IsRightContinuous]
    {D c C : ℝ} {hq : 2 < q} {hk : 0 < K} {hh : 0 < h}
    {me : MeasurableSet (p.success c C)}

theorem pair_right_of_rep (rep : ∀ᵐ w ∂P, ∃ g : ℝ≥0 → ℝ, IsCadlag g ∧
    ∀ r ∈ Icc p.t (2:ℝ≥0), p.X 2 r w = p.X 2 p.t w + (g r - g p.t)) :
    PairRight p := by
  filter_upwards [rep] with w hw
  obtain ⟨g,cg,hg⟩ := hw
  intro t ht
  rw [hg t ⟨ht.1,ht.2.le⟩]
  have lim : Tendsto g (𝓝[>] t) (𝓝 (g t)) := cg.isRightContinuous t
  refine (tendsto_const_nhds.add (lim.sub_const (g p.t))).congr' ?_
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds ht.2).filter_mono nhdsWithin_le_nhds]
    with r hr hu
  exact (hg r ⟨ht.1.trans (show t < r from hr).le,hu.le⟩).symm

theorem budget_of_stable {j : Stable.Index} {N : MarkedPRM j P F}
    (drive : FarPair.OnStable (p.label D hq hk hh me) N) : CutBudget p := by
  apply budget_of_right
  apply pair_right_of_rep
  obtain ⟨g,I,hi,_,he⟩ := FarPair.stableFinite _ drive 2 ⟨p.time,le_rfl⟩
  obtain ⟨V,hv,_,_,hc⟩ := (N.exists_compensated_iff hi.predictable).mpr hi.localCost
  filter_upwards [he,hi.unique hv] with w hw eq
  refine ⟨fun t => V t w,hc w,fun t ht => ?_⟩
  change p.X 2 t w = p.X 2 p.t w + (V t w - V p.t w)
  rw [← eq t,← eq p.t]
  exact hw t ht

theorem budget_of_walsh {W : WhiteNoise P F}
    (drive : FarPair.OnWalsh (p.label D hq hk hh me) W) : CutBudget p := by
  apply budget_of_right
  apply pair_right_of_rep
  obtain ⟨g,hg,hi,_,he⟩ := FarPair.walshFinite _ drive 2 ⟨p.time,le_rfl⟩
  filter_upwards [he] with w hw
  exact ⟨fun t => localIntegral W hg hi t w,((localIntegral_spec W hg hi).1.1 w).isCadlag,hw⟩

#print axioms pair_right_of_rep
#print axioms budget_of_stable
#print axioms budget_of_walsh
end DS5.Cut
