import Unified.ClockCutoff
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Clock

theorem measurable_mass : Measurable (fun μ : FiniteMeasure ℝ => (μ.mass : ℝ)) := by
  have h : Measurable (fun μ : FiniteMeasure ℝ => (μ : Measure ℝ)) := measurable_subtypeVal
  have hm := ((Measure.measurable_coe MeasurableSet.univ).comp h).ennreal_toReal
  simpa only [Function.comp_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using hm

theorem massStop_lt_iff {Y : Trajectory} (hy : IsCadlag Y) {T t : ℝ≥0} (ht : t ≤ T)
    (L : ℕ) : massStop Y T L < t ↔
      ∃ n, denseSeq ℝ≥0 n < t ∧ (L:ℝ) < (Y (denseSeq ℝ≥0 n)).mass := by
  rw [massStop, csInf_lt_iff (OrderBot.bddBelow _) ⟨T,Or.inl rfl⟩]
  constructor
  · rintro ⟨s, (rfl|hs), hst⟩
    · exact (ht.not_gt hst).elim
    have h : ∀ᶠ r in 𝓝[>] s, (L:ℝ) < (Y r).mass :=
      (((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp
        (hy.isRightContinuous s)).eventually (lt_mem_nhds hs)
    obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_min (show s < u from hu) hst))
    exact ⟨n,(lt_min_iff.mp hn.2).2,he ⟨hn.1,(lt_min_iff.mp hn.2).1⟩⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨_,Or.inr h,hn⟩

/-- The capped crossing used in the exponential identity is a stopping time
under the usual conditions, even for only almost surely càdlàg paths. -/
theorem massStop_isStoppingTime {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} (had : Adapted F X) (hx : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (T : ℝ≥0) (L : ℕ) : IsStoppingTime F
      (fun ω => (massStop (fun s => X s ω) T L : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  simp only [WithTop.coe_lt_coe]
  rcases lt_or_ge T t with ht|ht
  · have h (ω : Ω) := (massStop_le (fun s => X s ω) T L).trans_lt ht
    simp [h]
  have hm : MeasurableSet[F t] (⋃ n : ℕ, {ω | denseSeq ℝ≥0 n < t ∧
      (L:ℝ) < (X (denseSeq ℝ≥0 n) ω).mass}) := by
    apply MeasurableSet.iUnion
    intro n
    by_cases hn : denseSeq ℝ≥0 n < t
    · simp only [hn,true_and]
      exact F.mono hn.le _ (measurableSet_lt measurable_const
        (measurable_mass.comp (had (denseSeq ℝ≥0 n))))
    · simp [hn]
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm
  filter_upwards [hx] with ω hω
  simpa only [mem_ofPred_eq,mem_iUnion] using massStop_lt_iff hω ht L

end Unified.Clock
