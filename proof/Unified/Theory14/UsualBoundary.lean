import Unified.Theory14.UsualMean

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source.Lift

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    [Q.IsComplete] {D : Finset ℤ} {Y : Ω → Space D} {L : Model D} {T : ℝ≥0}

/-- The future can include a fixed left endpoint, even after adjoining
null events to its sigma-field. The time here is deterministic. -/
theorem closed_future (hy : MeasurePreserving Y Q (law D (fullIntensity L T))) (t : ℝ≥0) :
    Indep (usual Q (recorded hy.measurable) t)
      (aug Q (MeasurableSpace.comap
        (fun ω => fun i : ↥D => (driver Y i.val ω).restrict {p | t ≤ p.1}) inferInstance)) Q := by
  have he : (fun ω => fun i : ↥D => (driver Y i.val ω).restrict {p | t ≤ p.1}) =ᵐ[Q]
      (fun ω => panel D (past t)ᶜ (Y ω)) := by
    filter_upwards [no_fixed hy t] with ω hw
    funext i
    have h : (driver Y i.val ω).restrict {p | t ≤ p.1} =
        (driver Y i.val ω).restrict (past t)ᶜ := by
      apply Measure.restrict_congr_set
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hw i)] with p hp
      change p.1 ≠ t at hp
      change t ≤ p.1 ↔ ¬ p.1 ≤ t
      exact ⟨fun a b => hp (le_antisymm b a),fun a => (lt_of_not_ge a).le⟩
    rw [h,driver,on_site i]
    rfl
  have hm := aug_meas (later_known Y t) he
  refine indep_of_indep_of_le (aug_indep (right_future hy t)) (le_aug Q _) ?_
  rintro s ⟨u,hu,hs⟩
  obtain ⟨v,hv,huv⟩ := hm.comap_le _ hu
  exact ⟨v,hv,hs.trans huv⟩

end Unified.Theory14.Source.Lift
