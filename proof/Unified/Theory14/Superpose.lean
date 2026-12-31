import Unified.Theory14.SiteCovariance

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {L : Model D} {T : ℝ≥0}
  {N : ℤ → Ω → Measure Raw}

/-- Push each actual site measure into its own component of the disjoint union. -/
def superpose (D : Finset ℤ) (N : ℤ → Ω → Measure Raw) (ω : Ω) : Measure (Mark D) :=
  Measure.sum fun i : ↥D => (N i.val ω).map (Prod.mk i)

omit [MeasurableSpace Ω] in
theorem superpose_apply {B : Set (Mark D)} (mb : MeasurableSet B) (ω : Ω) :
    superpose D N ω B = taggedMass D N B ω := by
  rw [superpose,Measure.sum_apply _ mb,tsum_fintype]
  exact Finset.sum_congr rfl fun _ _ => Measure.map_apply measurable_prodMk_left mb

omit [MeasurableSpace Ω] in
theorem superpose_singleton (ω : Ω) (p : Mark D) :
    superpose D N ω {p} = N p.1.val ω {p.2} := by
  classical
  rw [superpose_apply (measurableSet_singleton p),taggedMass,Finset.sum_eq_single p.1]
  · have hs : sectionAt p.1 {p} = {p.2} := by
      ext q
      exact ⟨fun h => congrArg Prod.snd (show (p.1,q) = p from h),
        fun h => by rw [show q = p.2 from h]; exact rfl⟩
    rw [hs]
  · intro i _ hi
    have hs : sectionAt i {p} = ∅ := eq_empty_of_forall_notMem fun q h =>
      hi (congrArg Prod.fst (show (i,q) = p from h))
    rw [hs,measure_empty]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable (H : SitePRM P L T N)
include H

omit [IsProbabilityMeasure P] in
theorem SitePRM.meas_superpose : Measurable (superpose D N) := by
  apply Measure.measurable_of_measurable_coe
  intro B mb
  simp_rw [superpose_apply mb,taggedMass]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (Measure.measurable_coe (section_meas i mb)).comp (H.measurable i)

/-- On every finite window the measurable natural count simultaneously
represents the pushed measure and counts its distinct supporting points. -/
theorem SitePRM.superpose_count {B : Set (Mark D)} (mb : MeasurableSet B)
    (fb : intensity L T B ≠ ∞) :
    ∀ᵐ ω ∂P, superpose D N ω B = (total D N B ω : ℝ≥0∞) ∧
      superpose D N ω B = Measure.count (B ∩ {p | 1 ≤ superpose D N ω {p}}) := by
  filter_upwards [H.mass_version mb fb,H.support_version mb fb] with ω hm hs
  have he : {p | 1 ≤ superpose D N ω {p}} = points D N ω := by
    ext p
    simp only [mem_ofPred_eq,superpose_singleton,points]
  rw [he,superpose_apply mb,hm,hs]
  exact ⟨rfl,rfl⟩

end Unified.Theory14.Dual
