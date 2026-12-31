import Unified.Theory14.SourceAccepted

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open Unified.Theory14.Events
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source

variable {D : Finset ℤ} (L : Model D) (T : ℝ≥0)

theorem clock_mass : dt T univ = (T : ℝ≥0∞) := by
  rw [dt,Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.ofReal_coe_nnreal]

/-- Exact candidate intensity. A possible atom at z = ε is included.
This also covers b ≤ 0 and T = 0. -/
theorem candidate_mass (b : ℝ) :
    siteIntensity L T (Events.box b) =
      (T : ℝ≥0∞) * (L.κ (Ici L.ε) * ENNReal.ofReal b) := by
  have he : Events.box b = univ ×ˢ univ ×ˢ Ioc 0 b := by ext p; simp [Events.box]
  rw [he,siteIntensity,Measure.prod_prod,clock_mass,tail,Measure.prod_prod,K,
    Measure.restrict_apply_univ,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self,Real.volume_Ioc,sub_zero]

theorem candidate_law (i : ↥D) (b : ℝ) :
    (law D (fullIntensity L T)).map (windowCount (noise D) i.val (Events.box b)) =
      poissonMeasure ((T : ℝ≥0∞) * (L.κ (Ici L.ε) * ENNReal.ofReal b)).toNNReal := by
  have he : windowCount (positive (noise D)) i.val (Events.box b) =
      windowCount (noise D) i.val (Events.box b) := by
    funext ω
    have hs : Events.box b ⊆ positiveAxis := fun _ hp => ⟨mem_univ _,mem_univ _,hp.1⟩
    rw [windowCount,windowCount,positive,Measure.restrict_apply (box_meas b),
      inter_eq_self_of_subset_left hs]
  rw [← he,(restricted L T).law i (box_meas b) (box_fin L T b),candidate_mass]

theorem empty_product (ω : Space ∅) : noise ∅ = (fun _ _ => 0 : ℤ → Space ∅ → Measure Raw) ∧
    ∀ x : Space ∅, ω = x := by
  refine ⟨funext fun i => off_site i (by simp),?_⟩
  intro x
  funext i
  exact (Finset.notMem_empty _ i.property).elim

theorem zero_horizon :
    ∀ᵐ ω ∂law D (fullIntensity L 0), ∀ i : ℤ, noise D i ω = 0 := by
  have hz : fullIntensity L 0 univ = 0 := by
    rw [fullIntensity,← univ_prod_univ,Measure.prod_prod,clock_mass]
    simp
  have hi (i : ↥D) : ∀ᵐ ω ∂law D (fullIntensity L 0), noise D i.val ω univ = 0 := by
    have hm := (Measure.measurable_coe MeasurableSet.univ).comp (site_meas i)
    apply (mem_ae_iff_prob_eq_one (hm (measurableSet_singleton 0))).mpr
    rw [← Measure.map_apply hm (measurableSet_singleton 0)]
    simp only [Function.comp_def]
    rw [(axis L 0).poisson i _ MeasurableSet.univ (hz ▸ ENNReal.zero_ne_top),hz,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
    have he : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' {0} = {0} := by ext n; simp
    rw [he,poissonMeasure_singleton]
    simp
  filter_upwards [ae_all_iff.mpr hi] with ω h i
  by_cases hi : i ∈ D
  · exact Measure.measure_univ_eq_zero.mp (h ⟨i,hi⟩)
  · rw [off_site _ hi]

end Unified.Theory14.Source
