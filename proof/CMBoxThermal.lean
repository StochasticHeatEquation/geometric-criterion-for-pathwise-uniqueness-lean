import CMWhiteCost
import DS5PhysicalMeans

/-! Equality of the closed normalized rectangle laws used by the
physical source and by the deterministic boxed moment estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open SHEUnified.Group11.Source (Z)
open DS5.Physical (embed embed_meas)

theorem area_equal : area = DS5.Box.area := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have ht : DS5.Box.tv.map NNReal.toReal = volume.restrict (Icc (1/4:ℝ) (1/2)) := by
    have hi : Icc (1/4:ℝ) (1/2) ⊆ Ici (0:ℝ) := fun _ h => le_trans (by norm_num : (0:ℝ) ≤ 1/4) h.1
    rw [DS5.Box.tv,DS5.Moments.timeBox,
      ← Measure.restrict_map measurable_coe_nnreal_real measurableSet_Icc,he.map_comap,
      NNReal.range_coe,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr hi]
  have hm := Measure.map_prod_map DS5.Box.tv DS5.Box.xv
    measurable_coe_nnreal_real (measurable_id (α:=ℝ))
  rw [Measure.map_id,ht] at hm
  have hp : DS5.Box.area.map embed = volume.restrict normalized := by
    rw [DS5.Box.area,embed,←hm,DS5.Box.xv,DS5.Moments.spaceBox,
      Measure.prod_restrict,normalized,Measure.volume_eq_prod,neg_div]
  rw [area,←hp,Measure.map_map stamp_meas embed_meas]
  have hi : stamp ∘ embed = id := by
    funext p
    simp [stamp, embed]
  rw [hi,Measure.map_id]

omit m in
theorem box_average (f : Ω × Z → ℝ) : average f = DS5.Box.mean f := by
  funext ω
  rw [average,boxLaw,integral_smul_measure,area_equal,smul_eq_mul,DS5.Box.mean]
  norm_num

theorem box_sections {f : Ω × Z → ℝ} (hf : Integrable f (P.prod DS5.Box.area)) :
    (∀ᵐ ω ∂P, Integrable (fun z => f (ω,z)) boxLaw) ∧ Integrable (average f) P := by
  rw [box_average,boxLaw,area_equal]
  exact ⟨hf.prod_right_ae.mono (fun _ h => h.smul_measure (by finiteness)),DS5.Box.mean_int hf⟩

end DotCM.Mix
#check @DotCM.Mix.area_equal
#print axioms DotCM.Mix.area_equal
#check @DotCM.Mix.box_average
#print axioms DotCM.Mix.box_average
#check @DotCM.Mix.box_sections
#print axioms DotCM.Mix.box_sections
