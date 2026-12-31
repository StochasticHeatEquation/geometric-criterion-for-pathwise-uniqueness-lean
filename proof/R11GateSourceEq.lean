import R11GateScalarActual
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2
open OrderChain.StabilityB.Bridge
open DS5.Box DS5.Physical DS5.Moments
open DS5.Gauss (rect)
open scoped NNReal ENNReal
namespace DS5.L08Gate
set_option maxHeartbeats 1900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {G : Filtration ℝ≥0 m} {ξ γ : ℝ} {v : Paths.Field Ω}

theorem embed_box : area.map embed = (Clock.spaceTime 1).restrict rect.carrier := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have mt : tv.map NNReal.toReal = volume.restrict (Icc (1/4:ℝ) (1/2)) := by
    rw [tv,timeBox,← Measure.restrict_map measurable_coe_nnreal_real measurableSet_Icc,
      he.map_comap,NNReal.range_coe]
    exact Measure.restrict_restrict_of_subset fun t ht => le_trans (by norm_num) ht.1
  have hm := Measure.map_prod_map tv xv measurable_coe_nnreal_real (measurable_id (α:=ℝ))
  rw [Measure.map_id] at hm
  rw [area,embed,← hm,mt,xv,Measure.prod_restrict,Clock.spaceTime,NNReal.coe_one,
    Measure.restrict_prod_eq_prod_univ]
  symm
  exact Measure.restrict_restrict_of_subset fun p hp =>
    ⟨⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) hp.1.1,le_trans hp.1.2 (by norm_num)⟩,mem_univ _⟩

theorem density_identification (hg : ScalarData P G 1 none (forcing ξ γ v)) (z : Ω) :
    byDensity 1 (forcing ξ γ v z) = DS5.Mass.white ξ γ v z := by
  let d := fun p => ENNReal.ofReal (forcing ξ γ v z p)
  have md : Measurable d := (hg.joint.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  ext E he
  let U := (place ⁻¹' E).indicator d
  have mh : Measurable U := md.indicator (place_meas he)
  have hu : rect.carrier.indicator U = U := by
    funext p
    by_cases hp : p ∈ rect.carrier
    · exact indicator_of_mem hp _
    simp only [indicator_of_notMem hp]
    by_cases h : p ∈ place ⁻¹' E <;> simp [U,h,d,forcing,hp]
  rw [byDensity,Measure.map_apply place_meas he,withDensity_apply _ (place_meas he),
    ← lintegral_indicator (place_meas he),DS5.Mass.white,withDensity_apply _ he,
    ← lintegral_indicator he]
  change (∫⁻ p, U p ∂Clock.spaceTime 1) = _
  rw [← hu,lintegral_indicator rect.measurable,← embed_box,lintegral_map mh embed_meas]
  apply lintegral_congr_ae
  filter_upwards [DS5.Mass.inside] with p hp
  have ep : place (embed p) = p := by simp [place,embed]
  have mp : embed p ∈ rect.carrier := hp
  by_cases h : p ∈ E
  · have mem : embed p ∈ place ⁻¹' E := by simpa only [mem_preimage,ep] using h
    rw [show U (embed p) = d (embed p) from indicator_of_mem mem _,indicator_of_mem h]
    change ENNReal.ofReal (forcing ξ γ v z (embed p)) = _
    rw [forcing,indicator_of_mem mp,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (show (0:ℝ≥0∞) ≤ _ from bot_le)]
    change ENNReal.ofReal (DS5.Mass.density ξ γ v (z,place (embed p))) = _
    rw [ep]
  have no : embed p ∉ place ⁻¹' E := by simpa only [mem_preimage,ep] using h
  rw [show U (embed p) = 0 from indicator_of_notMem no _,indicator_of_notMem h]

theorem actual_source [IsProbabilityMeasure P] [G.IsComplete P] [G.IsRightContinuous] (hg : ScalarData P G 1 none (forcing ξ γ v)) :
    ∀ᵐ z ∂P, (asSource 1 (forcing ξ γ v) (zeroAtoms G) z).toMeasure =
      DS5.Mass.white ξ γ v z := by
  filter_upwards [asSource_eq hg (zeroAtoms G)] with z hz
  rw [hz,combined,Fin.sum_univ_zero,add_zero]
  exact density_identification hg z

#print axioms embed_box
#print axioms density_identification
#print axioms actual_source
end DS5.L08Gate
