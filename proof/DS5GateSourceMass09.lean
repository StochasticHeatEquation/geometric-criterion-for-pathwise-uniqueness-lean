import DS5GateEnergy09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16 Unified.Local16.Strong
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
open DotCM DotCM.Canon DotCM.Mix
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv Topology RealInnerProductSpace
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ ξ : ℝ} {u v : Paths.Field Ω}
    {X Y : Paths.Process Ω} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5.Box (area area_mass field_meas)
open DS5.Gauss (rect_mass)
open DS5.Moments (amp_bounds)
abbrev actualS (G : Filtration ℝ≥0 m) (ξ γ : ℝ) (v : Paths.Field Ω) :=
  asSource 1 (forcing ξ γ v) (zeroAtoms G)

theorem measuredS (hv : Paths.PredictableField G.predictable v)
    (hs : ScalarData P G 1 none (forcing ξ γ v)) :
    Measurable (fun z => (actualS G ξ γ v z).toMeasure) := by
  let V := DS5.Mass.white ξ γ v
  have hm : Measurable V := DS5.Mass.white_meas _ _ (field_meas hv)
  let U : Set Ω := {z | V z univ < ∞}
  have mu : MeasurableSet U :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
  suffices eq : (fun z => (actualS G ξ γ v z).toMeasure) = U.indicator V by
    rw [eq]
    exact hm.indicator mu
  funext z
  have eq : combined 1 (forcing ξ γ v z) (zeroAtoms G) z = V z := by
    rw [combined,Fin.sum_univ_zero,add_zero]
    exact density_identification hs z
  by_cases hf : IsFiniteMeasure (combined 1 (forcing ξ γ v z) (zeroAtoms G) z)
  ·   have h₁ : actualS G ξ γ v z = (⟨combined 1 (forcing ξ γ v z) (zeroAtoms G) z,hf⟩ :
          FiniteMeasure (ℝ≥0 × ℝ)) := by
        unfold actualS asSource
        exact dite_eq_left hf
      rw [h₁]
      have hf' : IsFiniteMeasure (V z) := eq ▸ hf
      rw [indicator_of_mem (show z ∈ U from hf'.measure_univ_lt_top)]
      exact eq
  · have h₂ : actualS G ξ γ v z = 0 := by
      unfold actualS asSource
      exact dite_eq_right hf
    rw [h₂]
    have hu : z ∉ U := by
      intro h
      apply hf
      rw [eq]
      exact ⟨h⟩
    rw [indicator_of_notMem hu]
    rfl

theorem positiveS (hs : ScalarData P G 1 none (forcing ξ γ v)) :
    ∀ᵐ z ∂P, ∀ᵐ q ∂(actualS G ξ γ v z).toMeasure, q.1 ∈ Ioc (0:ℝ≥0) 1 := by
  filter_upwards [actual_source hs] with z hz
  rw [actualS,hz]
  exact (white_carrier _ _ _ _).mono fun _ h => (inside_box h).1

theorem block_forcing (hp : 0 < ξ) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hs : ScalarData P G 1 none (forcing ξ γ (leftDensity X)))
    (z : Ω) {φ : ℝ → ℝ} (hφ : IsTest φ) {t : ℝ≥0} (ht : t ≤ 1)
    (hi : IntegrableOn (fun p : ℝ × ℝ =>
      DotCM.tested ξ γ X φ p.1.toNNReal z p.2 * unitCell rect p)
      (Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)) volume) :
    (∫ q, block 0 t φ q ∂DS5.Mass.white ξ γ (leftDensity X) z) =
      Real.sqrt 2 * (∫ s in Ioc (0:ℝ) (t:ℝ),
        ∫ y : ℝ, DotCM.tested ξ γ X φ s.toNNReal z y * unitCell rect (s,y)) := by
  let H := forcing ξ γ (leftDensity X) z
  have hm : Measurable H := hs.joint.comp (measurable_const.prodMk measurable_id)
  let B : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)
  let F := fun p : ℝ × ℝ => DotCM.tested ξ γ X φ p.1.toNNReal z p.2 * unitCell rect p
  have htF : Integrable F (Clock.spaceTime t) := by rwa [Conv.spaceTime_eq]
  have hB : MeasurableSet B := measurable_fst measurableSet_Ioc
  have eq : (Clock.spaceTime 1).restrict B = Clock.spaceTime t := by
    rw [Conv.spaceTime_eq,Conv.spaceTime_eq]
    exact Measure.restrict_restrict_of_subset
      (preimage_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)))
  rw [← density_identification hs z,byDensity,integral_map place_meas.aemeasurable
    (good_block 0 t hφ).1.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ p, B.indicator (fun y => Real.sqrt 2 * F y) p ∂Clock.spaceTime 1 := by
      apply integral_congr_ae
      filter_upwards [(unitCell_ae rect).filter_mono (ae_mono (time_le 1))] with p hu
      have hb : (place p).1 ∈ Ioc (0:ℝ≥0) t ↔ p ∈ B :=
        and_congr Real.toNNReal_pos Real.toNNReal_le_iff_le_coe
      by_cases h : p ∈ B
      · rw [indicator_of_mem h,block,indicator_of_mem (hb.mpr h)]
        change (ENNReal.ofReal (H p)).toReal * φ p.2 = _
        have nn : 0 ≤ H p := indicator_nonneg (fun _ _ => le_max_right _ _) _
        rw [ENNReal.toReal_ofReal nn]
        dsimp only [H,F]
        rw [forcing_eq X hp hγ hl,cutField,hu,rect_mass,area_mass]
        by_cases hr : p ∈ rect.carrier
        · have h₂ : Clock.test 1 p.2 = 1 := Clock.test_core (by have hh := abs_le.mpr hr.2; norm_num; linarith)
          rw [indicator_of_mem hr,indicator_of_mem hr,Couple.Lip.slice,
            DotCM.tested_eq,DotCM.tested_eq,h₂]
          ring
        rw [indicator_of_notMem hr,indicator_of_notMem hr]
        ring
      rw [indicator_of_notMem h,block,indicator_of_notMem (mt hb.mp h),smul_zero]
    _ = _ := by
      rw [integral_indicator hB,eq,integral_const_mul,Clock.spaceTime,integral_prod _ htF]

#print axioms measuredS
#print axioms positiveS
#print axioms block_forcing
end DS5.Gate09
