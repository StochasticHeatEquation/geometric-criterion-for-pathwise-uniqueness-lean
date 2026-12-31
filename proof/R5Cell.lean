import R5RawWhite
import R5BoxDil
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEClosed.Actual.Limit (Plane)
open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
variable {ξ : ℝ} {h : ℝ≥0}
def untilTime (t : ℝ≥0) : Set Plane := Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)

theorem cell_integral (t : ℝ≥0) (C : NoiseSet) (K : Plane → ℝ)
    (hi : IntegrableOn (fun z => K z * unitCell C z) (untilTime t) volume) :
    Real.sqrt 2 * (∫ r in Ioc (0:ℝ) (t:ℝ), ∫ y : ℝ, K (r,y) * unitCell C (r,y)) =
      Real.sqrt 2 / Real.sqrt (volume.real C.carrier) *
        (∫ z in C.carrier, (untilTime t).indicator K z) := by
  let I := Ioc (0:ℝ) (t:ℝ)
  let U := untilTime t
  have e : U = I ×ˢ (univ : Set ℝ) := by ext; simp [U,untilTime,I]
  have mU : MeasurableSet U := measurable_fst measurableSet_Ioc
  have ef : (∫ z in U, K z * unitCell C z) =
      ∫ r in Ioc (0:ℝ) (t:ℝ), ∫ y : ℝ, K (r,y) * unitCell C (r,y) := by
    change IntegrableOn _ U volume at hi
    rw [e] at hi ⊢
    have he := setIntegral_prod (μ:=volume) (ν:=volume) (fun z => K z * unitCell C z) hi
    simp only [setIntegral_univ] at he
    exact he
  rw [← ef,← integral_indicator C.measurable,← integral_indicator mU,div_mul_eq_mul_div,
    mul_div_assoc]
  congr 1
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [unitCell_ae C] with z hz
  by_cases h1 : z ∈ C.carrier <;> by_cases h2 : z ∈ U <;>
    simp [hz,h1,h2,show untilTime t = U from rfl,div_eq_mul_inv]

theorem change_box (s : ℝ≥0) (hh : 0 < h) (x : ℝ) {K : Plane → ℝ} (mk : Measurable K) :
    (∫ z in normalized, K (dil h x z)) =
      (Zoom.weight h).toReal * (∫ z in (boxCut s hh x).carrier, K z) := by
  have hp := (dil_map hh x).restrict_preimage (boxCut s hh x).measurable
  rw [dil_box,Measure.restrict_smul] at hp
  rw [← integral_map hp.measurable.aemeasurable mk.aestronglyMeasurable,hp.map_eq,
    integral_smul_measure,smul_eq_mul]

end DotCM.Fields
#check @DotCM.Fields.cell_integral
#print axioms DotCM.Fields.cell_integral
#check @DotCM.Fields.change_box
#print axioms DotCM.Fields.change_box
