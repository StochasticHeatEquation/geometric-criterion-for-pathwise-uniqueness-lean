import Unified.L15Boundary.LabelBuilder
import CMImageBranch
import CMCanon
import DS5Edited
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open DotCM DotCM.Canon DotCM.Mix
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16 Unified.Local16.Strong
open DS5.Grid
namespace SHEUnified.PairFive.Separate.Canonical
universe u v w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {E : Type v} [n : MeasurableSpace E]
  (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 560

/-- The step from the full record to its completion uses absolute continuity
on both sides. This permits an arbitrary independent initial coordinate. -/
theorem lift_law {A C : Measure (Sample W ν)}
    (ha : A ≪ law W ν) (hc : C ≪ law W ν)
    (eq : A.map (input W ν) = C.map (input W ν)) : A = C := by
  ext S hs
  let D := toMeasurable (base W ν) (rawSet W ν S)
  have hm : MeasurableSet D := measurableSet_toMeasurable _ _
  have h : NullMeasurableSet (rawSet W ν S) (base W ν) := hs
  have he : input W ν ⁻¹' D =ᵐ[law W ν] S := by
    rw [ae_eq_set]
    exact ae_eq_set.mp h.toMeasurable_ae_eq
  have e := congrArg (fun M : Measure (NoiseRecord × E) => M D) eq
  rw [Measure.map_apply (input_meas W ν) hm,Measure.map_apply (input_meas W ν) hm] at e
  exact (measure_congr (he.filter_mono ha.ae_le)).symm.trans
    (e.trans (measure_congr (he.filter_mono hc.ae_le)))

def readCell (B : NoiseSet) (x : Sample W ν) := unitCoord B (input W ν x).1

theorem cell_meas (B : NoiseSet) : Measurable (readCell W ν B) :=
  (unit_meas B).comp (input_meas W ν).fst

theorem cell_image (B : NoiseSet) (hb : 0 < volume.real B.carrier) :
    (law W ν).map (T W ν (unitCell B)) =
    (law W ν).withDensity (tilt ∘ readCell W ν B) := by
  have raw : (law W ν).map (input W ν) = base W ν := by
    ext S hs
    rw [Measure.map_apply (input_meas W ν) hs]
    rfl
  have h := (qmp_T W ν (unitCell B)).absolutelyContinuous
  apply lift_law W ν h (withDensity_absolutelyContinuous _ _)
  let f : NoiseRecord × E → ℝ≥0∞ := fun z => tilt (unitCoord B z.1)
  have m : Measurable f := tilt_meas.comp ((unit_meas B).comp measurable_fst)
  have push := push_density (P:=law W ν) (w:=tilt ∘ readCell W ν B)
    (input_meas W ν) m (EventuallyEq.rfl)
  rw [push,raw,Measure.map_map (input_meas W ν) (measurable_T W ν _)]
  let g := Prod.map (DotCM.translate (unitCell B)) (id : E → E)
  have mg : Measurable g := (measurable_translate _).prodMap measurable_id
  change (law W ν).map (g ∘ input W ν) = _
  rw [← Measure.map_map mg (input_meas W ν),raw]
  unfold g base
  rw [← Measure.map_prod_map _ _ (measurable_translate _) measurable_id,
    Measure.map_id,record_image W B hb,prod_withDensity_left (tilt_meas.comp (unit_meas B))]
  rfl

def densityCap (R : ℝ) : ℝ≥0 := ⟨Real.exp (R+1/2),(Real.exp_pos _).le⟩

/-- The source coordinate is tested before moving the point. The image
likelihood therefore has upper bound exp(R+1/2), independent of the mesh. -/
theorem restricted_density (B : NoiseSet) (hb : 0 < volume.real B.carrier)
    {S : Set (Sample W ν)} (hs : MeasurableSet S) {R : ℝ}
    (clip : ∀ᵐ z ∂law W ν, z ∈ S → |readCell W ν B z| ≤ R) :
    TestDensity (law W ν) S (T W ν (unitCell B)) (densityCap R) := by
  let φ := unitCell B
  let θ := T W ν φ
  let η := T W ν (-φ)
  let Z := readCell W ν B
  let D := η ⁻¹' S
  have md : MeasurableSet D := measurable_T W ν _ hs
  have mz : Measurable Z := cell_meas W ν B
  have left : Function.LeftInverse η θ := T_inverse W ν φ
  have right : Function.RightInverse η θ := by
    have inv := T_inverse W ν (-φ)
    rw [neg_neg] at inv
    exact inv
  refine ⟨D.indicator (fun z => Real.exp (Z z-1/2)),(mz.sub_const _).exp.indicator md,?_,?_⟩
  · filter_upwards [(qmp_T W ν (-φ)).ae clip] with z hz
    constructor
    · exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    · by_cases h : z ∈ D
      · rw [indicator_of_mem h]
        change Real.exp (Z z-1/2) ≤ Real.exp (R+1/2)
        have add : Z (θ (η z)) = Z (η z) + 1 := unit_add B hb _
        rw [right z] at add
        have bound : |Z (η z)| ≤ R := hz h
        rw [Real.exp_le_exp]
        linarith [(abs_le.mp bound).2]
      · rw [indicator_of_notMem h]
        exact (densityCap R).coe_nonneg
  · intro f mf _
    rw [← integral_indicator hs]
    have swap : S.indicator (fun z => f (T W ν (unitCell B) z)) =
        (D.indicator f) ∘ θ := by
      funext z
      have he : θ z ∈ D ↔ z ∈ S := by
        change η (θ z) ∈ S ↔ _
        rw [left z]
      by_cases hz : z ∈ S
      · simp only [indicator_of_mem hz,Function.comp_apply,indicator_of_mem (he.mpr hz)]
        rfl
      · simp only [indicator_of_notMem hz,Function.comp_apply,indicator_of_notMem (mt he.mp hz)]
    rw [swap]
    simp only [Function.comp_apply]
    rw [← integral_map (show Measurable θ from measurable_T W ν _).aemeasurable
      (mf.indicator md).aestronglyMeasurable]
    rw [show (law W ν).map θ = (law W ν).withDensity (tilt ∘ Z) from cell_image W ν B hb,
      integral_withDensity_eq_integral_toReal_smul (tilt_meas.comp mz)
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z ∈ D <;>
      simp [indicator,h,DotCM.Mix.tilt,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

end SHEUnified.PairFive.Separate.Canonical

