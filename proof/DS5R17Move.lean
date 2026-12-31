import CMImageLaw
import CMCanon

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open DotCM DotCM.Canon DotCM.Mix
namespace DS5.WhitePush
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type*} [n : MeasurableSpace E] (W : WhiteNoise P F)
    (ν : Measure E) [IsProbabilityMeasure ν]

def score (B : NoiseSet) (x : Sample W ν) := unitCoord B (input W ν x).1

theorem score_meas (B : NoiseSet) : Measurable (score W ν B) :=
  (unit_meas B).comp (input_meas W ν).fst

theorem score_add (B : NoiseSet) (hb : 0 < volume.real B.carrier) (x : Sample W ν) :
    score W ν B (T W ν (unitCell B) x) = score W ν B x + 1 :=
  unit_add B hb (input W ν x).1

theorem inverse_T (φ : PlaneL) : Function.LeftInverse (T W ν φ) (T W ν (-φ)) := by
  simpa only [neg_neg] using T_inverse W ν (-φ)

theorem input_mp : MeasurePreserving (input W ν) (law W ν) (base W ν) := by
  refine ⟨input_meas W ν, ?_⟩
  ext A ha
  rw [Measure.map_apply (input_meas W ν) ha]
  rfl

theorem image_law (B : NoiseSet) (hb : 0 < volume.real B.carrier) :
    (law W ν).map (T W ν (unitCell B)) =
      (law W ν).withDensity (fun x => tilt (score W ν B x)) := by
  let θ := T W ν (unitCell B)
  let f := Prod.map (translate (unitCell B)) (id : E → E)
  let g : NoiseRecord × E → ℝ≥0∞ := fun x => tilt (unitCoord B x.1)
  have mf : Measurable f := (measurable_translate _).prodMap measurable_id
  have mg : Measurable g := (tilt_meas.comp (unit_meas B)).comp measurable_fst
  have h : (base W ν).map f = (base W ν).withDensity g := by
    rw [base, show f = Prod.map (translate (unitCell B)) (id : E → E) by rfl,
      ← Measure.map_prod_map _ _ (measurable_translate _) measurable_id, Measure.map_id,
      record_image W B hb, prod_withDensity_left (tilt_meas.comp (unit_meas B))]
    rfl
  let μ := (law W ν).map θ
  let ν' := (law W ν).withDensity (fun x => tilt (score W ν B x))
  have k : μ.map (input W ν) = ν'.map (input W ν) := by
    have hfg : (input W ν) ∘ θ = f ∘ (input W ν) := rfl
    unfold μ ν'
    rw [Measure.map_map (input_meas W ν) (measurable_T W ν _), hfg,
      ← Measure.map_map mf (input_meas W ν),
      push_density (P:=law W ν) (w:=fun x => tilt (score W ν B x)) (input_meas W ν) mg (Filter.EventuallyEq.rfl),
      (input_mp W ν).map_eq, h]
  change μ = ν'
  ext S hs
  obtain ⟨A, ma, ha⟩ := (show NullMeasurableSet (rawSet W ν S) (base W ν) from hs)
  have e : S =ᵐ[law W ν] input W ν ⁻¹' A := ha
  have e₁ : μ ≪ law W ν := (qmp_T W ν (unitCell B)).absolutelyContinuous
  have e₂ : ν' ≪ law W ν := withDensity_absolutelyContinuous _ _
  rw [measure_congr (e₁.ae_le e : S =ᵐ[μ] input W ν ⁻¹' A),
    measure_congr (e₂.ae_le e : S =ᵐ[ν'] input W ν ⁻¹' A),
    ← Measure.map_apply (input_meas W ν) ma, k, Measure.map_apply (input_meas W ν) ma]

end DS5.WhitePush
