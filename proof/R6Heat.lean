import R6Corr
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv DotCM.Canon
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEClosed.Actual.Limit (Plane)

def cellDensity (Q : NoiseSet) (v : Paths.Field Ω) (ω : Ω) : Plane → ℝ :=
  Q.carrier.indicator (fun p => Real.sqrt 2 / Real.sqrt (volume.real Q.carrier) *
    (v p.1.toNNReal ω p.2 : ℝ))

def massInput (T : ℝ≥0) (d : Plane → ℝ) : Measure (ℝ≥0 × ℝ) :=
  ((Clock.spaceTime T).withDensity (fun z => ENNReal.ofReal (d z))).map stamp

def heatInput (T : ℝ≥0) (d : Plane → ℝ) : Conv.Space :=
  ∫ p, Conv.atom T p.1 p.2 ∂massInput T d

theorem cell_density_meas (Q : NoiseSet) (hv : Paths.PredictableField F.predictable v) (ω : Ω) :
    Measurable (cellDensity Q v ω) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) :=
    Measurable.mono hv (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have ms : Measurable (fun z : Plane => v z.1.toNNReal ω z.2) :=
    hm.comp (show Measurable (fun z : Plane => ((z.1.toNNReal,ω),z.2)) by fun_prop)
  exact (measurable_const.mul ms.coe_nnreal_real).indicator Q.measurable

theorem heat_input_eq (T : ℝ≥0) (Q : NoiseSet)
    (hv : Paths.PredictableField F.predictable v) (ω : Ω) :
    heatInput T (cellDensity Q v ω) =
      shiftVec Q T (Conv.integrand T 1 v) ω := by
  have mp : Measurable (fun p : ℝ≥0 × ℝ => Conv.atom T p.1 p.2) := Conv.measurable_atom T
  have mQ := cell_density_meas Q hv ω
  rw [heatInput,massInput,integral_map stamp_meas.aemeasurable mp.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul mQ.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),shiftVec,← integral_smul]
  have e : Clock.spaceTime T = (volume : Measure Plane).restrict (untilTime T) := by
    rw [Conv.spaceTime_eq]
    congr 1
  rw [e,← integral_indicator (show MeasurableSet (untilTime T) from measurable_fst measurableSet_Ioc),
    ← integral_indicator Q.measurable]
  apply integral_congr_ae
  filter_upwards with p
  have hn : 0 ≤ (Real.sqrt 2 / Real.sqrt (volume.real Q.carrier)) * (v p.1.toNNReal ω p.2 : ℝ) :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (NNReal.coe_nonneg _)
  by_cases hq : p ∈ Q.carrier <;> by_cases ht : p ∈ untilTime T <;>
    simp [cellDensity,during_eq,indicator,hq,ht,stamp,Conv.integrand,ENNReal.toReal_ofReal hn,smul_smul]

end DotCM.Fields
#check @DotCM.Fields.cell_density_meas
#print axioms DotCM.Fields.cell_density_meas
#check @DotCM.Fields.heat_input_eq
#print axioms DotCM.Fields.heat_input_eq
