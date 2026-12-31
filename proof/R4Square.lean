import R4Zoom
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader
variable {E : Type*} [MeasurableSpace E]

theorem square_meas {f : E → ℝ × ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (μ : Measure (ℝ × ℝ)) [SFinite μ] :
    MeasurableSet {z : E | MemLp (f z) 2 μ} := by
  have he (z : E) : AEStronglyMeasurable (f z) μ :=
    (hf.comp (measurable_prodMk_left (x:=z))).aestronglyMeasurable
  have hl := (hf.eNorm.pow_const (2:ℝ≥0∞).toReal).lintegral_prod_right' (ν:=μ)
  convert measurableSet_lt hl (measurable_const (a:=(∞ : ℝ≥0∞))) using 1
  ext z
  exact memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num) (he z)

theorem square_raw {z : E → Strong.Cad} (mz : Measurable z) (h : ℝ≥0) (k x : ℝ)
    (μ : Measure (ℝ × ℝ)) [SFinite μ] :
    MeasurableSet {e : E | MemLp (ClockRoot.realField
      (Zoom.field h k x (leftDensity (Strong.track z))) e) 2 μ} := by
  apply square_meas
  have mf : Measurable (fun p : E × ℝ × ℝ =>
      ((h * p.2.1.toNNReal,(z p.1).val),x + Real.sqrt h * p.2.2)) :=
    ((measurable_const.mul measurable_snd.fst.real_toNNReal).prodMk
      (measurable_subtypeVal.comp (mz.comp measurable_fst))).prodMk
        (measurable_const.add (measurable_const.mul measurable_snd.snd))
  exact (measurable_const.mul (fromPath_measurable.comp mf)).coe_nnreal_real

end DotCM.Fields
#check @DotCM.Fields.square_meas
#print axioms DotCM.Fields.square_meas
#check @DotCM.Fields.square_raw
#print axioms DotCM.Fields.square_raw
