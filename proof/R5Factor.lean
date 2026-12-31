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
variable {h : ℝ≥0}

theorem weight_sq (hh : 0 < h) :
    (Zoom.weight h).toReal = Zoom.factor h * Zoom.factor h := by
  have h0 := NNReal.coe_pos.mpr hh
  rw [Zoom.weight,ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),Real.sqrt_eq_rpow,Zoom.factor,
    ← Real.rpow_add h0,← Real.rpow_neg (by positivity),← Real.rpow_neg_one,
    ← Real.rpow_add h0]
  congr 1
  ring

theorem box_measure (s : ℝ≥0) (hh : 0 < h) (x : ℝ) :
    volume.real normalized = (Zoom.weight h).toReal * volume.real (boxCut s hh x).carrier := by
  have hm := congrArg (fun m : Measure Plane => m (boxCut s hh x).carrier) (dil_map hh x).map_eq
  simp only [Measure.map_apply (dil_map hh x).measurable (boxCut s hh x).measurable,
    dil_box,smul_apply,smul_eq_mul] at hm
  exact (congrArg ENNReal.toReal hm).trans ENNReal.toReal_mul

theorem box_coeff (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hg : γ < 1) :
    let k := Physical.powerIndex 2 γ
    (h:ℝ)^(-k-1/2) * (Real.sqrt 2 / Real.sqrt (volume.real (boxCut s hh x).carrier)) =
      4 * ((h:ℝ)^(-k))^γ * (Zoom.weight h).toReal := by
  intro k
  have h₀ : 0 < Zoom.factor h := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hh) _
  have hv : 0 < volume.real (boxCut s hh x).carrier := by
    rw [boxCut,cut_vol]
    exact (physical_bounds s hh x).1
  have h₁ := Real.sqrt_pos.mpr hv
  have eq := gauss_factor
  rw [box_measure s hh x,weight_sq hh,Real.sqrt_mul (by positivity),Real.sqrt_mul_self h₀.le] at eq
  rw [← Zoom.coefficient hh hg k rfl,weight_sq hh]
  rw [div_eq_iff (by positivity)] at eq
  rw [eq]
  field_simp

end DotCM.Fields
#check @DotCM.Fields.weight_sq
#print axioms DotCM.Fields.weight_sq
#check @DotCM.Fields.box_measure
#print axioms DotCM.Fields.box_measure
#check @DotCM.Fields.box_coeff
#print axioms DotCM.Fields.box_coeff
