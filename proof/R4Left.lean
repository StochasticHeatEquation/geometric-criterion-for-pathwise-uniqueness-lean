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

open SHEUnified.Group22.PathReader Classical
variable {E : Type*} [MeasurableSpace E]

def lim (s : ℝ≥0) (z : Strong.Cad) : State :=
  if 0 < s then Function.leftLim z.val s else 0

theorem lim_meas {t : E → ℝ≥0} {z : E → Strong.Cad} (mt : Measurable t) (mz : Measurable z) :
    Measurable (fun p => lim (t p) (z p)) := by
  let := Strong.Stamp.state_polish
  have hs := samples_measurable (w:=fun p => (z p).val) mt
    (fun q => Measurable.ite (measurableSet_lt measurable_const mt)
      ((measurable_pi_apply q).comp (measurable_subtypeVal.comp mz)) measurable_const)
  apply measurable_of_tendsto_metrizable (f:=fun n p =>
     if 0 < t p then samples (t p) (z p).val n else 0)
  · intro n
    exact Measurable.ite (measurableSet_lt measurable_const mt)
      ((measurable_pi_apply n).comp hs) measurable_const
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases ht : 0 < t p
  · simpa only [lim,ite_eq_left ht] using samples_limit ht (z p).property
  simp only [lim,ite_eq_right ht]
  exact tendsto_const_nhds

theorem density_meas {t : E → ℝ≥0} {z : E → Strong.Cad} (mt : Measurable t) (mz : Measurable z) :
    Measurable (fun p => Paths.densityMeasure (fromPath (t p) (z p).val)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Paths.densityMeasure,withDensity_apply _ hs]
  have mf := fromPath_measurable.comp (((mt.comp measurable_fst).prodMk
    (measurable_subtypeVal.comp (mz.comp measurable_fst))).prodMk (measurable_snd (α:=E) (β:=ℝ)))
  exact mf.coe_nnreal_ennreal.lintegral_prod_right'
  
def finite (d : Measure ℝ) : State :=
  if h : d univ < ∞ then ⟨d,⟨h⟩⟩ else 0

theorem finite_meas {d : E → Measure ℝ} (md : Measurable d) :
    Measurable (fun p => finite (d p)) := by
  have h : MeasurableSet {p | d p univ < ∞} :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp md) measurable_const
  have m : Measurable (fun p => if d p univ < ∞ then d p else (0 : Measure ℝ)) :=
    Measurable.ite h md measurable_const
  have e : (fun p => (finite (d p)).toMeasure) =
      fun p => if d p univ < ∞ then d p else (0 : Measure ℝ) := by
    funext p
    by_cases hp : d p univ < ∞ <;> simp [finite,hp]
  rw [←e] at m
  exact m.subtype_mk


theorem left_meas {z : E → Strong.Cad} (mz : Measurable z) :
    MeasurableSet {p : E × ℝ | (lim p.2.toNNReal (z p.1)).toMeasure =
      Paths.densityMeasure (fromPath p.2.toNNReal (z p.1).val)} := by
  let t : E × ℝ → ℝ≥0 := fun p => p.2.toNNReal
  let d := fun p : E × ℝ => Paths.densityMeasure (fromPath (t p) (z p.1).val)
  have mt : Measurable t := measurable_snd.real_toNNReal
  have md : Measurable d := density_meas mt (mz.comp measurable_fst)
  have hm : MeasurableSet {p | d p univ < ∞} :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp md) measurable_const
  convert hm.inter (measurableSet_eq_fun (lim_meas mt (mz.comp measurable_fst)) (finite_meas md)) using 1
  ext p
  change (lim (t p) (z p.1)).toMeasure = d p ↔
      d p univ < ∞ ∧ lim (t p) (z p.1) = finite (d p)
  constructor
  · intro h
    have i : d p univ < ∞ := h ▸ measure_lt_top _ _
    refine ⟨i,Subtype.ext ?_⟩
    have i' : (finite (d p)).toMeasure = d p := by simp [finite,i]
    exact h.trans i'.symm
  rintro ⟨i,h⟩
  rw [h]
  simp [finite,i]

end DotCM.Fields
#check @DotCM.Fields.lim_meas
#print axioms DotCM.Fields.lim_meas
#check @DotCM.Fields.density_meas
#print axioms DotCM.Fields.density_meas
#check @DotCM.Fields.finite_meas
#print axioms DotCM.Fields.finite_meas
#check @DotCM.Fields.left_meas
#print axioms DotCM.Fields.left_meas
