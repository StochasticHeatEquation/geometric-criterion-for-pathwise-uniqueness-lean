import L14Increment.HeadJoint
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 640
set_option maxHeartbeats 105000

namespace Passage
theorem charge_joint (J : Band a k α) (γ : ℝ)
    (hx : Paths.PredictableField F.predictable x) (hu : Paths.PredictableField F.predictable u)
    (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun z : ℝ × Ω =>
      J.charge γ x u (back f r z.1.toNNReal) z.1.toNNReal z.2) := by
  let b : Test := fun p => (f.flow (r-p.1)).f p.2
  have fm : Measurable (fun z : ((ℝ × Ω) × ℝ≥0) × ℝ => b (z.1.2,z.2)) := by
    have me : Measurable (fun z : ((ℝ × Ω) × ℝ≥0) × ℝ =>
        (r-(z.1.2:ℝ),z.2)) := by fun_prop
    have mh := f.flow_cont.measurable.comp me
    simp only [Function.comp_def] at mh
    exact mh
  have h (v : Paths.Field Ω) (hv : Paths.PredictableField F.predictable v) :
      Measurable (fun z : ((ℝ × Ω) × ℝ≥0) × ℝ => J.size γ b v z.1.1.2 z.1.2 z.2) :=
    fm.mul
      (Limit.clip_meas _ _ _ measurable_snd
        (value_meas_field hv measurable_fst.snd measurable_fst.fst.snd measurable_snd))
  let S := {p : (ℝ × Ω) × ℝ≥0 | p.2 ∈ Ioc 0 p.1.1.toNNReal}
  have hs : MeasurableSet S := (measurableSet_lt (measurable_const (a:=(0:ℝ≥0))) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst.real_toNNReal)
  have m := ((J.gap_meas (h x hx) (h u hu)).stronglyMeasurable.integral_prod_right'
    (ν:=volume)).measurable.indicator hs
  have aux := (m.stronglyMeasurable.integral_prod_right'
    (ν:=((volume : Measure ℝ).comap NNReal.toReal))).measurable
  convert aux using 1
  funext z
  rw [Band.charge,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs' : s ∈ Ioc 0 z.1.toNNReal <;>
    simp only [S,indicator,mem_setOf_eq,hs',ite_true,ite_false,Band.size,b,back,onTime]


end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.charge_joint
