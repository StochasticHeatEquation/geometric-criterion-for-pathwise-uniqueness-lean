import L14Increment.PassEvents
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
theorem head_joint (μ : FM) (k : ℕ) (hx : Paths.PredictableField F.predictable x)
    (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun z : ℝ × Ω => head μ k x f r z.1.toNNReal z.2) := by
  have fm : Measurable (fun p : (ℝ × Ω) × ℝ =>
      (f.flow (r-p.1.1.toNNReal)).f p.2) := by
    have me : Measurable (fun p : (ℝ × Ω) × ℝ =>
        (r-(p.1.1.toNNReal:ℝ),p.2)) := by fun_prop
    have mh := f.flow_cont.measurable.comp me
    simp only [Function.comp_def] at mh
    exact mh
  have hv : Measurable (fun p : (ℝ × Ω) × ℝ =>
      (x p.1.1.toNNReal p.1.2 p.2:ℝ) * (f.flow (r-p.1.1.toNNReal)).f p.2) :=
    (measurable_coe_nnreal_real.comp
      (value_meas_field hx measurable_fst.fst.real_toNNReal measurable_fst.snd measurable_snd)).mul
        fm
  have he : MeasurableSet {z : ℝ × Ω | z.1.toNNReal = 0} :=
    measurableSet_eq_fun measurable_fst.real_toNNReal (measurable_const (a:=(0:ℝ≥0)))
  have m : Measurable (fun z : ℝ × Ω => SHEUnified.L14Increment.read x f r z.1.toNNReal z.2) :=
    (hv.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  unfold head
  exact Measurable.ite he (measurable_const (a:=start μ k f r)) m


end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.head_joint
