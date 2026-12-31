import L14Increment.PhysicalLimit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint SHEClosed.Conditional
namespace SHEUnified.L14Increment
open Tight Local17.Physical PathSpace L14Amplitude Group12.Increment Marked
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 170000

namespace TimeRead

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {k : ℕ} {α γ : ℝ} {x u : Paths.Field Ω}

def clip (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clip_cont : Continuous clip := continuous_const.max (continuous_const.min continuous_id)

theorem clip_range (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_norm (x : ℝ) : ‖clip x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (clip_range _).1]
  exact (clip_range _).2

theorem clip_id {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : clip x = x := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem joint_heat (hx : Paths.PredictableField F.predictable x) (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun z : ℝ≥0 × Ω => L14Increment.read x f r z.1 z.2) := by
  have hm := (f.flow_good r).1.comp
    (show Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (z.1.1,z.2)) by fun_prop)
  have h : Measurable (fun z : (ℝ≥0 × Ω) × ℝ =>
      (x z.1.1 z.1.2 z.2 : ℝ) * (f.flow (r-z.1.1)).f z.2) :=
    (NNReal.continuous_coe.measurable.comp
      (value_meas_field hx measurable_fst.fst measurable_fst.snd measurable_snd)).mul
      hm
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem joint_head (μ : FiniteMeasure ℝ) (k : ℕ)
    (hx : Paths.PredictableField F.predictable x) (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun z : ℝ≥0 × Ω => head μ k x f r z.1 z.2) := by
  have hs : MeasurableSet {z : ℝ≥0 × Ω | z.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have h := @joint_heat Ω m F x hx f r
  have c : Measurable (fun _ : ℝ≥0 × Ω => start μ k f r) := measurable_const
  classical
  convert Measurable.ite hs c h using 1
  funext z
  by_cases he : z.1 = 0 <;> simp [head,he]
  exact fun _ => inferInstance

theorem joint_back (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun z : ((ℝ≥0 × Ω) × ℝ≥0) × ℝ =>
      back f r z.1.1.1 (z.1.2,z.2)) := by
  let A := {z : ((ℝ≥0 × Ω) × ℝ≥0) × ℝ | z.1.2 ∈ Ioc 0 z.1.1.1}
  have ma : MeasurableSet A := (measurableSet_lt (measurable_const (a:=(0:ℝ≥0))) measurable_fst.snd).inter
    (measurableSet_le measurable_fst.snd measurable_fst.fst.fst)
  have hm := ((f.flow_good r).1.comp
    (show Measurable (fun z : ((ℝ≥0 × Ω) × ℝ≥0) × ℝ => (z.1.2,z.2)) by fun_prop)).indicator ma
  convert hm using 1
  funext z
  by_cases h : z.1.2 ∈ Ioc 0 z.1.1.1
  · rw [indicator_of_mem (show z ∈ A from h)]
    simp only [back,Mild.onTime,indicator_of_mem h,Function.comp_apply]
  · rw [indicator_of_notMem (show z ∉ A from h)]
    simp only [back,Mild.onTime,indicator_of_notMem h]

theorem joint_charge (J : Band a k α) (γ : ℝ)
    (hx : Paths.PredictableField F.predictable x) (hu : Paths.PredictableField F.predictable u)
    (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun z : ℝ≥0 × Ω => J.charge γ x u (back f r z.1) z.1 z.2) := by
  have h (v : Paths.Field Ω) (hv : Paths.PredictableField F.predictable v) :
      Measurable (fun z : ((ℝ≥0 × Ω) × ℝ≥0) × ℝ =>
        J.size γ (back f r z.1.1.1) v z.1.1.2 z.1.2 z.2) :=
    (joint_back f r).mul (Limit.clip_meas _ _ _ measurable_snd
      (value_meas_field hv measurable_fst.snd measurable_fst.fst.snd measurable_snd))
  let B : Set ((ℝ≥0 × Ω) × ℝ≥0) := {z | z.2 ∈ Ioc 0 z.1.1}
  have mb : MeasurableSet B := (measurableSet_lt (measurable_const (a:=(0:ℝ≥0))) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)
  have hm := (((J.gap_meas (h x hx) (h u hu)).stronglyMeasurable.integral_prod_right'
    (ν:=volume)).indicator mb).integral_prod_right'
      (ν:=((volume : Measure ℝ).comap NNReal.toReal))
  convert hm.measurable using 1
  funext z
  unfold Band.charge
  rw [← integral_indicator measurableSet_Ioc]
  rfl

theorem joint_trial (J : Band a k α) (γ : ℝ) (μ ν : FiniteMeasure ℝ)
    (hx : Paths.PredictableField F.predictable x) (hu : Paths.PredictableField F.predictable u)
    (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun z : ℝ≥0 × Ω => trial J γ μ ν x u f r z.1 z.2) :=
  Real.measurable_exp.comp (((joint_head ν k hx f r).sub
    (joint_head μ k hu f r)).neg.sub (joint_charge J γ hx hu f r))

variable {i : Option Stable.Index} {ν δ : FiniteMeasure ℝ}
  {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

theorem asReal (v : ℝ≥0 → Ω → ℝ)
    (h : Measurable (fun z : ℝ≥0 × Ω => v z.1 z.2)) :
    Measurable (fun z : ℝ × Ω => v z.1.toNNReal z.2) := by
  have s : Measurable (fun z : ℝ × Ω => (z.1.toNNReal,z.2)) := by fun_prop
  exact h.comp s

theorem joint_test (R : Rows i hg ν δ) (n : ℕ) (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun z : ℝ × Base i => R.test n f r z.1.toNNReal z.2) := by
  apply asReal (R.test n f r)
  unfold Rows.test
  exact joint_trial (F:=past i) (row i n) γ ν (ν+δ) (x:=R.top n) (u:=R.low n)
      (stage_pred _ _ _ _ _ _) (stage_pred _ _ _ _ _ _) f r


end TimeRead
end SHEUnified.L14Increment
