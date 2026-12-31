import R4Match
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.Gaussian
variable {A : Set Ω} {f : ℝ → ℝ} {ω : Ω}

theorem excess_pair {x y : State} (h : x.toMeasure ≤ y.toMeasure)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    pair (excess x y) f = pair y f - pair x f := by
  unfold pair
  apply eq_sub_iff_add_eq.mpr
  rw [← integral_add_measure (hf.integrable_of_hasCompactSupport hc)
    (hf.integrable_of_hasCompactSupport hc),excess_add h]

omit m in
theorem selected_pair (h : ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure)
    (t : ℝ≥0) (hf : Continuous f) (hc : HasCompactSupport f) :
    pair (selected A X Y t ω) f - pair (0 : State) f =
      A.indicator (fun v => pair (Y t v) f - pair (X t v) f) ω := by
  have hz : pair (0 : State) f = 0 := by simp [pair]
  by_cases hw : ω ∈ A
  · rw [hz,sub_zero,indicator_of_mem hw]
    simp only [selected,ite_eq_left hw,excess_pair (h hw t) hf hc]
  simp [selected,hw]

omit m in
theorem selected_drift (h : ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure)
    (t : ℝ≥0) (hf : IsTest f) :
    (∫ r in Ioc (0:ℝ) (t:ℝ),
       (drift (selected A X Y) f ω r - drift (0 : Paths.Process Ω) f ω r)) =
    A.indicator (fun v => ∫ r in Ioc (0:ℝ) (t:ℝ), (drift Y f v r - drift X f v r)) ω := by
  have ms := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  by_cases hw : ω ∈ A
  · rw [indicator_of_mem hw]
    exact integral_congr_ae (ae_of_all _ fun r => by
      simpa only [indicator_of_mem hw,drift,Pi.zero_apply] using selected_pair h r.toNNReal ms hf.2.deriv.deriv)
  simp [drift,selected,hw]

end DotCM.Fields
#check @DotCM.Fields.excess_pair
#print axioms DotCM.Fields.excess_pair
#check @DotCM.Fields.selected_pair
#print axioms DotCM.Fields.selected_pair
#check @DotCM.Fields.selected_drift
#print axioms DotCM.Fields.selected_drift
