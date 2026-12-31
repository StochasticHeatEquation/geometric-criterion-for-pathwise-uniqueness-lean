import Unified.Local16.StrongReferenceActual

/- Helpers for restart on actual weak solutions. The conditional
realizability used here is later proved in StrongDiffuseActual. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace Unified.Local16.Strong
open G23.JointLaw (law path path_meas path_agrees WhiteLaw MarkedLaw WhiteData MarkedData
  Joint whiteRecord white_meas)
open Group17.StableArray (fullArray fullArray_meas_filtered futureArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc cad_standard
variable {γ : ℝ} {δ : Stable.Index}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem white_restart {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    (r : ℝ≥0) (hc : WeakAfter P (path μ X) (futureWhite W r) r
      (Swapped (WhiteLaw.{0} b.regular γ))) :
    ∀ᵐ w ∂P, ∀ t, X (r+t) w = (f (X r w,futureWhite W r w)).val t := by
  have hs := restart_of_weak hf.measurable hf.carries r (path_meas x.data)
    (white_future W r).1.aemeasurable hf.unique hc
  filter_upwards [path_agrees x.data,hs] with w hw h t
  rw [← hw (r+t),← hw r]
  exact h t

theorem marked_restart {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    (r : ℝ≥0) (hc : WeakAfter P (path μ X) (futureArray D r) r
      (Swapped (MarkedLaw.{0} (α:=δ) b.regular γ))) :
    ∀ᵐ w ∂P, ∀ t, X (r+t) w = (f (X r w,futureArray D r w)).val t := by
  have hs := restart_of_weak hf.measurable hf.carries r (path_meas x.data)
    (marked_future D r).1.aemeasurable hf.unique hc
  filter_upwards [path_agrees x.data,hs] with w hw h t
  rw [← hw (r+t),← hw r]
  exact h t

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_restart
#print axioms Unified.Local16.Strong.white_restart
#check @Unified.Local16.Strong.marked_restart
#print axioms Unified.Local16.Strong.marked_restart
