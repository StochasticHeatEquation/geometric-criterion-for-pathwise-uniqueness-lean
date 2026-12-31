import Unified.Local16.StrongCoreActual
import Unified.DotTakeover.StableFullArray

/- A path map through the smaller determining count code also yields a map
through the complete stable array, including the driver coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

open Couple Group17.StableArray

variable {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem count_read (D : Stable.MarkedPRM δ P F) :
    ∃ g : Data .all → (JumpIndex → ℝ), Measurable g ∧
        jumpCode D =ᵐ[P] g ∘ fullArray D .all := by
  apply fullArray_factor
  have hc (i : JumpIndex) : Measurable[evaluations D .all] (D.count (jumpCell δ i)) :=
    window_count D (c:=.all) (jumpCell δ i) (fun _ _ => mem_univ _)
  let := evaluations D .all
  exact measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hc i)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem marked_full {k : (JumpIndex → ℝ) → Couple.Trajectory}
    (hx : Realizes P X (jumpCode D) k) :
    ∃ f : Data .all → Couple.Trajectory, Realizes P X (fullArray D .all) f := by
  obtain ⟨g,hg,he⟩ := count_read D
  refine ⟨k ∘ g,hx.measurable.comp hg,fun _ => hx.cadlag _,?_⟩
  filter_upwards [he,hx.agrees] with ω h h' using h'.trans (congrArg k h)

theorem marked_future (D : Stable.MarkedPRM δ P F) (r : ℝ≥0) :
    Measurable (futureArray D r) ∧
    ∃ g : Data .all → Data .all, Measurable g ∧
      futureArray D r =ᵐ[P] g ∘ fullArray D .all :=
  ⟨futureArray_meas_filtered D r,futureArray_factor D r⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.count_read
#print axioms Unified.Local16.Strong.count_read
#check @Unified.Local16.Strong.marked_full
#print axioms Unified.Local16.Strong.marked_full
#check @Unified.Local16.Strong.marked_future
#print axioms Unified.Local16.Strong.marked_future
