import OB28LocalEvery
import Unified.Local16.BiasPrefixScope

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

open Unified.Local16.BiasPrefixScope
theorem event_eq_prefix (X Y : Paths.Process Ω) (J : ℕ) (k a p R : ℝ) :
    prefixEvent X Y (momentAt X Y J squareCost) (heightAt Y J k) J a p R =
    biasPrefixGood X Y J k a p R := by
  have h (i : ℕ) (w : Ω) :
      heightAt Y J k i w = biasLowHeight Y J k i (prefixTime J i) w := by
    rw [biasLowHeight,add_sub_cancel_right]
    rfl
  ext w
  simp only [prefixEvent,price,Set.mem_setOf_eq,h,biasPrefixGood]
  rfl


end SHEUnified.DC30
end
#check SHEUnified.DC30.event_eq_prefix
#print axioms SHEUnified.DC30.event_eq_prefix
