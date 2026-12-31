import Actual.OrderedData
import Unified.Local16.RegBoundsMain

/- Main entry for V8 regularized-bounds-proof. The amplitude, filtration,
   driving noise, path, initial measure and density are the original ones. -/
noncomputable section
open MeasureTheory SheTheorem RegularizedBounds
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {γ a : ℝ} {B : ℝ≥0} {μ : FiniteMeasure ℝ} {u : Paths.Field Ω} {X : Paths.Process Ω}

theorem white_regularized_bounds {W : WhiteNoise P F} {c : Scheme 2}
    (h : WhitePath W c γ μ X u) (hB : μ.mass ≤ B) :
    Bounds P F 2 γ B μ X u (amplitude c γ u) ∧ WhiteTerminal W μ X (amplitude c γ u) :=
  white_equation ⟨h.data,h.equation⟩ h.range hB

theorem marked_regularized_bounds {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {d : Scheme α.val} (h : MarkedPath D d γ μ X u) (hB : μ.mass ≤ B) :
    Bounds P F α.val γ B μ X u (amplitude d γ u) ∧ JumpTerminal D μ X (amplitude d γ u) :=
  marked_equation ⟨h.data,h.equation⟩ h.range hB

def SchemePath (L : ClockRoot.Driver P F a) : Scheme a → ℝ → FiniteMeasure ℝ →
    Paths.Process Ω → Paths.Field Ω → Prop :=
  match L with
  | .white W => WhitePath W
  | .marked D => MarkedPath D

def OriginalTerminal (L : ClockRoot.Driver P F a) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (b : Paths.Field Ω) : Prop :=
  match L with
  | .white W => WhiteTerminal W μ X b
  | .marked D => JumpTerminal D μ X b

theorem regularized_bounds {L : ClockRoot.Driver P F a} {c : Scheme a}
    (h : SchemePath L c γ μ X u) (hB : μ.mass ≤ B) :
    Bounds P F a γ B μ X u (amplitude c γ u) ∧
    OriginalTerminal L μ X (amplitude c γ u) := by
  cases L with
  | white W => exact white_regularized_bounds (W:=W) (c:=c) h hB
  | marked D => exact marked_regularized_bounds (D:=D) (d:=c) h hB

/-- Every ordinary real-valued compact smooth test is covered by the
bounded continuous test quantifier in both terminal conclusions. -/
theorem pack_test {f : ℝ → ℝ} (hf : Gaussian.IsTest f) :
    ∃ k : ℝ →ᵇ ℝ, (k : ℝ → ℝ) = f ∧ Gaussian.IsTest k := by
  let k : CompactlySupportedContinuousMap ℝ ℝ := ⟨⟨f,hf.1.continuous⟩,hf.2⟩
  exact ⟨k.toBoundedContinuousFunction,rfl,hf⟩

end Unified.Local16
