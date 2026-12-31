import Unified.Local16.RegBoundsActual
import Unified.Theory15.MixedMassSuperMild

/- The repository's named paths provide exactly the weak equation and
   the admissible range. There is no initial mass lower bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude)
open SHEClosed.Conditional (Scheme)
namespace Unified.Theory15
open Local16.ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem white_mild {W : WhiteNoise P F} {c : Scheme 2} (q : WhitePath W c γ μ X u) :
    MildRead (.white W) μ X u (amplitude c γ u) :=
  equation_mild (d:=.white W) (c:=c) (X:=X) ⟨q.data,q.equation⟩

theorem marked_mild {δ : Stable.Index} {D : Stable.MarkedPRM δ P F} {c : Scheme δ.val}
    (q : MarkedPath D c γ μ X u) :
    MildRead (.marked D) μ X u (amplitude c γ u) :=
  equation_mild (d:=.marked D) (c:=c) (X:=X) ⟨q.data,q.equation⟩

theorem regularized_mild {d : Driver P F a} {c : Scheme a} (q : Local16.SchemePath d c γ μ X u) :
    MildRead d μ X u (amplitude c γ u) := by
  cases d with
  | white W => exact white_mild (W:=W) (c:=c) q
  | @marked δ D => exact marked_mild (D:=D) (c:=c) q

theorem regularized_mass_budget {d : Driver P F a} {c : Scheme a}
    (q : Local16.SchemePath d c γ μ X u) (T : ℝ≥0) :
    MassBudget P T μ u := (regularized_mild q).budget T

/- These downstream corollaries invoke the already checked bounds theorem.
   None occurs in the local-martingale or MassBudget derivation. -/
variable {B : ℝ≥0}

theorem regularized_mild_bounds {d : Driver P F a} {c : Scheme a}
    (q : Local16.SchemePath d c γ μ X u) (hB : μ.mass ≤ B) :
    MildRead d μ X u (amplitude c γ u) ∧
    RegularizedBounds.Bounds P F a γ B μ X u (amplitude c γ u) ∧
    Local16.OriginalTerminal d μ X (amplitude c γ u) :=
  ⟨regularized_mild q, Local16.regularized_bounds q hB⟩

theorem white_mild_bounds {W : WhiteNoise P F} {c : Scheme 2}
    (q : WhitePath W c γ μ X u) (hB : μ.mass ≤ B) :
    MildRead (.white W) μ X u (amplitude c γ u) ∧
    RegularizedBounds.Bounds P F 2 γ B μ X u (amplitude c γ u) ∧
    RegularizedBounds.WhiteTerminal W μ X (amplitude c γ u) :=
  ⟨white_mild q, Local16.white_regularized_bounds q hB⟩

theorem marked_mild_bounds {δ : Stable.Index} {D : Stable.MarkedPRM δ P F} {c : Scheme δ.val}
    (q : MarkedPath D c γ μ X u) (hB : μ.mass ≤ B) :
    MildRead (.marked D) μ X u (amplitude c γ u) ∧
    RegularizedBounds.Bounds P F δ.val γ B μ X u (amplitude c γ u) ∧
    RegularizedBounds.JumpTerminal D μ X (amplitude c γ u) :=
  ⟨marked_mild q, Local16.marked_regularized_bounds q hB⟩

open Unified.Local18.Focus (focus)

/-- The original finite-measure path can be used directly in the
    scaled observation window. The initial mass itself is a valid bound. -/
theorem scheme_focus_window {d : Driver P F a} {c : Scheme a}
    (q : Local16.SchemePath d c γ μ X u) {v r : ℝ} {A : Set ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (k : ℝ) (ha : MeasurableSet A) :
    Integrable (fun ω => ∫ y in A, heatKernel r y
      ∂(focus v k 0 (X (1-v).toNNReal ω) : Measure ℝ)) P ∧
    (∫ ω, (∫ y in A, heatKernel r y ∂(focus v k 0 (X (1-v).toNNReal ω) : Measure ℝ)) ∂P) =
      v^(-k) * ∫ x, (∫ z in (fun z : ℝ => z / Real.sqrt v) ⁻¹' A,
        heatKernel (1-v) (z-x) * heatKernel (r*v) z) ∂(μ : Measure ℝ) :=
  (Local16.regularized_bounds q (le_refl μ.mass)).1.heat.focus_window hv hr k ha

end Unified.Theory15

set_option pp.fullNames true
#check @Unified.Theory15.white_mild
#print axioms Unified.Theory15.white_mild
#check @Unified.Theory15.marked_mild
#print axioms Unified.Theory15.marked_mild
#check @Unified.Theory15.regularized_mild
#print axioms Unified.Theory15.regularized_mild
#check @Unified.Theory15.regularized_mass_budget
#print axioms Unified.Theory15.regularized_mass_budget
#check @Unified.Theory15.regularized_mild_bounds
#print axioms Unified.Theory15.regularized_mild_bounds
#check @Unified.Theory15.white_mild_bounds
#print axioms Unified.Theory15.white_mild_bounds
#check @Unified.Theory15.marked_mild_bounds
#print axioms Unified.Theory15.marked_mild_bounds
#check @Unified.Theory15.scheme_focus_window
#print axioms Unified.Theory15.scheme_focus_window
#check @Unified.Local16.regularized_bounds
#print axioms Unified.Local16.regularized_bounds
#check @Unified.Local16.white_regularized_bounds
#print axioms Unified.Local16.white_regularized_bounds
#check @Unified.Local16.marked_regularized_bounds
#print axioms Unified.Local16.marked_regularized_bounds
#check @RegularizedBounds.Heat.focus_window
#print axioms RegularizedBounds.Heat.focus_window
