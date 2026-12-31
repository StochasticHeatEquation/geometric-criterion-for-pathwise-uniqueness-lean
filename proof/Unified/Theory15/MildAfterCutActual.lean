import Unified.Theory15.MildAfterCutMain
import Unified.Theory15.MixedMassSuperActual

/- Original SchemePath entry points. The initial mass can be zero.
   No price for the random measure at the cut is imposed. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Theory15
open Local16.ClockRoot AfterCut

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {d : Driver P F a} {c : Scheme a}

theorem cut_equation (q : Local16.SchemePath d c γ μ X u) : d.Equation c γ μ X u := by
  cases d with
  | white W =>
    change WhitePath W c γ μ X u at q
    exact ⟨q.data,q.equation⟩
  | @marked δ D =>
    change MarkedPath D c γ μ X u at q
    exact ⟨q.data,q.equation⟩

theorem mild_after_cut (q : Local16.SchemePath d c γ μ X u) (r : ℝ≥0) (hr : r < 1) :
    ∃ M, Driven d r 1 (amplitude c γ u) M ∧ ∀ᵐ ω ∂P,
      (∃ h : MeasureTheory.MemLp (realField u ω) 2
          (slab r 1),
        h.toLp (realField u ω) = (∫ z, AfterCut.atom r 1 r z ∂(X r ω : Measure ℝ)) + M 1 ω) ∧
      realField u ω =ᵐ[slab r 1] fun p =>
        (∫ z, heatKernel (p.1-r) (p.2-z) ∂(X r ω : Measure ℝ)) + (M 1 ω) p :=
  AfterCut.unit (cut_equation q) r hr

theorem mild_on_interval (q : Local16.SchemePath d c γ μ X u)
    (r T : ℝ≥0) (_hr : r < T) : Formula d r T X u (amplitude c γ u) :=
  AfterCut.equation (cut_equation q) r T

theorem mild_on_short (q : Local16.SchemePath d c γ μ X u) (r h : ℝ≥0) :
    Formula d r (r+h) X u (amplitude c γ u) :=
  AfterCut.short (cut_equation q) r h

theorem white_mild_after_cut {W : WhiteNoise P F} {c : Scheme 2}
    (q : WhitePath W c γ μ X u) (r T : ℝ≥0) :
    ∃ M, (∃ (hp : Tail.Pred F (H r T (amplitude c γ u)))
      (hf : ∀ᵐ ω ∂P, Tail.clock 2 r T (H r T (amplitude c γ u)) ω ≠ ∞),
      Tail.Walsh W (AfterCut.basis r T) hp hf M) ∧
      ∀ᵐ ω ∂P, Represents r T X u M ω ∧ Prefix r T X u M ω :=
  AfterCut.equation (d:=.white W) (c:=c) (γ:=γ) (μ:=μ) (X:=X) (u:=u) ⟨q.data,q.equation⟩ r T

theorem marked_mild_after_cut {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {c : Scheme δ.val} (q : MarkedPath D c γ μ X u) (r T : ℝ≥0) :
    ∃ M, Tail.Jump (AfterCut.basis r T) D (H r T (amplitude c γ u)) r T univ M ∧
      ∀ᵐ ω ∂P, Represents r T X u M ω ∧ Prefix r T X u M ω :=
  AfterCut.equation (d:=.marked D) (c:=c) (γ:=γ) (μ:=μ) (X:=X) (u:=u)
    ⟨q.data,q.equation⟩ r T

theorem mild_before_upper_stop (q : Local16.SchemePath d c γ μ X u) {r T : ℝ≥0}
    {M : ℝ≥0 → Ω → E r T} (j : Driven d r T (amplitude c γ u) M) (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, realField u ω =ᵐ[slab r (min (τ ω) T)] fun p =>
      (∫ z, heatKernel (p.1-r) (p.2-z) ∂(X r ω : Measure ℝ)) +
        (M (min (τ ω) T) ω) p :=
  AfterCut.stopped (cut_equation q) j τ

theorem mild_after_cut_bounds (q : Local16.SchemePath d c γ μ X u) {B : ℝ≥0} (hB : μ.mass ≤ B) :
    (∀ r T, Formula d r T X u (amplitude c γ u)) ∧
    MildRead d μ X u (amplitude c γ u) ∧
    RegularizedBounds.Bounds P F a γ B μ X u (amplitude c γ u) ∧
    Local16.OriginalTerminal d μ X (amplitude c γ u) :=
  ⟨AfterCut.equation (cut_equation q),regularized_mild q,Local16.regularized_bounds q hB⟩

end Unified.Theory15

set_option pp.fullNames true
#check @Unified.Theory15.cut_equation
#print axioms Unified.Theory15.cut_equation
#check @Unified.Theory15.mild_after_cut
#print axioms Unified.Theory15.mild_after_cut
#check @Unified.Theory15.mild_on_interval
#print axioms Unified.Theory15.mild_on_interval
#check @Unified.Theory15.mild_on_short
#print axioms Unified.Theory15.mild_on_short
#check @Unified.Theory15.white_mild_after_cut
#print axioms Unified.Theory15.white_mild_after_cut
#check @Unified.Theory15.marked_mild_after_cut
#print axioms Unified.Theory15.marked_mild_after_cut
#check @Unified.Theory15.mild_before_upper_stop
#print axioms Unified.Theory15.mild_before_upper_stop
#check @Unified.Theory15.mild_after_cut_bounds
#print axioms Unified.Theory15.mild_after_cut_bounds
#check @Unified.Theory15.regularized_mild
#print axioms Unified.Theory15.regularized_mild
#check @Unified.Local16.regularized_bounds
#print axioms Unified.Local16.regularized_bounds
#check @Unified.Local16.white_regularized_bounds
#print axioms Unified.Local16.white_regularized_bounds
#check @Unified.Local16.marked_regularized_bounds
#print axioms Unified.Local16.marked_regularized_bounds

#print Unified.Local16.SchemePath
#print SHEClosed.Actual.Tight.Series.WhitePath
#print SHEClosed.Actual.Tight.Series.MarkedPath
#print SHEClosed.Actual.amplitude
