import Unified.Laplace30.G04CutoffB4R3

/-! B1--B5, source-only. V8 lattice-cutoff-comparison with every real
positive epsilon and every representing kappa. Deterministic symbol,
physical occupation and final sign wrapper only; L34 retains the
actual forward Evolution proof. Pending Lean replay. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Theory14.Dual (Model)
open SHEUnified.R3 (Start)
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Unified.Laplace30.DualOrder.Lattice

variable {D : Finset ℤ} {ξ γ α ε l : ℝ} {κ : Measure ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {X : Profile → ℝ → Ω → Profile}

/-- B5: exact original expectation difference, with literal original
R = l H sum_i e_i w_i^alpha (A-A_epsilon)(u_i).
The genuine forward Evolution is the single remaining L34 interface;
the original arbitrary dual generator is supplied below. -/
theorem arbitrary_cutoff_comparison_R2 {L : Model D}
    (hξ : 0 < ξ) (ha' : L.α ≤ 2) (hg : 1/L.α ≤ γ) (hu : γ < 1)
    (ht : 0 < T) (hκ : Represents L.κ ξ L.α γ)
    (hX : Evolution P D L.l ξ γ L.α L.e T X) (f : Start D)
    (V W : Family L) (hV : Strong L V W) (x : Profile) (hx : x ∈ cone D) :
    let R := ∫ t in (0:ℝ)..(T:ℝ), ∫ z, meshRemainder L ξ γ (X x t z.1)
      (dualPath L f V ((T:ℝ)-t) z.2) ∂P.prod (Q L)
    forward P D L.l T X f.val x - dualValue L T f V x = R ∧ 0 ≤ R := by
  intro R
  have c := comparison_of_dynamics ha' hξ hg hu ht hκ hX f
    (dual_dynamics hξ ha' hg hu hκ T f)
  obtain ⟨_,he,hn⟩ := arbitrary_occupation_read_R2 hξ ha' hg hu hκ hX f V W hV x hx
  refine ⟨?_,?_⟩
  · simpa only [defect_eq,dualPath,R] using compare_dualValue c hV hx
  · have hread : 0 ≤ ∫ t in (0:ℝ)..(T:ℝ), ∫ z, defect L ξ γ (X x t z.1)
        (dualPath L f V ((T:ℝ)-t) z.2) ∂P.prod (Q L) := he ▸ hn
    simpa only [defect_eq,R] using hread

end Unified.Laplace30.DualOrder.Lattice
#print axioms Unified.Laplace30.DualOrder.Lattice.arbitrary_cutoff_comparison_R2
