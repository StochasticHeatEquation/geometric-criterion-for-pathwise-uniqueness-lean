import Unified.Laplace30.G04CutoffB1R2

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

/-- B2: deterministic pointwise nonnegative defect and finite bound
on the nonnegative lattice cone. The existing L22 envelope applies
to arbitrary representation and cutoff, not only cutoff n. -/
theorem arbitrary_defect_budget_R2 {L : Model D}
    (hξ : 0 < ξ) (ha' : L.α ≤ 2) (hg : 1/L.α ≤ γ) (hu : γ < 1)
    (hκ : Represents L.κ ξ L.α γ) {u w : Profile}
    (hu₀ : u ∈ cone D) (hw₀ : w ∈ cone D) :
    0 ≤ defect L ξ γ u w ∧
      defect L ξ γ u w ≤ Theory13.DC30.budget D L.l ξ γ L.α := by
  have ha₀ := (zero_lt_one.trans L.hα).le
  have hg₀ := (div_nonneg zero_le_one ha₀).trans hg
  have rep : Theory13.DC30.Represents L.κ ξ γ L.α := fun r hr =>
    ⟨(hκ.identity r hr).1,(hκ.identity r hr).2.symm⟩
  refine ⟨defect_nonneg (ξ:=ξ) (γ:=γ) L
    (fun r hr => (arbitrary_cutoff_symbol_R2 hκ L.ε r hr).2) hu₀ hw₀,?_⟩
  exact (Theory13.DC30.defect_bound (ε:=L.ε) L.hl ha₀ ha' hξ hg₀ hu.le
    L.binary rep hu₀ hw₀).2

end Unified.Laplace30.DualOrder.Lattice
#print axioms Unified.Laplace30.DualOrder.Lattice.arbitrary_defect_budget_R2
