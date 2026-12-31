import Unified.Laplace30.OrderDualDynkin
import Unified.Laplace30.OrderOccupation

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

/-- Exact arbitrary-cutoff constructor. This is not cutoff n. -/
def model_at_cutoff_R2 (hκ : Represents κ ξ α γ) (hl : 0 < l)
    (ha : 1 < α) (heps : 0 < ε) (e : Profile)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) : Model D :=
  ⟨l,ε,α,hl,heps,ha,e,he,κ,hκ.above heps⟩

/-- B1: arbitrary cutoff symbol difference equals exactly the removed
positive mark contribution; no small-cutoff asymptotic. -/
theorem arbitrary_cutoff_symbol_R2 (hκ : Represents κ ξ α γ)
    (ε : ℝ) (x : ℝ) (hx : 0 ≤ x) :
    (Unified.Laplace30.rate ξ α γ x -
      (∫ z in Ici ε, Unified.Laplace30.psi x z ∂κ) =
      ∫ z in Iio ε, Unified.Laplace30.psi x z ∂κ) ∧
    0 ≤ Unified.Laplace30.rate ξ α γ x -
      ∫ z in Ici ε, Unified.Laplace30.psi x z ∂κ := by
  obtain ⟨hi,he⟩ := hκ.identity x hx
  have h : Unified.Laplace30.rate ξ α γ x -
      (∫ z in Ici ε, Unified.Laplace30.psi x z ∂κ) =
      ∫ z in Iio ε, Unified.Laplace30.psi x z ∂κ := by
    rw [← he, ← setIntegral_compl measurableSet_Ici hi, compl_Ici]
  exact ⟨h, h.symm ▸ integral_nonneg (Unified.Laplace30.psi_nonneg x)⟩

end Unified.Laplace30.DualOrder.Lattice
#print axioms Unified.Laplace30.DualOrder.Lattice.model_at_cutoff_R2
#print axioms Unified.Laplace30.DualOrder.Lattice.arbitrary_cutoff_symbol_R2
