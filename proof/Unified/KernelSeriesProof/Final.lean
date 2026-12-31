import Unified.KernelSeriesProof.MassBound
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.KernelSeriesProof

/-- Exact original complex power-series kernel, its real majorant and
the requested 5/3 integral constant. No additional spectral hypothesis. -/
theorem kernel_series_bound (τ q : ℂ) (hτ : 0 < τ.re) (hq : ‖q‖ < 1) :
    (∀ s > 0,
      HasSum (fun n : ℕ => Ring.choose (q + ↑(n+1)-1) (n+1) * kernelArg τ s ^ (n+1)) (kernel τ q s) ∧
      ‖kernel τ q s‖ ≤ (1-Real.exp (-s*τ.re)) ^ (-‖q‖) - 1) ∧
    IntegrableOn (majorant τ.re ‖q‖) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), majorant τ.re ‖q‖ s) ≤ 5*‖q‖/(3*(1-‖q‖)*τ.re) := by
  refine ⟨fun s hs => ⟨kernel_series hτ q hs,?_⟩,majorant_mass_bound hτ (norm_nonneg _) hq⟩
  have h := kernel_majorant hτ q hs
  unfold majorant at h
  rw [show -s*τ.re = -τ.re*s by ring]
  exact h

end Unified.KernelSeriesProof
#print axioms Unified.KernelSeriesProof.kernel_series_bound
