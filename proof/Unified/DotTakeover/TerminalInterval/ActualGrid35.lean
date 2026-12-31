import Unified.DotTakeover.TerminalInterval.StableEntry
import Unified.Laplace30.Line34Task
import DM34MeshTask

/- Physical single-start passage for the L35 terminal estimate.  Both sides
   use the same supplied marked noise, strip, regularization and cutoff. -/
noncomputable section
open MeasureTheory Set Filter
open Unified.Laplace30.DualOrder (physical_exists rows_of_tasks mesh_task)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval.Actual35
universe v

/-- The ordinary solution is chosen on N before forming both capped readings.
The strip in the resulting existential covers every active grid. -/
theorem capped (δ : Stable.Index) (γ : ℝ) : CappedReads.{v} δ γ := by
  intro Ω m P ip F c r N b a μ t ht
  obtain ⟨U,p⟩ := physical_exists (.marked N) b a
  obtain ⟨u,hu⟩ := p μ
  obtain ⟨S,ha,hS,hcap⟩ := rows_of_tasks (p.lineTask a ht) (mesh_task N b a t) μ
  exact ⟨U μ,u,S,ha,hu,hS,hcap⟩

/-- Remove the cutoff via the original L35 construction of the full mesh. -/
theorem oneGrid (δ : Stable.Index) (γ : ℝ) : StableMass.OneGrid.{v} δ γ :=
  grid_of_caps (capped.{v} δ γ)

end Unified.TerminalInterval.Actual35
end
