import DM34Rows
import Unified.Laplace30.OrderSides

/-! L34 split 4. No line, flux, Dynkin or convergence hypothesis enters
the construction of the seven fields of MeshRow34. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder
open Unified.Stable Theory12 Theory12.DC30
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
set_option maxHeartbeats 1500000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {γ : ℝ}

theorem mesh_task (N : MarkedPRM a P F) (b : Fixed a.val) (ok : Admissible a.val γ)
    (T : ℝ≥0) : MeshTask N b ok T := by
  intro S hS μ k
  have hK : 0 < (k:ℝ)+1 := by positivity
  choose Y hy sz using fun n : ℕ => Mesh.capped N (jumpModel b ok n) (T+T) hK
    (seed (n+2) μ.toMeasure)
  let u : ℕ → ℝ≥0 → Ω → ℝ → ℝ
    | 0 => fun _ _ _ => 0
    | n+1 => Mesh.meshField (Y n)
  have pn (n : ℕ) : PredictableField F (u n) := by
    cases n with
    | zero => exact measurable_const
    | succ n => exact Mesh.mesh_pred (hy n) (Nat.succ_pos (n+1))
  have j (n : ℕ) : MemLp (frame T (u n)) 2 (planeNoise P) := by
    cases n with
    | zero =>
      have e : frame T (u 0) = 0 := by ext z; simp [frame_value,u]
      rw [e]
      exact MemLp.zero
    | succ n => exact Mesh.mesh_mem (hy n) (Nat.succ_pos (n+1)) (sz n)
  exact ⟨⟨Y,hy,u,pn,j,
    fun n => Mesh.grid_row (hy n) (sz n) hK (hS.2.2 n) b.interval.convex,
    fun n g => Mesh.mesh_read (hy n) (sz n) hK (hS.2.2 n) b.interval.convex g⟩⟩

end Unified.Laplace30.DualOrder
