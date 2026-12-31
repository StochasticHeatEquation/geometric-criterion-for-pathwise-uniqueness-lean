import DM34MeshTask

/-! Integration checks on the full untruncated families. Only this file
takes the independent continuum row as an input. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Laplace30.DualOrder
open Unified.Stable Theory12.DC30
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {N : MarkedPRM a P F} {γ : ℝ} {b : Fixed a.val}
    {ok : Admissible a.val γ} {T : ℝ≥0} {V : FiniteMeasure ℝ → Paths.Process Ω}

theorem rows_from_line (line : LineTask N b ok T V) : MarkedRows N b ok V T :=
  rows_of_tasks line (mesh_task N b ok T)

theorem joint_from_line (line : LineTask N b ok T V) (ht : 0 < T)
    {Y : GridFamily Ω} (hY : MarkedGrids N b ok Y)
    {ι : Type*} [Countable ι] (μ : ι → FiniteMeasure ℝ)
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E} (hc : Continuous ψ) :
    TendstoInMeasure P (fun n ω => ψ (fun i => Theory12.DC30.terminal (gridAt Y T (μ i)) n ω)) atTop
      (fun ω => ψ (fun i => V (μ i) T ω)) := by
  obtain ⟨S,hS⟩ := strips_for b ok T
  choose Z hz eq using fun i => hY.at_start (μ i) T
  have hv := marked_joint_capped (μ₀ := μ) (B := Z) (V := fun i => V (μ i) T)
    (N := N) (ha := b.interval.convex) ht hS.2.2 hz
    (fun i k => matching_rows.mpr
      ⟨line S hS (μ i) k,mesh_task N b ok T S hS (μ i) k⟩) hc
  simp only [eq]
  exact hv

theorem grids_and_limit (line : LineTask N b ok T V) (ht : 0 < T)
    {ι : Type*} [Countable ι] (μ : ι → FiniteMeasure ℝ)
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E} (hc : Continuous ψ) :
    ∃ Y : GridFamily Ω, MarkedGrids N b ok Y ∧
      TendstoInMeasure P (fun n ω => ψ (fun i => Theory12.DC30.terminal (gridAt Y T (μ i)) n ω)) atTop
        (fun ω => ψ (fun i => V (μ i) T ω)) := by
  obtain ⟨Y,hY⟩ := marked_grids_exist N b ok
  exact ⟨Y,hY,joint_from_line line ht hY μ hc⟩

end Unified.Laplace30.DualOrder
