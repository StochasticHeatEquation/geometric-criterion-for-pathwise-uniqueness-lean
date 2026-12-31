import Unified.Laplace30.ActualAverage
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.ShortTransfer
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}


open MarkedGrid (payoff_cont payoff_norm gridAverage)
variable {a : RootAux.Admissible α γ} {g : ℝ →ᵇ ℝ}

theorem physical_tests (y : DualOrder.ActualGrids Y d B a)
    (p : DualOrder.Physical d B γ U) (ht : 0 < T)
    (r : DualOrder.ReadingTasks T U d B a) :
    DualOrder.GridPass P U T Y := by
  apply (y.evolution ht).pass
  cases d with
  | white W => exact DualOrder.white_read_actual a ht p Y y
  | @marked δ N => exact DualOrder.MarkedGrids.probes y ht (DualOrder.rows_of_tasks r.1 r.2)

theorem r3_product_at (p : DualOrder.Physical d B γ U) (ht : 0 < T)
    (r : DualOrder.ReadingTasks T U d B a) :
    ProductAt.{u} γ T B := by
  obtain ⟨Y,y⟩ := DualOrder.physical_grids d B a
  have gr := physical_tests y p ht r
  refine ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,d,U,p,?_⟩
  intro f cf _ L hf μ ν
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f cf L
    (fun x => (Real.norm_of_nonneg (hf.nonneg x)).le.trans (hf.bound x))
  let w : State →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (payoff g) (payoff_cont g) 1 (payoff_norm hf.nonneg)
  have h (ρ : State) : Tendsto (fun n => gridAverage P Y g T n ρ) atTop
      (𝓝 (DualOrder.value (DualOrder.laws P U T) f ρ)) := by
    have hf' : DualOrder.Test f L := ⟨hf.measurable,hf.nonneg,hf.bound⟩
    rw [DualOrder.law_value (U:=U) ht (p.heat ρ) hf']
    exact gr.bounded_limit w ρ
  refine le_of_tendsto_of_tendsto' ((h μ).mul (h ν)) (h (μ+ν)) ?_
  intro n
  exact actual_average_product y ht n (g:=g) hf.nonneg μ ν

theorem r3_borel (p : DualOrder.Physical d B γ U) (ht : 0 < T)
    (r : DualOrder.ReadingTasks T U d B a)
    (hs : SchemeTerminal.{u} (ofFixed B) γ T K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    value K f μ * value K f ν ≤ value K f (μ+ν) := by
  have h : SmallProduct K L (mass ν+1) := small_of_product a (r3_product_at p ht r) hs
  exact h.extend_test hs a ht hf μ ν (lt_add_one _)

end Unified.Laplace30.ShortTransfer
