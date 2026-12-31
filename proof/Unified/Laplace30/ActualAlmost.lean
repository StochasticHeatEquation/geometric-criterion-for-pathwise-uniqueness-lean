import Unified.Laplace30.ActualAverage
import Unified.Laplace30.SplitAlmost
import Unified.Laplace30.RightLaw
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

variable {ok : RootAux.Admissible a.val γ} {H : ℝ≥0}

/-- First pass the lattice product to each of three terminal values at
a common good time. Then approach the original observation time strictly
from above, using right continuity, even at an actual jump. -/
theorem almost_product (hH : T < H)
    (p : DualOrder.Physical (.marked D) b γ U)
    (h : ReadAlmost D b ok T H U) (hg : ∀ x, 0 ≤ g x) (μ ν : State) :
    (∫ ω, payoff g (U μ T ω) ∂P) * (∫ ω, payoff g (U ν T ω) ∂P) ≤
      ∫ ω, payoff g (U (μ+ν) T ω) ∂P := by
  let ρ : Fin 3 → State := ![μ,ν,μ+ν]
  obtain ⟨Y,z⟩ := DualOrder.physical_grids (.marked D) b ok
  have good : ∀ᵐ t : ℝ ∂volume, ∀ i : Fin 3, t ∈ Ioo (T:ℝ) (H:ℝ) →
      SingleRead D b ok t.toNNReal (ρ i) (U (ρ i) t.toNNReal) :=
    ae_all_iff.mpr fun i => h (ρ i)
  obtain ⟨s,hs,he⟩ := after_times (NNReal.coe_lt_coe.mpr hH) good
  have ht (j : ℕ) : 0 < (s j).toNNReal :=
    Real.toNNReal_pos.mpr (T.coe_nonneg.trans_lt (hs j).1.1)
  have h₁ (j : ℕ) (i : Fin 3) :=
    limit_one (D:=D) (b:=b) (ok:=ok) (Y:=Y) (Z:=U (ρ i)) z (ht j) ((hs j).2 i (hs j).1) hg
  have h₂ (i : Fin 3) : Tendsto (fun j => ∫ ω, payoff g (U (ρ i) (s j).toNNReal ω) ∂P)
      atTop (𝓝 (∫ ω, payoff g (U (ρ i) T ω) ∂P)) := by
    obtain ⟨v,hv⟩ := p (ρ i)
    exact right_law (d:=.marked D) (B:=b) hv he hg
  refine le_of_tendsto_of_tendsto' ((h₂ 0).mul (h₂ 1)) (h₂ 2) ?_
  intro j
  refine le_of_tendsto_of_tendsto' ((h₁ j 0).mul (h₁ j 1)) (h₁ j 2) ?_
  intro n
  exact ShortTransfer.actual_average_product z (ht j) n hg μ ν

theorem almost_small {L M : ℝ} (hH : T < H)
    (p : DualOrder.Physical (.marked D) b γ U)
    (h : ReadAlmost D b ok T H U)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) :
    SmallProduct K L M := by
  intro f hf cf _ _ _ μ ν _ _ _ _
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f cf L
    (fun x => (Real.norm_of_nonneg (hf.nonneg x)).le.trans (hf.bound x))
  change value K g μ * value K g ν ≤ value K g (μ+ν)
  rw [physical_value (μ:=μ) ok hs p,physical_value (μ:=ν) ok hs p,
    physical_value (μ:=μ+ν) ok hs p]
  exact almost_product hH p h hf.nonneg μ ν

theorem almost_borel (ht : 0 < T) (hH : T < H)
    (p : DualOrder.Physical (.marked D) b γ U)
    (l : LineAlmost D b ok T H U) (c : MeshAlmost D b ok T H)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    value K f μ * value K f ν ≤ value K f (μ+ν) := by
  have hp : SmallProduct K L (mass ν+1) := almost_small hH p (read_almost l c) hs
  exact hp.extend_test hs ok ht hf μ ν (lt_add_one _)

end Unified.Laplace30.MarkedGrid
