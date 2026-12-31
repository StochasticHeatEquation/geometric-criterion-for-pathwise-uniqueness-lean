import Unified.Laplace30.OrderSites
import Unified.Laplace30.GridKernel
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.Mesh
open Unified.Laplace30.Lattice
local instance : BorelSpace State := Theory15.stateBorel
set_option maxHeartbeats 820000

theorem width_match (k : ℕ) : width k = DualOrder.mesh k := by
  simp [width,DualOrder.mesh]

theorem sites_match (k : ℕ) : sites k = DualOrder.domain k := by
  simp [sites,DualOrder.domain,Theory12.sites]

theorem cell_match (k : ℕ) (i : ℤ) : cell k i = Theory12.tile (k+2) i := by
  simp only [cell,width_match,DualOrder.mesh,Theory12.tile,div_eq_mul_inv,one_mul]

theorem starts_match (k : ℕ) (μ : State) : starts k μ = DualOrder.start k μ := by
  funext i
  simp only [starts,cells,cell_match,width_match,DualOrder.start,DualOrder.cells]

theorem cone_match (k : ℕ) (x : Profile) :
    x ∈ cone (sites k) ↔ x ∈ DualOrder.Lattice.cone (DualOrder.domain k) := by
  rw [sites_match]
  rfl

theorem rebuild_match {k : ℕ} {x : Profile}
    (hx : x ∈ DualOrder.Lattice.cone (DualOrder.domain k)) :
    rebuild k x = DualOrder.reading k x := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  rw [rebuild,FiniteMeasure.toMeasure_sum,integral_finsetSum_measure
    (fun i _ => f.integrable (μ:=((x i).toNNReal • tile k i).toMeasure)),sites_match]
  change _ = Theory12.observe f (Theory12.cellMeasure (Nat.succ_pos (k+1)) (DualOrder.vector k x))
  rw [Theory12.observe_cell _ (DualOrder.vector k x) (fun i => hx i.val i.property) f,
    ← Finset.sum_attach (DualOrder.domain k)
      (fun i => ∫ y, f y ∂((x i).toNNReal • tile k i).toMeasure)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,NNReal.smul_def,
    Real.coe_toNNReal _ (hx _ i.property),smul_eq_mul,mul_comm]
  change (∫ y in cell k i.val, f y) * x i.val = _
  rw [cell_match]
  rfl

end Unified.Laplace30.Mesh
