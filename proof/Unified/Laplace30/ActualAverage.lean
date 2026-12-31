import Unified.Laplace30.OrderPhysicalInput
import Unified.Laplace30.MarkedClosed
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


open DualOrder (ActualGrids domain vector cellTest start)
open DualOrder.Lattice (terminalLaw finiteValue coords)
open MarkedGrid (gridAverage)
variable {a : RootAux.Admissible α γ} {g : ℝ →ᵇ ℝ}

/-- Restrict the uncut initial profile to the finite orthant. The
physical law is invariant under the change outside the active box. -/
theorem profile_law (y : ActualGrids Y d B a) (k : ℕ) (T : ℝ≥0)
    {x : DualOrder.Lattice.Profile} (hx : x ∈ DualOrder.Lattice.cone (domain k)) :
    terminalLaw P (domain k) T (Y k) (vector k x) =
      P.map (fun ω => coords (domain k) (Y k x T ω)) := by
  have hn : 0 ≤ vector k x := fun i => hx i.val i.property
  cases d with
  | white W =>
    change DualOrder.AllWhite W B γ Y at y
    obtain ⟨μ,Z,J,he,hz,eq⟩ := y k x hx
    rw [eq,DualOrder.read_cells]
    exact y.law a T hn he hz
  | @marked δ N =>
    change DualOrder.MarkedGrids N B a Y at y
    obtain ⟨Z,hz,eq⟩ := y k x hx
    rw [eq,DualOrder.read_cells]
    exact y.law T hn hz

theorem average_as_finite (y : ActualGrids Y d B a) (ht : 0 < T)
    (k : ℕ) (hg : ∀ x, 0 ≤ g x) (μ : State) :
    gridAverage P Y g T k μ =
      finiteValue (terminalLaw P (domain k) T (Y k)) (DualOrder.mesh k)
        (vector k (cellTest k g hg).val) (vector k (start k μ)) := by
  have e := y.evolution ht
  have m : Measurable (fun ω => coords (domain k) (Y k (start k μ) T ω)) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp
      (e.meas k _ (DualOrder.start_nonneg k μ))
  let f := (cellTest k g hg).val
  have c : Continuous (fun z : DualOrder.Lattice.Vector (domain k) =>
      Real.exp (-DualOrder.mesh k * ∑ i : domain k, vector k f i * z i)) := by fun_prop
  rw [finiteValue,profile_law y k T (DualOrder.start_nonneg k μ),
    integral_map m.aemeasurable c.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [((e k).law _ (DualOrder.start_nonneg k μ)).positive T
    ⟨T.coe_nonneg,le_rfl⟩] with ω hw
  let x := Y k (start k μ) T ω
  change DualOrder.payoff g (DualOrder.reading k x) =
    Real.exp (-DualOrder.mesh k * ∑ i : domain k, vector k f i * coords (domain k) x i)
  rw [← DualOrder.read_cell k g hg x hw]
  have q : (∑ i : domain k, vector k f i * coords (domain k) x i) =
      ∑ i ∈ domain k, x i * f i := by
    rw [← Finset.sum_attach (domain k) (fun i => x i * f i)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Theory13.laplace,q,neg_mul]

/-- The original finite dual result selects a version before all
parameters. Transfer its product to any supplied physical family. -/
theorem actual_average_product (y : ActualGrids Y d B a) (ht : 0 < T)
    (k : ℕ) (hg : ∀ x, 0 ≤ g x) (μ ν : State) :
    gridAverage P Y g T k μ * gridAverage P Y g T k ν ≤ gridAverage P Y g T k (μ+ν) := by
  obtain ⟨Z,z,h⟩ := DualOrder.lattice_dual_proof d B a
  let f := vector k (cellTest k g hg).val
  have hf : 0 ≤ f := fun i => (cellTest k g hg).property i.val i.property
  have hn (ρ : State) : 0 ≤ vector k (start k ρ) :=
    fun i => DualOrder.start_nonneg k ρ i.val i.property
  have eq (ρ : State) : gridAverage P Y g T k ρ =
      finiteValue (terminalLaw P (domain k) T (Z k)) (DualOrder.mesh k) f (vector k (start k ρ)) := by
    rw [average_as_finite y ht k hg ρ,finiteValue,finiteValue,y.law z k T (hn ρ)]
  have add : vector k (start k (μ+ν)) = vector k (start k μ) + vector k (start k ν) := by
    rw [show start k (μ+ν) = start k μ + start k ν from DualOrder.cells_add _ _ _ _]
    rfl
  rw [eq,eq,eq,add]
  exact ((h T ht k).2 f hf).2 _ _ (hn μ) (hn ν)

end Unified.Laplace30.ShortTransfer
