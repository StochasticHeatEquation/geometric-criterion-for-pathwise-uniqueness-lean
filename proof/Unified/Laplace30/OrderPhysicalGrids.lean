import Unified.Laplace30.OrderWhiteCutoff
import Unified.Laplace30.OrderMarkedOriginal

/-! Original finite-system result with the supplied physical noise.
Only the choice of a strong version is existential. It precedes all
initial data, test vectors, times and representing measures. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Theory14.Dual (Model)
open SHEUnified.R3 (Start)
open scoped NNReal ENNReal
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Theory12 (zeroOutside)
open Unified.Laplace30.DualOrder.Lattice (Profile cone CutoffConclusion LocalForward
  finiteValue terminalLaw forward evolution_propagate vector_mem)
set_option maxHeartbeats 540000
universe u v

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {α γ : ℝ} {T S : ℝ≥0} {d : Driver P F α} {e : Driver Q G α}
    {b : Fixed α} {a : Admissible α γ} {Y : GridFamily Ω} {Z : GridFamily Λ}

def ActualGrids (Y : GridFamily Ω) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _,.white W,b,_ => AllWhite W b γ Y
  | _,.marked N,b,a => MarkedGrids N b a Y

theorem physical_grids (d : Driver P F α) (b : Fixed α) (a : Admissible α γ) :
    ∃ Y, ActualGrids Y d b a := by
  cases d with
  | white W => exact all_white_exists W b a
  | marked N => exact marked_grids_exist N b a

theorem ActualGrids.evolution (h : ActualGrids Y d b a) (ht : 0 < T) :
    GridEvolution P b γ T Y := by
  cases d with
  | white W => exact AllWhite.actual_evolution h a ht
  | marked N => exact MarkedGrids.actual_evolution h T

theorem ActualGrids.local_forward (h : ActualGrids Y d b a)
    (k : ℕ) (ht : 0 < T) (L : Model (domain k)) (hl : L.l = mesh k)
    (hd : L.α = α) (he : ∀ i ∈ domain k, L.e i = activity b.A k i) :
    LocalForward P F L b.ξ γ T (Y k) := by
  cases d with
  | white W => exact AllWhite.local_forward h a k ht L hl hd he
  | marked N => exact MarkedGrids.local_forward h k T L hl hd he

theorem ActualGrids.cutoff (h : ActualGrids Y d b a)
    (k : ℕ) (ht : 0 < T) (L : Model (domain k)) (hl : L.l = mesh k)
    (hd : L.α = α) (he : ∀ i ∈ domain k, L.e i = activity b.A k i)
    (hr : Represents L.κ b.ξ L.α γ) : CutoffConclusion P L b.ξ γ T (Y k) :=
  (h.local_forward k ht L hl hd he).cutoff (hd.trans_le a.upper) b.pos
    (hd.symm ▸ a.power) a.sub ht hr

theorem ActualGrids.propagate (h : ActualGrids Y d b a) (q : ActualGrids Z e b a)
    (k : ℕ) (ht : 0 < T) (hs : 0 < S) (f : Start (domain k))
    {x y : Profile} (hx : x ∈ cone (domain k)) (hy : y ∈ cone (domain k)) :
    let X := Y k
    let H := forward Q (domain k) (mesh k) S (Z k) f.val
    ConvexOn ℝ (cone (domain k)) H ∧
    Integrable (fun z => H (X x T z.1 + X y T z.2)) (P.prod P) ∧
      Integrable (fun z => H (X (x+y) T z)) P ∧
      (∫ z, H (X x T z.1 + X y T z.2) ∂P.prod P) ≤ ∫ z, H (X (x+y) T z) ∂P :=
  evolution_propagate (mesh_pos k) b.pos a (activity_binary b.A k) ht hs
    (h.evolution ht k) (q.evolution hs k) f hx hy

theorem lattice_dual_proof (d : Driver P F α) (b : Fixed α) (a : Admissible α γ) :
    ∃ Y, ActualGrids Y d b a ∧ ∀ (T : ℝ≥0), 0 < T → ∀ k : ℕ,
      (∀ (L : Model (domain k)), L.l = mesh k → L.α = α →
        (∀ i ∈ domain k, L.e i = activity b.A k i) →
        Represents L.κ b.ξ L.α γ → CutoffConclusion P L b.ξ γ T (Y k)) ∧
      (∀ f : Lattice.Vector (domain k), 0 ≤ f →
        let H := finiteValue (terminalLaw P (domain k) T (Y k)) (mesh k) f
        ConvexOn ℝ (Ici (0 : Lattice.Vector (domain k))) H ∧
          ∀ x y : Lattice.Vector (domain k), 0 ≤ x → 0 ≤ y → H x * H y ≤ H (x+y)) := by
  obtain ⟨Y,hY⟩ := physical_grids d b a
  exact ⟨Y,hY,fun T ht k => ⟨hY.cutoff k ht,(hY.evolution ht).finite a ht k⟩⟩

end Unified.Laplace30.DualOrder
