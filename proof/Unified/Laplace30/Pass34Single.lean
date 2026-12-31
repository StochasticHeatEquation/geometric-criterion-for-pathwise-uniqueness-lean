import Unified.Laplace30.Pass34Flow

/-! The single-start physical statement suffices, even if the choice
of strong versions depends on the start and on the observation time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Pass
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Theory12 (sites seed SiteEquation zeroOutside cellMeasure)
open Theory12.DC30 (horizon horizon_pos horizon_cofinal)
open Unified.Laplace30.DualOrder.Lattice (Profile cone vector_mem)
set_option maxHeartbeats 460000
universe u v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {α γ : ℝ} {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}
    {Y : GridFamily Ω} {k : ℕ} {x y : Theory11.State (domain k)}
    {X Z : Ω → Theory11.Path (domain k)}


open Theory12 (observe probe)
open Theory12.DC30 (Tests)
open Local16 (SchemePath)
attribute [local instance] Theory15.stateBorel Local16.Strong.Stamp.state_polish
variable {U : State → Paths.Process Ω} {T : ℝ≥0}

def SingleRead (d : Driver P F α) (b : Fixed α) (a : Admissible α γ) (T : ℝ≥0) : Prop :=
  ∀ μ : State, ∃ (X : Paths.Process Ω) (u : Paths.Field Ω)
    (Z : (k : ℕ) → Ω → Theory11.Path (sites (k+2))),
    SchemePath d b.scheme γ μ X u ∧
    (∀ k, Solves (seed (k+2) μ) (Z k) d b a) ∧
    Tests P (fun k ω => Z k ω T) (X T)

theorem single_of_grids (g : ActualGrids Y d b a) (p : Physical d b γ U)
    (z : GridPass P U T Y) : SingleRead d b a T := by
  intro μ
  obtain ⟨u,h⟩ := p μ
  exact ⟨U μ,u,fun k => path Y k (start k μ),h,fun k => realizes_seed g k μ,z.probes μ⟩

theorem SingleRead.to_grid (s : SingleRead d b a T) (g : ActualGrids Y d b a)
    (p : Physical d b γ U) (ht : 0 < T) : GridPass P U T Y := by
  apply (g.evolution ht).pass
  intro μ j
  obtain ⟨X,u,Z,h,r,q⟩ := s μ
  obtain ⟨v,hv⟩ := p μ
  have e := Local16.Strong.pathwise_unique (d:=d) (b:=b) h hv
  refine (q j).congr ?_ (e.mono fun _ he => congrArg (observe (probe j)) (he.1 T))
  intro n
  filter_upwards [(r n).unique (realizes_seed g n μ)] with ω hz
  change observe (probe j) (cellMeasure (Nat.succ_pos (n+1)) (Z n ω T)) = _
  rw [hz]
  rfl

theorem single_of_line (ht : 0 < T) (line : LineWitness T d b a) :
    SingleRead d b a T := by
  obtain ⟨Y,g⟩ := physical_grids d b a
  obtain ⟨U,p⟩ := physical_exists d b a
  exact single_of_grids g p (make_pass g p ht line)

theorem lattice_pass_of_single (s : ∀ T : ℝ≥0, 0 < T → SingleRead d b a T) :
    LatticePass.{u,v} d b a := by
  obtain ⟨Y,g⟩ := physical_grids d b a
  obtain ⟨U,p⟩ := physical_exists d b a
  refine ⟨finite_system d b a,Y,U,g,p,?_⟩
  intro ι c μ
  refine ⟨selected g μ,fun i => p (μ i),?_⟩
  intro B hB
  refine ⟨hB.ordered,?_⟩
  intro V hV T ht
  let : MetricSpace (ι → State) := TopologicalSpace.metrizableSpaceMetric (ι → State)
  exact hB.joint g p ((s T ht).to_grid g p ht) hV (ψ := id) continuous_id

theorem pass_iff_single :
    LatticePass.{u,0} d b a ↔ ∀ T : ℝ≥0, 0 < T → SingleRead d b a T := by
  refine ⟨?_,lattice_pass_of_single⟩
  intro h T ht
  obtain ⟨U,p⟩ := physical_exists d b a
  obtain ⟨Y,g,r⟩ := h.bootstrap p
  exact single_of_grids g p (r T ht)

theorem laplace_from_original (h : LatticePass.{u,0} d b a) :
    ∃ U, Physical d b γ U ∧ ∀ T : ℝ≥0, 0 < T → OrderAt d b γ U T := by
  obtain ⟨U,p⟩ := physical_exists d b a
  exact ⟨U,p,fun _ ht => laplace_order_of_pass h p ht⟩

/-- Expanded L35 OneGrid conclusion at a fixed N, b, a, μ and T.
No synchronization of versions with the present construction is needed. -/
theorem one_grid {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {b : Fixed δ.val} {a : Admissible δ.val γ}
    (h : LatticePass.{u,0} (.marked N) b a) (μ : State) (ht : 0 < T) :
    ∃ (X : Paths.Process Ω) (u : Paths.Field Ω)
      (Z : (k : ℕ) → Ω → Theory11.Path (sites (k+2))),
      SchemePath (.marked N) b.scheme γ μ X u ∧
      (∀ k, Theory11.Forever
        (Theory12.DC30.markedModel b.A (Nat.succ_pos (k+1)) b.pos a.pos.le a.sub.le)
        N (fun _ => 0) (fun _ => seed (k+2) μ.toMeasure) (Z k)) ∧
      Tests P (fun k ω => Z k ω T) (X T) :=
  (pass_iff_single.mp h T ht) μ

end Unified.Laplace30.DualOrder.Pass
