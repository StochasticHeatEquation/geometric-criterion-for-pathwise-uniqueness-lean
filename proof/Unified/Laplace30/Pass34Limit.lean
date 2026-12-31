import Unified.Laplace30.Pass34Joint

/-! The Gaussian pass is direct. For stable inputs MeshTask is now
proved on every appropriate strip. Only the physical LineTask remains.
Work with deliberately arbitrary grid versions and ordinary versions. -/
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

open Theory12.DC30 (JumpFamily)
attribute [local instance] Theory15.stateBorel Local16.Strong.Stamp.state_polish
universe w
variable {ι : Type v} [Countable ι] {μ : ι → State} {U : State → Paths.Process Ω}
    {V : ι → Paths.Process Ω} {B : JumpFamily ι Ω} {T : ℝ≥0}

/-- In the marked case a single actual continuum family suffices.
It need not use any specified choice of versions for the limit. -/
def LineWitness (T : ℝ≥0) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _, .white _, _, _ => True
  | _, .marked N, b, a => ∃ U, Physical (.marked N) b γ U ∧ LineTask N b a T U

theorem make_pass (h : ActualGrids Y d b a) (p : Physical d b γ U)
    (ht : 0 < T) (r : LineWitness T d b a) : GridPass P U T Y := by
  have E := h.evolution ht
  cases d with
  | white W => exact E.pass (white_read_actual a ht p Y h)
  | marked N =>
    obtain ⟨V,v,line⟩ := r
    have q : GridPass P V T Y :=
      E.pass (MarkedGrids.probes h ht (rows_from_line line))
    exact q.versions v p

theorem make_realization (_ht : 0 < T) (r : LineWitness T d b a) :
    OneRealization.{u} a T b := by
  cases d with
  | white W =>
    obtain ⟨U,p⟩ := physical_exists (.white W) b a
    exact physical_realization p trivial
  | marked N =>
    obtain ⟨V,v,line⟩ := r
    exact tasks_realization v line (mesh_task N b a T)

/-- Product of weak measure topologies, metrized directly. -/
def JointLimit (P : Measure Ω) (B : JumpFamily ι Ω) (T : ℝ≥0)
    (V : ι → Paths.Process Ω) : Prop :=
  letI : MetricSpace (ι → State) := TopologicalSpace.metrizableSpaceMetric (ι → State)
  TendstoInMeasure P (measures B T) atTop (fun ω i => V i T ω)

theorem joint_limit (h : Common d b a μ B) (v : Ordinary d b γ μ V)
    (ht : 0 < T) (r : LineWitness T d b a) :
    JointLimit P B T V ∧
    (∀ s : ℕ → ℕ, StrictMono s → ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => measures B T (s (l n)) ω) atTop (𝓝 (fun i => V i T ω))) ∧
    (∀ {E : Type w} [PseudoMetricSpace E] {ψ : (ι → State) → E}, Continuous ψ →
      TendstoInMeasure P (fun n ω => ψ (measures B T n ω)) atTop
        (fun ω => ψ (fun i => V i T ω))) := by
  obtain ⟨Y,g⟩ := physical_grids d b a
  obtain ⟨U,p⟩ := physical_exists d b a
  have z := make_pass g p ht r
  refine ⟨?_,h.subseq g p z v,fun {_} _ {_} hc => h.joint g p z v hc⟩
  let : MetricSpace (ι → State) := TopologicalSpace.metrizableSpaceMetric (ι → State)
  exact h.joint g p z v (ψ := id) continuous_id

theorem white_joint {W : WhiteNoise P F} {b : Fixed 2} {a : Admissible 2 γ}
    (h : Common (.white W) b a μ B) (v : Ordinary (.white W) b γ μ V) (ht : 0 < T) :
    JointLimit P B T V :=
  (joint_limit.{u,v,0} h v ht trivial).1

theorem marked_joint {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {b : Fixed δ.val} {a : Admissible δ.val γ}
    (h : Common (.marked N) b a μ B) (v : Ordinary (.marked N) b γ μ V)
    (p : Physical (.marked N) b γ U) (ht : 0 < T) (line : LineTask N b a T U) :
    JointLimit P B T V :=
  (joint_limit.{u,v,0} h v ht ⟨U,p,line⟩).1

end Unified.Laplace30.DualOrder.Pass
