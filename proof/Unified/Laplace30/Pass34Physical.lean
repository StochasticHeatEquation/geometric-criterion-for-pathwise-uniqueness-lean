import Unified.Laplace30.Pass34Single
import Unified.Laplace30.Line34Task

/-! The original two physical drivers. No row, convergence, comparison,
spectral gap or correlation is supplied to either entry theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder
open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Pass
set_option maxHeartbeats 540000
universe u v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}
    {Y : GridFamily Ω} {U : State → Paths.Process Ω} {T : ℝ≥0}

/-- The two parts used by the short-time proof, with one and the same
marked input, active region, time and coefficient. -/
theorem Physical.reading_tasks (p : Physical d b γ U) (a : Admissible α γ) (ht : 0 < T) :
    ReadingTasks T U d b a := by
  cases d with
  | white W => trivial
  | marked N => exact ⟨p.lineTask a ht,mesh_task N b a T⟩

theorem Physical.line_witness (p : Physical d b γ U) (a : Admissible α γ) (ht : 0 < T) :
    LineWitness T d b a := by
  cases d with
  | white W => trivial
  | marked N => exact ⟨U,p,p.lineTask a ht⟩

theorem Physical.actual_grid_pass (p : Physical d b γ U) (g : ActualGrids Y d b a)
    (ht : 0 < T) : GridPass P U T Y :=
  make_pass g p ht (p.line_witness a ht)

theorem Physical.actual_realization (p : Physical d b γ U) (a : Admissible α γ)
    (ht : 0 < T) : OneRealization.{u} a T b :=
  physical_realization p (p.reading_tasks a ht)

/-- Full finite-system assertion and convergence on all lists, on
the given input. The convergence also holds for any countable family
and for all versions of both the finite and the continuum solutions. -/
theorem lattice_pass_proof (d : Driver P F α) (b : Fixed α) (a : Admissible α γ) :
    LatticePass.{u,v} d b a := by
  obtain ⟨U,p⟩ := physical_exists d b a
  exact lattice_pass_of_line d b a (fun _ ht => p.line_witness a ht)

/-- A direct projection for single-start consumers. -/
theorem single_read_actual (d : Driver P F α) (b : Fixed α) (a : Admissible α γ)
    (ht : 0 < T) : SingleRead d b a T :=
  pass_iff_single.mp (lattice_pass_proof.{u,0} d b a) T ht

/-- Quantification over arbitrary actual solutions, not a particular
measurable selection of lattice and continuum versions. -/
theorem physical_joint_limit {ι : Type v} [Countable ι] {μ : ι → State}
    {B : Theory12.DC30.JumpFamily ι Ω} {V : ι → Paths.Process Ω}
    (r : Common d b a μ B) (q : Ordinary d b γ μ V) (ht : 0 < T) :
    JointLimit P B T V := by
  obtain ⟨_,_,_,_,_,h⟩ := lattice_pass_proof.{u,v} d b a
  exact ((h μ).2.2 B r).2 V q T ht

end Unified.Laplace30.DualOrder
