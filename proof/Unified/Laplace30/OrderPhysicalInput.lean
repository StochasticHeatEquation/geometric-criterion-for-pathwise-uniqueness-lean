import Unified.Laplace30.OrderPhysicalGrids
import Unified.Laplace30.OrderMarkedTasks
import L38WhiteApplication

/-! The sole outstanding continuum reading in this file concerns the
marked input. All Gaussian statements take the supplied white noise. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Unified.Laplace30.DualOrder.Lattice (terminalLaw vector_mem)
universe u v
set_option maxHeartbeats 490000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω}
    {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}

section
variable {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {e : Driver Q G α} {Y : GridFamily Ω} {Z : GridFamily Λ}

theorem ActualGrids.law (h : ActualGrids Y d b a) (q : ActualGrids Z e b a)
    (k : ℕ) (T : ℝ≥0) {x : Lattice.Vector (domain k)} (hx : 0 ≤ x) :
    terminalLaw P (domain k) T (Y k) x = terminalLaw Q (domain k) T (Z k) x := by
  cases d with
  | white W =>
    obtain ⟨V,hV⟩ := white_case e rfl
    change e = .white V at hV
    subst e
    change AllWhite V b γ Z at q
    obtain ⟨μ,X,J,hμ,hx',_⟩ := q k _ (vector_mem hx)
    rw [vector_extend] at hμ
    exact (AllWhite.law h a T hx hμ hx').trans (q.law a T hx hμ hx').symm
  | @marked δ N =>
    obtain ⟨M,hM⟩ := marked_case δ e rfl
    change e = .marked M at hM
    subst e
    change MarkedGrids M b a Z at q
    obtain ⟨X,hx',_⟩ := q k _ (vector_mem hx)
    rw [vector_extend] at hx'
    exact (MarkedGrids.law h T hx hx').trans (q.law T hx hx').symm

end

theorem physical_forward (d : Driver P F α) (b : Fixed α) (a : Admissible α γ)
    (T : ℝ≥0) : ForwardSource T d b a := by
  cases d with
  | white W => exact white_local W b a T
  | marked N => exact marked_local_actual N b a T

theorem physical_sign (d : Driver P F α) (b : Fixed α) (a : Admissible α γ)
    (T : ℝ≥0) : SignSource T d b a := by
  cases d with
  | white => trivial
  | marked N => exact marked_sign N b a T

def ReadingTasks (T : ℝ≥0) (U : State → Paths.Process Ω) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _,.white _,_,_ => True
  | _,.marked N,b,a => LineTask N b a T U ∧ MeshTask N b a T

theorem reading_pass (r : ReadingTasks T U d b a) : RemainingPass T U d b a := by
  cases d with
  | white W => exact white_remaining_pass W b a T U
  | marked N => exact marked_pass_rows (rows_of_tasks r.1 r.2)

theorem physical_realization (p : Physical d b γ U) (r : ReadingTasks T U d b a) :
    OneRealization.{u} a T b :=
  ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,d,U,p,reading_pass r⟩

theorem laplace_order_on_input (p : Physical d b γ U) (ht : 0 < T)
    (r : ReadingTasks T U d b a) :
    (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
    ∀ {μ ν : State} {X Y : Paths.Process Ω} {x y : Paths.Field Ω},
      SchemePath d b.scheme γ (μ+ν) X x → SchemePath d b.scheme γ μ Y y →
      BorelCorrelation P T ν X Y :=
  physical_order p ht (physical_realization p r)

theorem white_laplace_order_actual (W : WhiteNoise P F) (b : Fixed 2)
    (a : Admissible 2 γ) :
    ∃ U, Physical (.white W) b γ U ∧ ∀ (T : ℝ≥0), 0 < T →
      (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) →
        UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
        StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
      ∀ {μ ν : State} {X Y : Paths.Process Ω} {x y : Paths.Field Ω},
        SchemePath (.white W) b.scheme γ (μ+ν) X x →
        SchemePath (.white W) b.scheme γ μ Y y → BorelCorrelation P T ν X Y := by
  obtain ⟨V,p⟩ := physical_exists (.white W) b a
  exact ⟨V,p,fun T ht => laplace_order_on_input (a := a) p ht trivial⟩

end Unified.Laplace30.DualOrder
