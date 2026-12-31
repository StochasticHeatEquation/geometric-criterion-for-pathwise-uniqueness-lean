import Unified.Laplace30.Pass34Limit

/-! A literal simultaneous lattice pass at each positive time.
The deterministic vectors are densities. The finite increment bound
uses masses divided by the mesh. Both strong inputs are unchanged. -/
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

open Theory12.DC30 (JumpFamily meshDiff massPair)
open Local16 (SchemePath)

structure FiniteSystem (d : Driver P F α) (b : Fixed α) (a : Admissible α γ) : Prop where
  solutions : ∀ (k : ℕ) (x : Theory11.State (domain k)), 0 ≤ x →
    ∃ X : Ω → Theory11.Path (domain k), Solves x X d b a
  strong : ∀ {k : ℕ} {x : Theory11.State (domain k)} {X : Ω → Theory11.Path (domain k)},
    0 ≤ x → Solves x X d b a →
    Readable x X d b a ∧ (∀ᵐ ω ∂P, ∀ t, 0 ≤ X ω t) ∧
    ∀ Z : Ω → Theory11.Path (domain k), Solves x Z d b a → X =ᵐ[P] Z
  law : ∀ {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {e : Driver Q G α} {k : ℕ} {x : Theory11.State (domain k)}
    {X : Ω → Theory11.Path (domain k)} {Z : Λ → Theory11.Path (domain k)},
    Solves x X d b a → Solves x Z e b a → P.map X = Q.map Z
  ordered : ∀ {k : ℕ} {x y : Theory11.State (domain k)}
    {X Z : Ω → Theory11.Path (domain k)}, Solves x X d b a → Solves y Z d b a →
    x ≤ y → ∀ᵐ ω ∂P, ∀ t, X ω t ≤ Z ω t
  finite_sign : ∀ {k : ℕ} {X Z : Ω → Theory11.Path (domain k)}
    (m₀ ν : Theory11.State (domain k)), 0 ≤ m₀ → 0 ≤ ν →
    Solves (fun i => (m₀ i + ν i)/mesh k) X d b a →
    Solves (fun i => m₀ i/mesh k) Z d b a →
    ∀ (t : ℝ≥0) (g : Theory11.State (domain k)), (∀ i, 0 ≤ g i) →
    ∀ ψ : Theory11.State (domain k) → ℝ,
      Measurable ψ → Antitone ψ → (∀ x, 0 ≤ ψ x) → (∃ C : ℝ, ∀ x, ψ x ≤ C) →
    Integrable (fun ω => meshDiff g (X ω t) (Z ω t) * ψ (Z ω t)) P ∧
    (∫ ω, meshDiff g (X ω t) (Z ω t) * ψ (Z ω t) ∂P) ≤
      massPair t ν g * ∫ ω, ψ (Z ω t) ∂P

theorem finite_system (d : Driver P F α) (b : Fixed α) (a : Admissible α γ) :
    FiniteSystem.{u,v} d b a := by
  obtain ⟨Y,h⟩ := physical_grids d b a
  constructor
  · exact fun k _ hx => ⟨_,realizes_vector h hx⟩
  · intro k x X hx q
    exact ⟨q.readable hx,q.nonneg hx,fun _ g => q.unique g⟩
  · intro Λ l Q ip G c r e k x X Z q q'
    exact q.law q'
  · intro k x y X Z q q' hxy
    exact q.order q' hxy
  · intro k X Z
    exact cell_bound

def LatticePass (d : Driver P F α) (b : Fixed α) (a : Admissible α γ) : Prop :=
  FiniteSystem.{u,v} d b a ∧
  ∃ (Y : GridFamily Ω) (U : State → Paths.Process Ω),
    ActualGrids Y d b a ∧ Physical d b γ U ∧
    ∀ {ι : Type v} [Countable ι] (μ : ι → State),
      Common d b a μ (fun i k => path Y k (start k (μ i))) ∧
      Ordinary d b γ μ (fun i => U (μ i)) ∧
      ∀ B : JumpFamily ι Ω, Common d b a μ B →
        (∀ᵐ ω ∂P, ∀ i k t, 0 ≤ B i k ω t ∧
          ∀ j, seed (k+2) (μ i) ≤ seed (k+2) (μ j) → B i k ω t ≤ B j k ω t) ∧
        ∀ V : ι → Paths.Process Ω, Ordinary d b γ μ V →
        ∀ T : ℝ≥0, 0 < T → JointLimit P B T V

theorem lattice_pass_of_line (d : Driver P F α) (b : Fixed α) (a : Admissible α γ)
    (line : ∀ T : ℝ≥0, 0 < T → LineWitness T d b a) : LatticePass.{u,v} d b a := by
  obtain ⟨Y,h⟩ := physical_grids d b a
  obtain ⟨U,p⟩ := physical_exists d b a
  refine ⟨finite_system d b a,Y,U,h,p,?_⟩
  intro ι c μ
  refine ⟨selected h μ,fun i => p (μ i),?_⟩
  intro B hB
  exact ⟨hB.ordered,fun V hV T ht => (joint_limit.{u,v,0} hB hV ht (line T ht)).1⟩

theorem white_pass (W : WhiteNoise P F) (b : Fixed 2) (a : Admissible 2 γ) :
    LatticePass.{u,v} (.white W) b a :=
  lattice_pass_of_line (.white W) b a (fun _ _ => trivial)

theorem marked_pass {δ : Stable.Index} {N : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    {a : Admissible δ.val γ} {U : State → Paths.Process Ω}
    (p : Physical (.marked N) b γ U)
    (line : ∀ T : ℝ≥0, 0 < T → LineTask N b a T U) :
    LatticePass.{u,v} (.marked N) b a :=
  lattice_pass_of_line (.marked N) b a (fun T ht => ⟨U,p,line T ht⟩)

end Unified.Laplace30.DualOrder.Pass
