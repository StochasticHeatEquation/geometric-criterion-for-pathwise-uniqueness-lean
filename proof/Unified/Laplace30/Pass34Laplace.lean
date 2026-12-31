import Unified.Laplace30.Pass34Physical

/-! Original Laplace order, with the full Borel conclusion. -/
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

theorem Physical.order_actual (p : Physical d b γ U) (a : Admissible α γ)
    (ht : 0 < T) : OrderAt d b γ U T :=
  laplace_order_of_pass (lattice_pass_proof.{u,0} d b a) p ht

/-- The order for any collection of actual terminal laws. The versions
of the ordinary pair need not be those used to choose the laws. -/
theorem terminal_order_actual (a : Admissible α γ) (ht : 0 < T) {K : Terminal}
    (h : ∀ μ : State, ∃ (X : Paths.Process Ω) (u : Paths.Field Ω),
      SchemePath d b.scheme γ μ X u ∧ P.map (X T) = K μ) :
    (∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value K f) ∧ Multiplies (value K f)) ∧
    ∀ {μ ν : State} {X Y : Paths.Process Ω} {x y : Paths.Field Ω},
      SchemePath d b.scheme γ (μ+ν) X x → SchemePath d b.scheme γ μ Y y →
      BorelCorrelation P T ν X Y := by
  choose V v q e using h
  have p : Physical d b γ V := fun μ => ⟨v μ,q μ⟩
  have r : laws P V T = K := funext e
  rw [← r]
  exact p.order_actual a ht

/-- Full original conclusion on the supplied W or N. -/
theorem laplace_order_actual (d : Driver P F α) (b : Fixed α) (a : Admissible α γ) :
    ∃ U, Physical d b γ U ∧ ∀ (T : ℝ≥0), 0 < T →
      (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) →
        UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
        StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
      ∀ {μ ν : State} {X Y : Paths.Process Ω} {x y : Paths.Field Ω},
        SchemePath d b.scheme γ (μ+ν) X x → SchemePath d b.scheme γ μ Y y →
        BorelCorrelation P T ν X Y :=
  laplace_from_original (lattice_pass_proof.{u,0} d b a)

end Unified.Laplace30.DualOrder
