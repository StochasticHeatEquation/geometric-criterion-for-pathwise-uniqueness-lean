import L38WhiteLocal
import Unified.Laplace30.OrderWhiteActual

/- Application test against L34 V12. Only the white branch is instantiated. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
  {γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω} {b : Fixed 2}

theorem white_remaining_pass (W : WhiteNoise P F) (b : Fixed 2)
    (a : Admissible 2 γ) (T : ℝ≥0) (U : State → Paths.Process Ω) :
    RemainingPass T U (.white W) b a :=
  white_local W b a T

theorem white_laplace_order_of_physical (a : Admissible 2 γ) (ht : 0 < T)
    (p : Physical (.white W) b γ U) :
    (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ B, ∀ x, f x ≤ B) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
    ∀ μ ν : State, BorelCorrelation P T ν (U (μ+ν)) (U μ) :=
  white_laplace_order a ht p (white_local W b a T)

#check @white_remaining_pass
#print axioms white_remaining_pass
#check @white_laplace_order_of_physical
#print axioms white_laplace_order_of_physical

end Unified.Laplace30.DualOrder
