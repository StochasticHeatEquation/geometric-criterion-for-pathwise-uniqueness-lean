import Unified.DotTakeover.Group12.Order
import Actual.MeasureOrder
import Mathlib.MeasureTheory.Measure.RegularityCompacts

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12

local notation "E" => FiniteMeasure ℝ

def measureLe (y x : E) := y.toMeasure ≤ x.toMeasure

def downTest (f : E → ℝ) := Order.downTest measureLe f

theorem separating : Order.Separates measureLe := by
  intro x y h
  have miss : ¬ ∀ g : ℝ →ᵇ ℝ, (∀ t, 0 ≤ g t) →
      (∫ t, g t ∂y.toMeasure) ≤ ∫ t, g t ∂x.toMeasure :=
    fun all => h (SHEClosed.Actual.Tight.Series.measure_order_test all)
  push Not at miss
  obtain ⟨g,pg,gap⟩ := miss
  let I (ν : E) := ∫ t, g t ∂ν.toMeasure
  have ci : Continuous I :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id g
  exact ⟨I,ci,fun _ _ le => integral_mono_measure le (ae_of_all _ pg) (g.integrable _),gap⟩

section Borel
local instance weakSpace : MeasurableSpace E := borel E
local instance weakBorel : BorelSpace E := ⟨rfl⟩

variable [PolishSpace E] {L R : Measure E} [IsFiniteMeasure L] [IsFiniteMeasure R]

theorem decreasing_borel_extension
    (test : ∀ f : E → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∃ C : ℝ, ∀ x, f x ≤ C) → downTest f → (∫ x, f x ∂L) ≤ ∫ x, f x ∂R)
    (f : E → ℝ) (mf : Measurable f) (nf : ∀ x, 0 ≤ f x)
    (bf : ∃ C : ℝ, ∀ x, f x ≤ C) (df : downTest f) :
    (∫ x, f x ∂L) ≤ ∫ x, f x ∂R := by
  exact Order.decreasing_borel separating test f mf nf bf df

end Borel
end SHEUnified.Group12
end

#check SHEClosed.Actual.Tight.Series.measure_order_test
#check SHEUnified.Group12.separating
#print axioms SHEUnified.Group12.separating
#check SHEUnified.Group12.decreasing_borel_extension
#print axioms SHEUnified.Group12.decreasing_borel_extension
