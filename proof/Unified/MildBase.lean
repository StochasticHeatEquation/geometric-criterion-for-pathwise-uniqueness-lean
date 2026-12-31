import Unified.Gaussian
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}

abbrev Test := ℝ≥0 × ℝ → ℝ
def Good (f : Test) := Measurable f ∧ ∃ B : ℝ, ∀ z, ‖f z‖ ≤ B
def block (s t : ℝ≥0) (f : ℝ → ℝ) : Test :=
  fun z => (Ioc s t).indicator (fun _ => f z.2) z.1

structure Operator (P : Measure Ω) (X : Paths.Process Ω) (T : ℝ≥0)
    (J : Test → Ω → ℝ) : Prop where
  zero : J 0 =ᵐ[P] 0
  add : ∀ {f g}, Good f → Good g → J (f + g) =ᵐ[P] J f + J g
  limit : ∀ {f : ℕ → Test} {g : Test} {B : ℝ}, (∀ n, Measurable (f n)) →
    (∀ n z, ‖f n z‖ ≤ B) → Good g →
    (∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) →
    TendstoInMeasure P (fun n => J (f n)) atTop (J g)
  weak : ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T → ∀ {f}, IsTest f →
    ∀ᵐ ω ∂P, IntegrableOn (drift X f ω) (Ioc (s:ℝ) (t:ℝ)) volume ∧
      pair (X t ω) f = pair (X s ω) f +
        1/2 * (∫ r in Ioc (s:ℝ) (t:ℝ), drift X f ω r) + J (block s t f) ω
end Unified.Mild
