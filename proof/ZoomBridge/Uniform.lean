import Unified.Theory09.OrderedPowerShortOrbit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
variable {K : Law} {α γ b : ℝ}

def UniformShort (K : Law) (k b : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc b 1, ∀ A : ℝ, 0 ≤ A → ∀ f : State → ℝ, Measurable f →
    CombinedBound V (modulus Y cost (1/8)) f A →
    (∀ x, Integrable f (transition K k s x)) ∧ Measurable (act (transition K k s) f) ∧
    CombinedBound V (modulus Y cost (1/8)) (act (transition K k s) f) (D*A)

theorem uniform_short (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    UniformShort K (powerIndex α γ) b := by
  rcases a with ⟨hg,rfl,rfl,_⟩ | ⟨i,hg,rfl,rfl,_⟩
  · exact (Unified.Theory09.ordered_power_short_orbit.{0} (i := none) hg hb).1
  · exact (Unified.Theory09.ordered_power_short_orbit.{0} (i := some i) hg hb).1

end SHEUnified.Group12.Slice
end
#check @SHEUnified.Group12.Slice.uniform_short
#print axioms SHEUnified.Group12.Slice.uniform_short
