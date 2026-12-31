import DotBias6.Weak04
open SHEClosed.Actual.Tight.Series (MarkedPath)

open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
open Unified Unified.Local16
namespace DotBias6

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem marked_first_overshoot_two
    {hξ : 0 < ξ} {hI : A.OrdConnected} {hB : a.val < 2 → Bornology.IsBounded A}
    {hFull : a.val = 2 → A = univ}
    (hx : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    let Z := ratio X Y d
    let Q := Bias.law P Z 2
    ∀ᵐ b : ℝ ∂volume, 0 < b → ∀ w : ℝ, 0 ≤ w →
      Q (firstOvershoot Z 2 b w) ≤ ENNReal.ofReal (exp (-(a.val-1)*w)) * Q (logHit Z 2 b) := by
  have ha : MeasurableSet A := hI.measurableSet
  exact first_overshoot_probability_l28 ha (hB a.property.2) hξ hx.range
    (L28Jump.of_marked ha hx) (L28Jump.of_marked ha hy) ho hd he 2

theorem marked_no_down
    {hξ : 0 < ξ} {hI : A.OrdConnected} {hB : a.val < 2 → Bornology.IsBounded A}
    {hFull : a.val = 2 → A = univ}
    (hx : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Function.leftLim (massDifference X Y ω) t ≤ massDifference X Y ω t := by
  have ha : MeasurableSet A := hI.measurableSet
  exact (ordered_mass_jumps_l28 hξ hx.range (L28Jump.of_marked ha hx)
    (L28Jump.of_marked ha hy) ho).mono fun _ h => h.2.2

#check @Unified.Local16.first_overshoot_probability_l28
#print axioms Unified.Local16.first_overshoot_probability_l28
#check @Unified.Local16.ordered_mass_jumps_l28
#print axioms Unified.Local16.ordered_mass_jumps_l28
#check @marked_first_overshoot_two
#print axioms marked_first_overshoot_two
#check @marked_no_down
#print axioms marked_no_down
end DotBias6
