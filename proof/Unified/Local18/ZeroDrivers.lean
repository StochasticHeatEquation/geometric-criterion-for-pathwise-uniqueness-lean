import Unified.Local18.Drivers

/-!
Use the t = 1 consequence of CriticalGeometry.whiteStateZero or
CriticalGeometry.jumpStateZero in 24c8b2aa:ZeroState. The geometric
package is external to this Lake root. No path construction is needed.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ
attribute [local instance] measurable_state_eq

theorem driver_unit_upper_absorbing.{v,w,z} (K : ℝ≥0 → Kernel FM FM) [IsMarkovKernel (K 1)]
    {γ c D A R : ℝ}
    (sol : (1/(2:ℝ) ≤ γ ∧ whiteMarginal.{v} (K 1) γ) ∨
      ∃ b : Stable.Index, 1/b.val ≤ γ ∧ jumpMarginal.{v} (K 1) b γ)
    (zero : K 1 0 = Measure.dirac 0)
    (me : MeasurableSet unitEvent) (ord : orderedSamples.{z} (K 1))
    (back : ∀ μ, μ ≠ 0 → backwardAt.{w} (K 1) μ γ c D)
    (surv : positiveSurvival (K 1) A R)
    (ha : 0 ≤ A) (hr : 0 < R) (hg : γ < 1) (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM,
      (∫ ν, unitEvent.indicator (fun _ => (1 : ℝ)) ν ∂K 1 μ) ≤ C * weight μ := by
  refine driver_unit_upper K sol ?_ ?_ me ord back surv ha hr hg hc hd
  · rw [zero]
    exact integrable_dirac (by simp)
  rw [zero, integral_dirac]
  simp [HeatStart.evolve]

end Unified.Local18
