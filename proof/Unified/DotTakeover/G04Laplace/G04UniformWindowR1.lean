import Unified.DotTakeover.G04Laplace.G04WindowActualR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {ν₀ : FiniteMeasure ℝ} {R : ℝ≥0} {q γ : ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

theorem stable_uniform_window_moments {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (hR : 0 < R) (hq1 : 1 ≤ q) (hqα : q < a.val) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ≥0) (a₀ : ℝ), 0 < a₀ → a₀ ≤ ((R-T:ℝ≥0):ℝ) →
      WindowMoments P X u R T q (K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)) := by
  obtain ⟨Kp,hp,hpred⟩ := SHEClosed.Actual.stable_predictable_window_mass hx (NNReal.coe_pos.mpr hR) hq1 hqα
  obtain ⟨Ks,hs,hsm⟩ := SHEClosed.Actual.stable_smoothed_window_mass hx (NNReal.coe_pos.mpr hR) hq1 hqα
  exact ⟨Kp+Ks,add_nonneg hp hs,fun T a₀ ha₀ haT =>
    combine_window_moments hp hs ha₀ haT (hpred a₀ ha₀) (hsm a₀ ha₀)⟩

theorem gaussian_uniform_window_moments {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (hR : 0 < R) (hq1 : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ≥0) (a₀ : ℝ), 0 < a₀ → a₀ ≤ ((R-T:ℝ≥0):ℝ) →
      WindowMoments P X u R T q (K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)) := by
  obtain ⟨Kp,hp,hpred⟩ := SHEClosed.Actual.gaussian_predictable_window_mass hx (NNReal.coe_pos.mpr hR) hq1
  obtain ⟨Ks,hs,hsm⟩ := SHEClosed.Actual.gaussian_smoothed_window_mass hx (NNReal.coe_pos.mpr hR) hq1
  exact ⟨Kp+Ks,add_nonneg hp hs,fun T a₀ ha₀ haT =>
    combine_window_moments hp hs ha₀ haT (hpred a₀ ha₀) (hsm a₀ ha₀)⟩
end G04.Dual.Grid
#print axioms G04.Dual.Grid.stable_uniform_window_moments
#print axioms G04.Dual.Grid.gaussian_uniform_window_moments
