import Unified.Local16.WeakBiasedPrefixActual
import DotBias6.WhiteExponential

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
universe v

theorem white_biased_prefix_clock_weak {γ δ B ε : ℝ}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
      {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {ξ d : ℝ} {J : ℕ} (hξ : 0 < ξ),
      let c : Scheme 2 := .regularized ξ hξ univ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
      0 < d → (μ.mass : ℝ) - (ν.mass : ℝ) = d →
      WhitePath W c γ μ X u → WhitePath W c γ ν Y v →
      (∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
      (Bias.law P (ratio X Y d) 2).real {w | B < massDifference X Y w (prefixTime J 0)} ≤ ε/2 →
      (Bias.law P (ratio X Y d) 2).real
        (clockPrefixGood (fun t w => massDifference X Y w t) (DotBias6.whiteClock univ ξ γ X Y u v 2)
          J (growthMassExponent 2 γ) δ C)ᶜ ≤ ε := by
  obtain ⟨C,hC,hw⟩ := white_biased_prefix_clock_weak_of_exp (B := B) hg hg' hδ he
  refine ⟨C,hC,?_⟩
  intro Ω m P pr F fc fr W X Y u v μ ν ξ d J hξ c hd hmass hx hy ho hb
  exact hw hξ hd hmass hx hy ho (DotBias6.white_exponential hx hy ho hd hmass 2) hb

end Unified.Local16
#print axioms Unified.Local16.white_biased_prefix_clock_weak
#print axioms Unified.Local16.stable_biased_prefix_clock_weak
#check @Unified.Local16.white_biased_prefix_clock_weak
#check @Unified.Local16.stable_biased_prefix_clock_weak
