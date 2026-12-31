import G10Drift.All
import Unified.Local18.Survival

/-! The only interval-survival input used for drift concerns a single solution
over a single unit of time. No coupling or difference law is required here. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Unified
open ProbabilityTheory hiding moment moment_zero
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12.Drift
namespace SHEUnified.Group10Drift
variable {K : Law} {k b s D l m C : ℝ}

universe v
variable {α γ B R H : ℝ}

theorem data_of_states (start : ∀ μ, atStart.{v} K α μ)
    (absorb : ∀ t, K t 0 = Measure.dirac 0) (sc : scaling K k)
    (one : unitMean K) (half : 1/2 ≤ k) : KernelData K k :=
  ⟨atStart.markov start,fun μ => (start μ).zero,absorb,sc,one,half⟩

theorem of_intervals (hK : KernelData K k) (p : 0 < H) (r : 4 ≤ R)
    (bound : Local18.unitIntervalSurvival (K 1) H R) : UnitBound K := by
  have : IsMarkovKernel (K 1) := hK.markov 1
  exact Local18.local_survival p.le (by linarith : 0 < R) bound

/-- The unabridged statement. M and C precede both real exponents, all starts
and the short-ratio choice. The threshold precedes even the choice of kernel. -/
theorem from_unit (hd : 128 ≤ D) :
    ∃ b₀ ∈ Ioo (0:ℝ) 1, ∀ (K : Law) (k γ B H R : ℝ),
      KernelData K k → 0 ≤ γ ∧ γ < 1 → 0 ≤ B → CenteredBands K k γ B →
      0 < H → 4 ≤ R → Local18.unitIntervalSurvival (K 1) H R →
      (∀ b ∈ Ioc (0:ℝ) b₀, ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
        ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 12,
          (∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, Integrable (W D l m) (full K k s μ)) ∧
          (∀ s ∈ Icc b 1, ∀ μ, act (full K k s) (W D l m) μ ≤ C * W D l m μ) ∧
          ∀ μ, act (full K k b) (W D l m) μ ≤
            b^(3/2:ℝ) * W D l m μ + (region M).indicator (fun _ => C) μ) ∧
      (∀ b ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ μ : FM,
        Integrable (tailTest D R) (full K k b μ) ∧
        0 ≤ act (full K k b) (tailTest D R) μ ∧
        act (full K k b) (tailTest D R) μ ≤ ε * moment μ D) := by
  obtain ⟨b₀,h₀,main⟩ := zoom_weight_drift hd
  exact ⟨b₀,h₀,fun K k γ B _ _ hK g p band ph hr h =>
    main K k γ B hK (of_intervals hK ph hr h) g p band⟩

end SHEUnified.Group10Drift
end

#check SHEUnified.Group10Drift.data_of_states
#print axioms SHEUnified.Group10Drift.data_of_states
#check SHEUnified.Group10Drift.of_intervals
#print axioms SHEUnified.Group10Drift.of_intervals
#check SHEUnified.Group10Drift.from_unit
#print axioms SHEUnified.Group10Drift.from_unit
