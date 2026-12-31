import Unified.DotTakeover.G04Laplace.G04DualReflectR2
open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace G04.Dual.CompareBound

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    {f : ℝ →ᵇ ℝ} {μ : FiniteMeasure ℝ} {v : Paths.Field Ω}
    {J : Ω → List Hit} {α γ ε L B : ℝ} {b : Branch}
variable {S : Type*} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {F₀ : Filtration ℝ≥0 mS} {u : Paths.Field S} {μ₀ : FiniteMeasure ℝ} {X₀ : Paths.Process S}


variable [F₀.IsComplete Q] [F₀.IsRightContinuous]
    {α₀ : Stable.Index} {D₀ : Stable.MarkedPRM α₀ Q F₀} {W₀ : WhiteNoise Q F₀}

/-- Exact cutoff occupation payment for the original stable forward solution.
The moment constant is fixed across all epsilon, cutoffs, and a>0. -/
theorem stable_cutoff_payment {r t q : ℝ}
    (hf : Stable.LocalWeakSolution D₀ γ μ₀ X₀ u) (hrt : 0 < r+t)
    (hr : 0 ≤ r) (hq1 : 1 ≤ q) (hqα : q < α₀.val) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℝ), 0 < a → ∀
      (T : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (J : Ω → List Hit) (ε L B : ℝ) (b : Branch),
      (T:ℝ) = t-a → b.index < q →
      Lock.Frozen P F f μ X v σ J α₀.val γ b ε L B T →
      ∀ (w : Ω → S → ℝ × ℝ → ℝ), (∀ ω ξ p, w ω ξ p ∈ Icc (0:ℝ) 1) →
      (∫⁻ ω, ∫⁻ p, ∫⁻ ξ,
        ENNReal.ofReal (w ω ξ p * (((u (r+t-p.1).toNNReal ξ p.2:ℝ)^b.index) -
          b.symbol ε (u (r+t-p.1).toNNReal ξ p.2))) ∂Q ∂occ α₀.val v σ T ω ∂P) ≤
        ENNReal.ofReal (b.gapConst q * ε ^ (q-b.index)) *
          ENNReal.ofReal (K*(1+a^(-q/2)*(μ₀.toMeasure.real univ)^q)) * ENNReal.ofReal B := by
  obtain ⟨K,hK,hm⟩ := stable_predictable_window_mass hf hrt hq1 hqα
  refine ⟨K,hK,?_⟩
  intro a ha T σ J ε L B b hT hq h w hw
  exact actual_stopped_gap_from_window (u:=u) (μ₀:=μ₀) h hr hT hq1 hq hqα (hm a ha) w hw

/-- Exact cutoff occupation payment for the original Gaussian forward solution,
with the same physical occupation exponent 2 and dual index b.index. -/
theorem gaussian_cutoff_payment {r t q : ℝ}
    (hf : Gaussian.WeakSolution W₀ γ μ₀ X₀ u) (hrt : 0 < r+t)
    (hr : 0 ≤ r) (hq1 : 1 ≤ q) (hqα : q < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℝ), 0 < a → ∀
      (T : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (J : Ω → List Hit) (ε L B : ℝ) (b : Branch),
      (T:ℝ) = t-a → b.index < q →
      Lock.Frozen P F f μ X v σ J 2 γ b ε L B T →
      ∀ (w : Ω → S → ℝ × ℝ → ℝ), (∀ ω ξ p, w ω ξ p ∈ Icc (0:ℝ) 1) →
      (∫⁻ ω, ∫⁻ p, ∫⁻ ξ,
        ENNReal.ofReal (w ω ξ p * (((u (r+t-p.1).toNNReal ξ p.2:ℝ)^b.index) -
          b.symbol ε (u (r+t-p.1).toNNReal ξ p.2))) ∂Q ∂occ 2 v σ T ω ∂P) ≤
        ENNReal.ofReal (b.gapConst q * ε ^ (q-b.index)) *
          ENNReal.ofReal (K*(1+a^(-q/2)*(μ₀.toMeasure.real univ)^q)) * ENNReal.ofReal B := by
  obtain ⟨K,hK,hm⟩ := gaussian_predictable_window_mass hf hrt hq1
  refine ⟨K,hK,?_⟩
  intro a ha T σ J ε L B b hT hq h w hw
  exact actual_stopped_gap_from_window (u:=u) (μ₀:=μ₀) h hr hT hq1 hq hqα (hm a ha) w hw

end G04.Dual.CompareBound
#print axioms G04.Dual.CompareBound.stable_cutoff_payment
#print axioms G04.Dual.CompareBound.gaussian_cutoff_payment
