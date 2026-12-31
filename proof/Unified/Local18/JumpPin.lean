import Unified.Local18.JumpBackward

/-! Minimal, namespace-isolated declaration replay from 0fab9adc.
Source: SHEClosed/Conditional/MarkedClock, Actual/{Weak,Scheme,OrderedData}.
The declarations have their original fields, with the local names
WeakData, GaussianWeak, StableWeak, WhitePath and MarkedPath.
StableWeak is the compensated LocalWeakSolution. PrimitiveWeak uses
WeakSolution with the direct primitive convergence convention. -/
open MeasureTheory ProbabilityTheory SheTheorem Unified Unified.Stable Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local18.Jumps.Pin
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {δ : Index} {a : ℝ}

inductive Scheme (α : ℝ) where
  | power
  | regularized (ξ : ℝ) (hξ : 0 < ξ) (A : Set ℝ)
      (interval : OrdConnected A) (bounded : α < 2 → Bornology.IsBounded A)
      (full : α = 2 → A = univ)

structure WeakData (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : ℝ)
    (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  adapted : Adapted F X
  initial : ∀ᵐ ω ∂P, X 0 ω = μ
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  gaussian : α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)
  predictable : Paths.PredictableField F.predictable u
  leftDensity : Paths.RepresentsLeft P X u

open Classical in
def amplitude (b : Scheme a) (γ : ℝ) (v : Paths.Field Ω) : Paths.Field Ω :=
  fun t ω y => match b with
    | .power => ((v t ω y : ℝ)^γ).toNNReal
    | .regularized ξ _ A _ _ _ =>
      if y ∈ A then (((v t ω y : ℝ)+ξ)^γ - ξ^γ).toNNReal else 0

theorem amplitude_pred (b : Scheme a) (γ : ℝ) (hv : Paths.PredictableField F.predictable v) :
    Paths.PredictableField F.predictable (amplitude b γ v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := hv
  have hu := NNReal.continuous_coe.measurable.comp hm
  cases b with
  | power => exact measurable_real_toNNReal.comp (hu.pow_const γ)
  | regularized ξ _ A hA _ _ =>
    exact Measurable.ite (measurable_snd hA.measurableSet)
      (measurable_real_toNNReal.comp (((hu.add_const ξ).pow_const γ).sub_const (ξ^γ))) measurable_const

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

structure GaussianWeak (W : WhiteNoise P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / (2:ℝ) ≤ γ ∧ γ < 1
  paths : WeakData P F 2 μ X u
  equation : ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity W γ μ X u paths.predictable f hf

structure PrimitiveWeak (D : Stable.MarkedPRM δ P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / δ.val ≤ γ ∧ γ < 1
  paths : WeakData P F δ.val μ X u
  equation : ∀ f, Gaussian.IsTest f → Stable.WeakIdentity D γ μ X u f

structure StableWeak (D : Stable.MarkedPRM δ P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / δ.val ≤ γ ∧ γ < 1
  paths : WeakData P F δ.val μ X u
  equation : ∀ f, Gaussian.IsTest f → Stable.LocalIdentity D γ μ X u f

structure WhitePath (W : WhiteNoise P F) (b : Scheme 2) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (v : Paths.Field Ω) : Prop where
  range : 1/(2:ℝ) ≤ γ ∧ γ < 1
  data : WeakData P F 2 μ X v
  equation : ∀ f, ∀ hf : Gaussian.IsTest f,
    Gaussian.WeakIdentity W 1 μ X (amplitude b γ v) (amplitude_pred b γ data.predictable) f hf

structure MarkedPath (D : MarkedPRM δ P F) (b : Scheme δ.val) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (v : Paths.Field Ω) : Prop where
  range : 1/δ.val ≤ γ ∧ γ < 1
  data : WeakData P F δ.val μ X v
  equation : ∀ f, Gaussian.IsTest f → LocalIdentity D 1 μ X (amplitude b γ v) f

end Unified.Local18.Jumps.Pin
