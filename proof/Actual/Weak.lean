import Actual.Strips
open MeasureTheory SheTheorem Unified
open scoped NNReal
noncomputable section

/- Path clauses of setting.tex. No assumption about the existence of a
fixed-time representative is needed for the space-time estimates. -/
namespace Unified
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

structure Paths.WeakData (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : ℝ)
    (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  adapted : Adapted F X
  initial : ∀ᵐ ω ∂P, X 0 ω = μ
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  gaussian : α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)
  predictable : Paths.PredictableField F.predictable u
  leftDensity : Paths.RepresentsLeft P X u

omit [IsProbabilityMeasure P] in
theorem Paths.PathData.weakData {a : ℝ} (h : Paths.PathData P F a μ X u) :
    Paths.WeakData P F a μ X u :=
  ⟨h.adapted,h.initial,h.cadlag,h.gaussian,h.predictable,h.leftDensity⟩

variable {a : Stable.Index} {D : Stable.MarkedPRM a P F}

structure Stable.WeakSolution (D : Stable.MarkedPRM a P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / a.val ≤ γ ∧ γ < 1
  paths : Paths.WeakData P F a.val μ X u
  equation : ∀ f, Gaussian.IsTest f → Stable.WeakIdentity D γ μ X u f

structure Stable.LocalWeakSolution (D : Stable.MarkedPRM a P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / a.val ≤ γ ∧ γ < 1
  paths : Paths.WeakData P F a.val μ X u
  equation : ∀ f, Gaussian.IsTest f → Stable.LocalIdentity D γ μ X u f

theorem Stable.LocalSolution.weakSolution (h : Stable.LocalSolution D γ μ X u) :
    Stable.LocalWeakSolution D γ μ X u := ⟨h.admissible,h.paths.weakData,h.equation⟩

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

structure Gaussian.WeakSolution (W : WhiteNoise P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / (2:ℝ) ≤ γ ∧ γ < 1
  paths : Paths.WeakData P F 2 μ X u
  equation : ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity W γ μ X u paths.predictable f hf

theorem Gaussian.Solution.weakSolution (h : Gaussian.Solution W γ μ X u) :
    Gaussian.WeakSolution W γ μ X u := ⟨h.admissible,h.paths.weakData,h.equation⟩

end Unified
