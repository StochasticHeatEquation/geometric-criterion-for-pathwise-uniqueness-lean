import Actual.WeakExistence
import Actual.FullSolution

/-! A client of the original solution types. The second pair of statements quantifies
over arbitrary weak solutions, with the time chosen before the null set. -/
open MeasureTheory SheTheorem Unified SHEClosed.Actual
open scoped NNReal
namespace SHEUnified
variable {γ : ℝ}

theorem gaussian_exists (μ : FiniteMeasure ℝ) (hμ : μ ≠ 0)
    (hg : 1 / (2 : ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R)
      (_ : H.IsRightContinuous) (W : WhiteNoise R H) (Y : Paths.Process Λ)
      (u : Paths.Field Λ), Gaussian.Solution W γ μ Y u :=
  Tight.gaussian_nonempty μ hμ hg hg'

theorem stable_exists (μ : FiniteMeasure ℝ) (a : Stable.Index) (hμ : μ ≠ 0)
    (hg : 1 / a.val ≤ γ) (hg' : γ < 1) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R)
      (_ : H.IsRightContinuous) (D : Stable.MarkedPRM a R H) (Y : Paths.Process Λ)
      (u : Paths.Field Λ), Stable.LocalSolution D γ μ Y u :=
  Tight.stable_nonempty μ a hμ hg hg'

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem gaussian_fixed (h : Gaussian.WeakSolution W γ μ X u) (T : ℝ≥0) (ht : 0 < T) :
    ∃ f : ℝ → Ω → ℝ≥0, Measurable[(borel ℝ).prod (F T)] (Function.uncurry f) ∧
      ∀ᵐ ω ∂P, Continuous (fun x => f x ω) ∧
        (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => f x ω) := by
  have s := Regularity.gaussian_continuous h ht
  exact ⟨Regularity.continuousProfile μ X ht, s.measurable, s.fixed⟩

theorem stable_fixed (h : Stable.LocalWeakSolution D γ μ X u) (T : ℝ≥0) (ht : 0 < T) :
    ∃ f : ℝ → Ω → ℝ≥0, Measurable[(borel ℝ).prod (F T)] (Function.uncurry f) ∧
      ∀ᵐ ω ∂P, Continuous (fun x => f x ω) ∧
        (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => f x ω) := by
  have s := Regularity.stable_continuous h ht
  exact ⟨Regularity.continuousProfile μ X ht, s.measurable, s.fixed⟩

end SHEUnified
