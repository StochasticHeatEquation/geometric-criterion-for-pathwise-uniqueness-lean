import Actual.PrescribedWhite
import Actual.PoissonSource
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace
variable (μ : FiniteMeasure ℝ)

def auxiliaryIndex : Index := ⟨3/2,by norm_num⟩

/-- No input sample space or driving measure, for every stable index and finite
nonzero start. The returned driver and filtration are the original types. -/
theorem stable_nonempty (δ : Index) (hμ : μ ≠ 0) (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (D : MarkedPRM δ R H) (Y : Paths.Process Λ) (u : Paths.Field Λ), LocalSolution D γ μ Y u := by
  obtain ⟨Q,hQ,D,_,_,_,_,hC,hR,_,Y,hY⟩ := stable_exists (madeDriver δ) μ hμ hg hg'
  exact ⟨Extension Q,inferInstance,extended Q,inferInstance,joined Q (sourceFiltration δ),hC,hR,D,Y,_,hY⟩

/-- The Gaussian endpoint with no auxiliary process supplied by the caller. -/
theorem gaussian_nonempty (hμ : μ ≠ 0) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (W : WhiteNoise R H) (Y : Paths.Process Λ) (u : Paths.Field Λ), Gaussian.Solution W γ μ Y u := by
  obtain ⟨ν,G,W,hC,hR,_,Y,hY⟩ := gaussian_exists (madeDriver auxiliaryIndex) μ hμ hg hg'
  exact ⟨Samples ν,inferInstance,sampleLaw ν,inferInstance,G,hC,hR,W,Y,_,hY⟩

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- Weak existence above any prescribed white noise. Every input event is
retained by a probability-preserving projection and the chosen versions of
all white noise observations pull back pointwise. -/
theorem gaussian_prescribed (W : WhiteNoise P F) (hμ : μ ≠ 0) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ (Q : Measure (Ω × State)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (extended Q) (joined Q F)),
      MeasurePreserving (outcome Q) (extended Q) P ∧
      (∀ t, (F t).comap (outcome Q) ≤ joined Q F t) ∧
      (∀ A, V.value A = W.value A ∘ outcome Q) ∧
      (joined Q F).IsComplete (extended Q) ∧ (joined Q F).IsRightContinuous ∧
      path (display (Prod.fst ∘ added Q)) = Prod.fst ∘ added Q ∧
      ∃ Y : Paths.Process (Extension Q), Gaussian.Solution V γ μ Y (display (Prod.fst ∘ added Q)) := by
  obtain ⟨Q,hQ,V,hp,hf,he,h⟩ := gaussian_over μ hg hg' W (madeDriver auxiliaryIndex) hμ
  exact ⟨Q,hQ,V,hp,hf,he,inferInstance,inferInstance,h⟩

end SHEClosed.Actual.Tight
