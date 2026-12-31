import R6Heat
import R6Upper
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv DotCM.Canon
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (whiteRecord WhiteData WhiteLaw)
variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ : ℝ} {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {r : Strong.Reader WhiteData}

theorem upper_white (hξ : 0 < ξ) (hγ : 1/2 ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (Q : NoiseSet) (T : ℝ≥0) :
    let z := fun ω => r (μ,edit Q (whiteRecord W ω))
    let v := leftDensity (Strong.track z)
    let u := amplitude (whole hξ).scheme γ v
    let H := Conv.integrand T 1 u
    ∃ (p : Tail.Pred F H) (f : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞)
      (M : ℝ≥0 → Ω → Conv.Space), Tail.Walsh W Conv.basis p f M ∧
      ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, (v z.1.toNNReal ω z.2 : ℝ) =
        HeatStart.evolve μ z.1 z.2 + heatInput T (cellDensity Q u ω) z + M T ω z := by
  intro z v u H
  have hd : Adapted F (Strong.track z) := fun t =>
    ((state_known W hξ hγ hr μ t).comp (edit_past W t Q)).comp (array_known W t)
  have hp : Paths.PredictableField F.predictable u := amplitude_pred (whole hξ).scheme γ
    (SHEUnified.Group22.PathReader.predictable hd)
  obtain ⟨p,f,M,j,h⟩ := white_horizon W hξ hγ hr μ Q T
  refine ⟨p,f,M,j,?_⟩
  filter_upwards [h] with ω e
  rw [heat_input_eq T Q hp ω]
  exact e

end DotCM.Fields
#check @DotCM.Fields.upper_white
#print axioms DotCM.Fields.upper_white
