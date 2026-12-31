import Unified.Local16.AncestorRelativeSequence14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

/-- The threshold used in the original physical sum is the explicitly
unscaled heat convolution, not a support or density proxy. -/
theorem heatLevel_iff (μ : State) (y k C₃ : ℝ) (i : ℕ) :
    Unified.Laplace30.heatLevel y (h i) k μ ≤ C₃ ↔
      (∫ z, heatKernel (h i) (y-z) ∂μ.toMeasure) ≤ C₃*(h i)^k := by
  unfold Unified.Laplace30.heatLevel
  rw [Real.rpow_neg (hp i).le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos (hp i) _),mul_comm C₃]

theorem normalized_ball {Ω : Type*} (X Y : Paths.Process Ω)
    (s : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B) (w : Ω) :
    normalized X Y s (B.indicator 1) w =
      ((gapState X Y s w : Measure ℝ) B) / ((gapState X Y s w : Measure ℝ) univ) := by
  dsimp only [normalized]
  rw [lintegral_indicator hB]
  simp only [Pi.one_apply,lintegral_const,one_mul,Measure.restrict_apply_univ,div_eq_mul_inv,mul_comm]

/-- Written literally as π_s(B(y,L√h_i)) and the unscaled heat
threshold, with the true original mass-bias law at horizon 2. -/
theorem physicalAncestorObs_original {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Paths.Process Ω) (t : ℝ≥0) (M y L k C₃ : ℝ) (i : ℕ) :
    physicalAncestorObs P X Y t M y L k C₃ i =
    let s := t-(h i).toNNReal
    ∫ w in {w | (∫ z, heatKernel (h i) (y-z) ∂(Y s w).toMeasure) ≤ C₃*(h i)^k},
      (((gapState X Y s w : Measure ℝ) (Metric.ball y (L*r i))) /
       ((gapState X Y s w : Measure ℝ) univ)).toReal ∂Bias.law P (ratio X Y M) 2 := by
  unfold physicalAncestorObs
  dsimp
  have he : {w | Unified.Laplace30.heatLevel y (h i) k (Y (t-(h i).toNNReal) w) ≤ C₃} =
    {w | (∫ z, heatKernel (h i) (y-z) ∂(Y (t-(h i).toNNReal) w).toMeasure) ≤ C₃*(h i)^k} := by
    ext w
    exact heatLevel_iff _ _ _ _ _
  rw [he]
  exact integral_congr_ae (ae_of_all _ fun w => congrArg ENNReal.toReal
    (normalized_ball X Y _ _ measurableSet_ball w))

#print axioms heatLevel_iff
#print axioms normalized_ball
#print axioms physicalAncestorObs_original
end Unified.Local16.Ancestor14
