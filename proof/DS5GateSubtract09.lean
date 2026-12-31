import DS5GateNoise09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16 Unified.Local16.Strong
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
open DotCM DotCM.Canon DotCM.Mix
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv Topology RealInnerProductSpace
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ ξ : ℝ} {u v : Paths.Field Ω}
    {X Y : Paths.Process Ω} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild

theorem gap_test (hp : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (X Y : Paths.Process Ω) (φ : ℝ → ℝ) :
    testedCoeff (gap (whole hp) γ (leftDensity X) (leftDensity Y)) (fun q => φ q.2) =
      DotCM.tested ξ γ Y φ - DotCM.tested ξ γ X φ := by
  rw [test_eq hp hγ,test_eq hp hγ]
  funext s z y
  simp only [testedCoeff,gap,diff,Gaussian.integrand,Pi.sub_apply,Real.rpow_one,mul_sub]

theorem noise_subtract (W : WhiteNoise P G) (hp : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    {φ : ℝ → ℝ} (hφ : IsTest φ)
    (pu : PredictableField G (DotCM.tested ξ γ X φ))
    (lu : LocallySquareIntegrable P (DotCM.tested ξ γ X φ))
    (pv : PredictableField G (DotCM.tested ξ γ Y φ))
    (lv : LocallySquareIntegrable P (DotCM.tested ξ γ Y φ))
    (p : Tail.Pred G (gap (whole hp) γ (leftDensity X) (leftDensity Y)))
    (l : LocallySquareIntegrable P (gap (whole hp) γ (leftDensity X) (leftDensity Y)))
    (hf : ∀ᵐ z ∂P, Tail.clock 2 0 1 (gap (whole hp) γ (leftDensity X) (leftDensity Y)) z ≠ ∞) :
    ∀ᵐ z ∂P, ∀ t ≤ (1 : ℝ≥0),
      (white_window W p hf).noise t (fun q => φ q.2) z =
        Real.sqrt 2 * localIntegral W pv lv t z - Real.sqrt 2 * localIntegral W pu lu t z := by
  let h : WhiteInput W (gap (whole hp) γ (leftDensity X) (leftDensity Y)) := ⟨p,l⟩
  obtain ⟨B,hB⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hb : Good (fun q => φ q.2) :=
    ⟨hφ.1.continuous.measurable.comp measurable_snd,B,fun q => hB _⟩
  have ht (t : ℝ≥0) :
      ∀ᵐ z ∂P, h.noise t (fun q => φ q.2) z =
        Real.sqrt 2 * localIntegral W pv lv t z - Real.sqrt 2 * localIntegral W pu lu t z := by
    filter_upwards [walsh_local_sub W pv pu (h.testPred hb) (gap_test hp hγ X Y φ)
      lv lu (h.testLocal hb) t] with z hz
    rw [WhiteInput.noise,dite_eq_left hb,hz,mul_sub]
  filter_upwards [noise_window h (white_window W p hf) hφ,
    ae_all_iff.mpr fun n => ht (TopologicalSpace.denseSeq ℝ≥0 n)] with z hz eq t tm
  rw [hz t tm]
  have cu := (localIntegral_spec W pu lu).1.1 z
  have cv := (localIntegral_spec W pv lv).1.1 z
  exact congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
    (h.noise_continuous hb z) ((continuous_const.mul cv).sub (continuous_const.mul cu))
    (funext eq)) t

#print axioms gap_test
#print axioms noise_subtract
end DS5.Gate09
