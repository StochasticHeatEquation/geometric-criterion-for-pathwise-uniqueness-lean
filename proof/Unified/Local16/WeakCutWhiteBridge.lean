import Unified.Local16.WeakCutWhiteBase

open MeasureTheory ProbabilityTheory SheTheorem Unified Filter Set
open Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
  {ξ γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {A : Set ℝ}

theorem WeakCutWhite.of_white {hξ : 0 < ξ} {hI : A.OrdConnected}
    {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u) :
    WeakCutWhite W (shifted A ξ γ) μ X u := by
  refine ⟨hx.data,fun f hf => ?_⟩
  obtain ⟨hi,l,he⟩ := hx.equation f hf
  have e : Gaussian.integrand 1 (SHEClosed.Actual.amplitude (.regularized ξ hξ A hI hB hFull) γ u)
      (fun z => f z.2) = testField (shifted A ξ γ) u f := by
    funext t w y
    have hg : 0 ≤ γ := (by norm_num : 0 ≤ (1:ℝ)/2).trans hx.range.1
    simp only [Gaussian.integrand,SHEClosed.Actual.amplitude,testField,Real.rpow_one,shifted,max_eq_right (NNReal.coe_nonneg _)]
    split
    · rename_i h
      rw [indicator_of_mem h,Real.coe_toNNReal _ (sub_nonneg.mpr
        (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left (NNReal.coe_nonneg _)) hg))]
    · rename_i h
      rw [indicator_of_notMem h,NNReal.coe_zero]
  have hp := Gaussian.predictable_integrand
    (SHEClosed.Actual.amplitude_pred (.regularized ξ hξ A hI hB hFull) γ hx.data.predictable) 1
      (hf.1.continuous.measurable.comp measurable_snd)
  have hp' : PredictableField F (testField (shifted A ξ γ) u f) := e ▸ hp
  have l' : LocallySquareIntegrable P (testField (shifted A ξ γ) u f) := e ▸ l
  refine ⟨hp',l',?_⟩
  have eq : localIntegral W hp l = localIntegral W hp' l' := by subst_vars; congr
  filter_upwards [he] with w hw
  exact ⟨hi,fun t => by simpa only [eq] using hw t⟩

end Unified.Couple
#print axioms Unified.Couple.WeakCutWhite.of_white
