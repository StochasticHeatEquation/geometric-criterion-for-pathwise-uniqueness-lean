import Unified.Local16.RegBoundsActual
import OrderedWindow

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

variable {ξ : ℝ} {A : Set ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

def weak_of_full (h : Paths.PathData P F α μ X u) : Paths.WeakData P F α μ X u :=
  ⟨h.adapted,h.initial,h.cadlag,h.gaussian,h.predictable,h.leftDensity⟩

theorem white_to_scheme {W : WhiteNoise P F}
    (hξ : 0 < ξ) (hI : A.OrdConnected) (hB : (2:ℝ) < 2 → Bornology.IsBounded A)
    (hFull : (2:ℝ) = 2 → A = Set.univ)
    (hg : 1/(2:ℝ) ≤ γ) (hu : γ < 1) (hx : WhiteEquation W (shifted A ξ γ) μ X u) :
    WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u := by
  refine ⟨⟨hg,hu⟩,weak_of_full hx.paths,fun f hf => ?_⟩
  obtain ⟨hp,hl,he⟩ := hx.equation f hf
  have eq : Gaussian.integrand 1 (SHEClosed.Actual.amplitude (.regularized ξ hξ A hI hB hFull) γ u)
      (fun z => f z.2) = testField (shifted A ξ γ) u f := by
    funext t w y
    simp only [Gaussian.integrand,SHEClosed.Actual.amplitude,testField,Real.rpow_one,shifted,max_eq_right (NNReal.coe_nonneg _)]
    split
    · rename_i h
      rw [Set.indicator_of_mem h,Real.coe_toNNReal _ (sub_nonneg.mpr
        (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left (NNReal.coe_nonneg _)) (by linarith : 0 ≤ γ)))]
    · rename_i h
      rw [Set.indicator_of_notMem h,NNReal.coe_zero]
  have pp := Gaussian.predictable_integrand
    (amplitude_pred (.regularized ξ hξ A hI hB hFull) γ hx.paths.predictable) 1
    (hf.1.continuous.measurable.comp measurable_snd)
  have ll : LocallySquareIntegrable P (Gaussian.integrand 1
      (SHEClosed.Actual.amplitude (.regularized ξ hξ A hI hB hFull) γ u) (fun z => f z.2)) := eq.symm ▸ hl
  have hE : localIntegral W pp ll = localIntegral W hp hl := by congr
  obtain ⟨w,hw⟩ := he.exists
  refine ⟨hw.1,ll,?_⟩
  filter_upwards [he] with ω hω
  simpa only [hE] using hω.2

theorem marked_to_scheme {a : Stable.Index} {D : MarkedPRM a P F}
    (hξ : 0 < ξ) (hI : A.OrdConnected) (hB : a.val < 2 → Bornology.IsBounded A)
    (hFull : a.val = 2 → A = Set.univ)
    (hg : 1/a.val ≤ γ) (hu : γ < 1) (hx : JumpEquation D (shifted A ξ γ) μ X u) :
    MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ X u := by
  refine ⟨⟨hg,hu⟩,weak_of_full hx.paths,fun f hf => ?_⟩
  obtain ⟨I,hi,he⟩ := hx.equation f hf
  have eq : (fun z : Ω × Point => markField 1 (SHEClosed.Actual.amplitude (.regularized ξ hξ A hI hB hFull) γ u)
      f z.1 z.2) = markTest (shifted A ξ γ) u f := by
    funext z
    have hg0 := ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hg).le
    simp only [markField,SHEClosed.Actual.amplitude,markTest,testField,Real.rpow_one,shifted,max_eq_right (NNReal.coe_nonneg _)]
    split
    · rename_i h
      rw [Set.indicator_of_mem h,Real.coe_toNNReal _ (sub_nonneg.mpr
        (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left (NNReal.coe_nonneg _)) hg0))]
    · rename_i h
      rw [Set.indicator_of_notMem h,NNReal.coe_zero]
  obtain ⟨w,hw⟩ := he.exists
  refine ⟨hw.1,I,?_,he.mono fun ω h => h.2⟩
  rwa [eq]

end SHEUnified.DC30
end
#check SHEUnified.DC30.white_to_scheme
#print axioms SHEUnified.DC30.white_to_scheme
#check SHEUnified.DC30.marked_to_scheme
#print axioms SHEUnified.DC30.marked_to_scheme
