import DotBias6.ActualPRM
import Actual.OrderedData
import Unified.Local16.RegBoundsActual
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open SheTheorem Stable Gaussian SHEClosed.Actual SHEClosed.Actual.Tight.Series
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {D : MarkedPRM a P F}
  {γ ξ : ℝ} {A : Set ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}

structure L28Jump (D : MarkedPRM a P F) (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ)
    (Z : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  paths : Paths.WeakData P F a.val μ Z u
  equation : ∀ f, IsTest f → ∃ I, Compensated D (markTest b u f) I ∧
    Shift.Dynamics P (fun _ => μ) Z f I
open SHEClosed.Conditional (Scheme)
#check @Scheme.regularized
#check @Lip.Coefficient.nonneg
theorem L28Jump.of_marked {hξ : 0 < ξ} {hI} {hB} {hFull}
    (ha : MeasurableSet A)
    (hx : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ Z u) :
    L28Jump D (shifted A ξ γ) μ Z u := by
  refine ⟨hx.data,fun f hf => ?_⟩
  obtain ⟨hi,I,hI',he⟩ := hx.equation f hf
  have eq : (fun z : Ω × Point => markField 1 (amplitude (.regularized ξ hξ A hI hB hFull) γ u)
      f z.1 z.2) = markTest (shifted A ξ γ) u f := by
    funext z
    have hg := ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hx.range.1).le
    simp only [markField,amplitude,markTest,testField,Real.rpow_one,shifted,
      max_eq_right (NNReal.coe_nonneg _)]
    split
    · rename_i h
      rw [Set.indicator_of_mem h,Real.coe_toNNReal _ (sub_nonneg.mpr
        (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left (NNReal.coe_nonneg _)) hg))]
    · rename_i h
      rw [Set.indicator_of_notMem h,NNReal.coe_zero]
  rw [eq] at hI'
  exact ⟨I,hI',he.mono fun _ hw => ⟨hi,hw⟩⟩
end Unified.Couple
