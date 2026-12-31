import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace SHEUnified.Group12.Slice

structure Cut (R : ℝ) where
  g : C(ℝ,ℝ)
  center : ∀ x ∈ Icc (-R) R, g x = 1
  supp : HasCompactSupport g
  range : ∀ x, g x ∈ Icc (0:ℝ) 1

theorem make_cut (R : ℝ) : Nonempty (Cut R) := by
  let g : C(ℝ,ℝ) := ⟨fun x => max 0 (min 1 (R+1-|x|)),by fun_prop⟩
  refine ⟨g,?_,?_,?_⟩
  · intro x hx
    change max 0 (min 1 (R+1-|x|)) = 1
    rw [min_eq_left (by linarith [abs_le.mpr hx] : 1 ≤ R+1-|x|),max_eq_right zero_le_one]
  · have h : Function.support g ⊆ Icc (-(R+1)) (R+1) := by
      intro x hx
      apply abs_le.mp
      by_contra! lt
      apply hx
      change max 0 (min 1 (R+1-|x|)) = 0
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal h isClosed_Icc)
  · intro x
    exact ⟨le_max_left (0:ℝ) (min 1 (R+1-|x|)),
      max_le (zero_le_one : (0:ℝ) ≤ 1) (min_le_left 1 (R+1-|x|))⟩

variable {R : ℝ}
def Cut.crop (c : Cut R) (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity fun x => ENNReal.ofReal (c.g x)

theorem Cut.restricted (c : Cut R) (μ : Measure ℝ) :
    c.crop μ ≤ μ.restrict (tsupport c.g) := by
  have ms : MeasurableSet (tsupport c.g) := (isClosed_tsupport _).measurableSet
  have le : (fun x => ENNReal.ofReal (c.g x)) ≤ᵐ[μ]
      (tsupport c.g).indicator (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards with x
    by_cases h : x ∈ tsupport c.g
    · rw [indicator_of_mem h]
      exact ENNReal.ofReal_le_one.mpr (c.range x).2
    rw [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport h,ENNReal.ofReal_zero]
  have cmp := withDensity_mono le
  rw [withDensity_indicator ms] at cmp
  exact cmp.trans_eq withDensity_one

theorem Cut.below (c : Cut R) (μ : Measure ℝ) : c.crop μ ≤ μ :=
  (c.restricted μ).trans Measure.restrict_le_self

theorem Cut.finite (c : Cut R) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    IsFiniteMeasure (c.crop μ) := by
  refine ⟨lt_of_le_of_lt (c.restricted μ univ) ?_⟩
  rw [Measure.restrict_apply_univ]
  exact c.supp.measure_lt_top

theorem Cut.mass (c : Cut R) (μ : Measure ℝ) :
    c.crop μ (Icc (-R) R) = μ (Icc (-R) R) := by
  rw [Cut.crop,withDensity_apply _ measurableSet_Icc]
  have e : (fun x => ENNReal.ofReal (c.g x)) =ᵐ[μ.restrict (Icc (-R) R)]
      (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [c.center x hx,ENNReal.ofReal_one]
  rw [lintegral_congr_ae e,lintegral_const,Measure.restrict_apply_univ,one_mul]

theorem Cut.read (c : Cut R) (μ : Measure ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂c.crop μ) = ∫ x, c.g x * f x ∂μ := by
  let q := fun x => (c.g x).toNNReal
  have mq : Measurable q := c.g.continuous.measurable.real_toNNReal
  have e : c.crop μ = μ.withDensity (fun x => (q x : ℝ≥0∞)) := rfl
  rw [e,integral_withDensity_eq_integral_smul mq]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (q x : ℝ) * f x = _
  rw [show (q x : ℝ) = c.g x from Real.coe_toNNReal _ (c.range x).1]

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.make_cut
#print axioms SHEUnified.Group12.Slice.make_cut
#check SHEUnified.Group12.Slice.Cut.restricted
#print axioms SHEUnified.Group12.Slice.Cut.restricted
#check SHEUnified.Group12.Slice.Cut.below
#print axioms SHEUnified.Group12.Slice.Cut.below
#check SHEUnified.Group12.Slice.Cut.finite
#print axioms SHEUnified.Group12.Slice.Cut.finite
#check SHEUnified.Group12.Slice.Cut.mass
#print axioms SHEUnified.Group12.Slice.Cut.mass
#check SHEUnified.Group12.Slice.Cut.read
#print axioms SHEUnified.Group12.Slice.Cut.read
