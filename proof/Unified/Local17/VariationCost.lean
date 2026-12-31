import Unified.Local17.PhysicalKernel
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! The exact spliceCost of SpliceBounds (24c8b2aa), including comparisons
with zero. The finite starts need not have Lebesgue densities. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def variation (μ ν : FM) : FM :=
  ⟨((μ : Measure ℝ).toSignedMeasure - (ν : Measure ℝ).toSignedMeasure).totalVariation,
    inferInstance⟩

theorem le_variation_add (μ ν : FM) :
    (μ : Measure ℝ) ≤ (variation μ ν : Measure ℝ) + (ν : Measure ℝ) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  let σ := (μ : Measure ℝ).toSignedMeasure - (ν : Measure ℝ).toSignedMeasure
  have e := σ.apply_eq_posPart_real_sub_negPart_real hs
  have a : σ s = (μ : Measure ℝ).real s - (ν : Measure ℝ).real s :=
    Measure.toSignedMeasure_sub_apply hs
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ : Measure ℝ).real s ≤ (σ.totalVariation + (ν : Measure ℝ)).real s
  rw [measureReal_add_apply, SignedMeasure.totalVariation, measureReal_add_apply]
  linarith [measureReal_nonneg (μ := σ.toJordanDecomposition.negPart) (s := s)]

theorem variation_symm (μ ν : FM) : variation μ ν = variation ν μ := by
  apply Subtype.ext
  change ((μ : Measure ℝ).toSignedMeasure - (ν : Measure ℝ).toSignedMeasure).totalVariation =
    ((ν : Measure ℝ).toSignedMeasure - (μ : Measure ℝ).toSignedMeasure).totalVariation
  rw [← neg_sub, SignedMeasure.totalVariation_neg]

theorem moment_diff (μ ν : FM) : |moment μ 1 - moment ν 1| ≤
    Real.sqrt 128 * moment (variation μ ν) 128 := by
  have bound (x y : FM) : moment x 1 - moment y 1 ≤ moment (variation x y) 1 := by
    have i := moment_int (variation x y) zero_lt_one
    have j := moment_int y zero_lt_one
    have h := integral_mono_measure (le_variation_add x y)
      (ae_of_all _ fun _ => heatKernel_nonneg 1 _) (i.add_measure j)
    rw [integral_add_measure i j] at h
    exact sub_le_iff_le_add.mpr h
  have lo := bound ν μ
  rw [variation_symm ν μ] at lo
  apply (abs_sub_le_iff.mpr ⟨bound μ ν, lo⟩).trans
  by_cases h : variation μ ν = 0
  · simp [h]
  · exact narrow_le ⟨variation μ ν, h⟩

def state : Option State → FM
  | none => 0
  | some μ => μ.val

def cost (x y : Option State) := moment (variation (state x) (state y)) 128

theorem cost_nonneg (x y) : 0 ≤ cost x y := integral_nonneg fun _ => heatKernel_nonneg _ _

theorem cost_controls (x y : Option State) :
    |extZero Z x - extZero Z y| ≤ Real.sqrt 128 * cost x y := by
  have e (t : Option State) : extZero Z t = moment (state t) 1 := by
    cases t <;> simp [extZero, state, Z]
  rw [e, e]
  exact moment_diff _ _

end Unified.Local17.Physical
