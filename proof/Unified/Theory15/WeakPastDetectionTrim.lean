import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import G10Drift.Tail
import Unified.Theory15.WeakPastDetectionTransport

/-! Smoothly truncate initial states, including the case when all mass
is lost. The key variance after pulling the output weight back is
1+127*b, strictly smaller than 128 for every 0 < b < 1. -/
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace Unified.Local17.Physical
variable {R L d b k : ℝ} {K : Law}

def boundaryCut (R : ℝ) (hR : 0 < R) : ContDiffBump (0:ℝ) :=
  ⟨R,2*R,hR,by linarith⟩

theorem boundary_cut_measure_le (hR : 0 < R) (μ : FM) :
    (μ : Measure ℝ).withDensity (fun x => ENNReal.ofReal (boundaryCut R hR x)) ≤
      (μ : Measure ℝ) := by
  have le : (fun x => ENNReal.ofReal (boundaryCut R hR x)) ≤ᵐ[(μ : Measure ℝ)] 1 :=
    ae_of_all _ fun _ => (ENNReal.ofReal_le_ofReal (boundaryCut R hR).le_one).trans_eq
      ENNReal.ofReal_one
  exact (withDensity_mono le).trans_eq withDensity_one

def boundaryTrim (hR : 0 < R) (μ : FM) : FM :=
  ⟨(μ : Measure ℝ).withDensity (fun x => ENNReal.ofReal (boundaryCut R hR x)),
    isFiniteMeasure_of_le _ (boundary_cut_measure_le hR μ)⟩

theorem boundary_trim_test (hR : 0 < R) (μ : FM) (g : ℝ → ℝ) :
    (∫ x, g x ∂(boundaryTrim hR μ : Measure ℝ)) =
      ∫ x, boundaryCut R hR x * g x ∂(μ : Measure ℝ) := by
  let χ := boundaryCut R hR
  have fin : ∀ᵐ x ∂(μ : Measure ℝ), ENNReal.ofReal (χ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  change (∫ x, g x ∂(μ : Measure ℝ).withDensity (fun x => ENNReal.ofReal (χ x))) =
    ∫ x, χ x * g x ∂(μ : Measure ℝ)
  rw [integral_withDensity_eq_integral_toReal_smul χ.continuous.measurable.ennreal_ofReal fin]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal χ.nonneg]

theorem boundary_trim_inside (hR : 0 < R) (μ : FM) :
    (boundaryTrim hR μ : Measure ℝ) {x : ℝ | 2*R < |x|} = 0 := by
  let χ := boundaryCut R hR
  let E := {x : ℝ | 2*R < |x|}
  have me : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable : Measurable (fun x : ℝ => |x|))
  change (μ : Measure ℝ).withDensity (fun x => ENNReal.ofReal (χ x)) E = 0
  rw [withDensity_apply _ me]
  have z : (fun x => ENNReal.ofReal (χ x)) =ᵐ[(μ : Measure ℝ).restrict E] 0 := by
    filter_upwards [ae_restrict_mem me] with x hx
    have ex : χ x = 0 := by
      apply χ.zero_of_le_dist
      rw [Real.dist_eq,sub_zero]
      exact (show 2*R < |x| from hx).le
    simp [ex]
  rw [lintegral_congr_ae z]
  simp

theorem boundary_trim_level (hR : 0 < R) (μ : FM) :
    moment (boundaryTrim hR μ) 128 ≤ moment μ 128 := by
  have le : (boundaryTrim hR μ : Measure ℝ) ≤ (μ : Measure ℝ) :=
    boundary_cut_measure_le hR μ
  have e := ordered_variation le (by norm_num : (0:ℝ) < 128)
  exact sub_nonneg.mp ((tail_nonneg _ _).trans_eq e)

set_option maxHeartbeats 1500000 in
theorem boundary_trim_input (hb : b ∈ Ioo (0:ℝ) 1) (k : ℝ)
    (hl : 0 < L) (hd : 0 < d) :
    ∃ R : ℝ, ∃ hR : 0 < R, ∀ μ : FM, moment μ 128 ≤ L →
      b ^ (-k) * moment (variation μ (boundaryTrim hR μ)) (1+127*b) ≤ d := by
  let t := 1+127*b
  have tp : 0 < t := by unfold t; linarith [hb.1]
  have lt : t < 128 := by unfold t; linarith [hb.2]
  have bp := Real.rpow_pos_of_pos hb.1 (-k)
  let a := d / (b^(-k)*L)
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨R,hR,tail⟩ := SHEUnified.Group10Drift.gaussian_exterior tp lt pa
  refine ⟨R,hR,?_⟩
  intro μ hμ
  let χ := boundaryCut R hR
  have le : (boundaryTrim hR μ : Measure ℝ) ≤ (μ : Measure ℝ) :=
    boundary_cut_measure_le hR μ
  have point (x : ℝ) : heatKernel t x - χ x * heatKernel t x ≤ a * heatKernel 128 x := by
    rcases le_or_gt |x| R with inner|outer
    · have one : χ x = 1 := by
        apply χ.one_of_mem_closedBall
        rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
        exact inner
      rw [one,one_mul,sub_self]
      exact mul_nonneg pa.le (heatKernel_nonneg _ _)
    exact (sub_le_self _ (mul_nonneg χ.nonneg (heatKernel_nonneg _ _))).trans (tail x outer)
  have j : Integrable (fun x => χ x * heatKernel t x) (μ : Measure ℝ) := by
    apply (moment_int μ tp).mono' (χ.continuous.mul
      (continuous_heatKernel tp)).measurable.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖χ x * heatKernel t x‖ ≤ heatKernel t x
    rw [Real.norm_of_nonneg (mul_nonneg χ.nonneg (heatKernel_nonneg _ _))]
    exact mul_le_of_le_one_left (heatKernel_nonneg _ _) χ.le_one
  have bound : moment (variation μ (boundaryTrim hR μ)) t ≤ a * moment μ 128 := by
    rw [ordered_variation le tp,moment,moment,boundary_trim_test,← integral_sub (moment_int μ tp) j]
    exact (integral_mono ((moment_int μ tp).sub j)
      ((moment_int μ (by norm_num : (0:ℝ)<128)).const_mul a) point).trans_eq
        (integral_const_mul _ _)
  refine (mul_le_mul_of_nonneg_left
    (bound.trans (mul_le_mul_of_nonneg_left hμ pa.le)) bp.le).trans_eq ?_
  calc
    _ = a * (b ^ (-k) * L) := by ring
    _ = d := div_mul_cancel₀ _ (mul_pos bp hl).ne'

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_cut_measure_le
#print axioms Unified.Local17.Physical.boundary_cut_measure_le
#check @Unified.Local17.Physical.boundary_trim_test
#print axioms Unified.Local17.Physical.boundary_trim_test
#check @Unified.Local17.Physical.boundary_trim_inside
#print axioms Unified.Local17.Physical.boundary_trim_inside
#check @Unified.Local17.Physical.boundary_trim_level
#print axioms Unified.Local17.Physical.boundary_trim_level
#check @Unified.Local17.Physical.boundary_trim_input
#print axioms Unified.Local17.Physical.boundary_trim_input
