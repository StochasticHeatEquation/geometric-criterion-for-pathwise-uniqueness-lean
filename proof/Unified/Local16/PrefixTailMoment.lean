import Unified.Local16.MassChange
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

def expTailK (c : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (exp (-c*z)*(2*z))

theorem expTailK_finite {c : ℝ} (hc : 0 < c) : expTailK c ≠ ∞ := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c) (by norm_num) (by norm_num) hc
  have h : IntegrableOn (fun z : ℝ => exp (-c*z)*(2*z)) (Ioi 0) := by
    have he : (fun z : ℝ => exp (-c*z)*(2*z)) = fun z => 2*(z^ (1:ℝ)*exp (-c*z^(1:ℝ))) := by funext z; rw [Real.rpow_one]; ring
    rw [he]; exact hi.const_mul 2
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable (ae_restrict_mem measurableSet_Ioi |>.mono fun z hz => mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num) (show 0 ≤ z from hz.le)))).mpr h

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {f : Ω → ℝ} {c : ℝ}

theorem expTail_square {G : Set Ω} (mG : MeasurableSet G)
    (mf : Measurable f) (nn : ∀ w, 0 ≤ f w)
    (ht : ∀ z ≥ 0, Q (G ∩ {w | z < f w}) ≤ ENNReal.ofReal (exp (-c*z))*Q G) :
    (∫⁻ w in G, ENNReal.ofReal ((f w)^2) ∂Q) ≤ expTailK c * Q G := by
  have eq : (fun w => ENNReal.ofReal ((f w)^2)) =
      (fun w => ENNReal.ofReal (∫ z in 0..f w, 2*z)) := by
    funext w
    congr 1
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  rw [eq,lintegral_comp_eq_lintegral_meas_lt_mul (g := fun z : ℝ => 2*z) (Q.restrict G)
    (ae_of_all _ nn) mf.aemeasurable
    (fun _ _ => (show Continuous (fun z : ℝ => 2*z) from continuous_const.mul continuous_id).intervalIntegrable _ _) 
    (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx => mul_nonneg (by norm_num) (show 0 ≤ x from hx.le))]
  calc
    _ ≤ ∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (exp (-c*z)*(2*z)) * Q G := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Measure.restrict_apply (measurableSet_lt measurable_const mf),inter_comm,
        ENNReal.ofReal_mul (exp_pos _).le]
      calc
        _ ≤ (ENNReal.ofReal (exp (-c*z))*Q G)*ENNReal.ofReal (2*z) := mul_le_mul_left (ht z hz.le) _
        _ = _ := by ac_rfl
    _ = _ := by rw [lintegral_mul_const' _ _ (measure_ne_top Q G)]; rfl

theorem expTail_memLp (hc : 0 < c) (mf : Measurable f) (nn : ∀ w, 0 ≤ f w)
    (ht : ∀ z ≥ 0, Q {w | z < f w} ≤ ENNReal.ofReal (exp (-c*z))) : MemLp f 2 Q := by
  apply (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (mf.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => sq_nonneg (f w))).mp
  have h := expTail_square (Q := Q) (c := c) (G := univ) MeasurableSet.univ mf nn
    (fun z hz => by simpa using ht z hz)
  rw [Measure.restrict_univ,measure_univ,mul_one] at h
  exact (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr (expTailK_finite hc))).ne

end Unified.Local16
#print axioms Unified.Local16.expTail_memLp
