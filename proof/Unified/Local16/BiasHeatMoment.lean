import Unified.Local16.Normalized
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

def squareTest (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (y^2)
def fourthTest (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (y^4)
def gaussFourth : ℝ≥0∞ := ∫⁻ z : ℝ, fourthTest z ∂gaussianReal 0 1

theorem gaussFourth_finite : gaussFourth ≠ ∞ := by
  have hi := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow' (p := 4)
  have h : Integrable (fun z : ℝ => z^4) (gaussianReal 0 1) := by
    convert hi using 1
    funext z
    simp only [id_eq,Real.norm_eq_abs,← abs_pow]
    rw [abs_of_nonneg (by positivity)]
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable (ae_of_all _ fun z => by positivity)).mpr h

theorem heatBorel_square {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    heatBorel t squareTest y = squareTest y+ENNReal.ofReal t := by
  let G := gaussianReal 0 1
  have hs : MemLp (fun z : ℝ => z) 2 G := memLp_id_gaussianReal 2
  have hi : Integrable (fun z : ℝ => z) G := hs.integrable (by norm_num)
  have h₂ : ∫ z : ℝ, z^2 ∂G = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (show AEMeasurable (fun z : ℝ => z) (gaussianReal 0 1) from measurable_id.aemeasurable),integral_id_gaussianReal] at h
    simpa [G] using h
  have e : (fun z : ℝ => (sqrt t*z+y)^2) =
      ((fun z : ℝ => t*z^2)+(fun z : ℝ => (2*sqrt t*y)*z))+(fun _ : ℝ => y^2) := by
    funext z
    simp only [Pi.add_apply]
    nlinarith only [Real.sq_sqrt ht]
  have hI : Integrable (fun z : ℝ => (sqrt t*z+y)^2) G := by
    rw [e]
    exact ((hs.integrable_sq.const_mul t).add (hi.const_mul (2*sqrt t*y))).add (integrable_const _)
  unfold heatBorel squareTest
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun z => sq_nonneg (sqrt t*z+y)),
    e,integral_add' ((hs.integrable_sq.const_mul t).add (hi.const_mul (2*sqrt t*y))) (integrable_const _),
    integral_add' (hs.integrable_sq.const_mul t) (hi.const_mul (2*sqrt t*y)),integral_const_mul,integral_const_mul]
  rw [h₂,integral_id_gaussianReal]
  simp only [mul_one,mul_zero,add_zero,integral_const,probReal_univ,one_smul]
  rw [add_comm,ENNReal.ofReal_add (sq_nonneg _) ht]

theorem heatBorel_fourth {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    heatBorel t fourthTest y ≤ 8*(fourthTest y+ENNReal.ofReal (t^2)*gaussFourth) := by
  unfold heatBorel fourthTest gaussFourth
  have hp (z : ℝ) : (sqrt t*z+y)^4 ≤ 8*(y^4+t^2*z^4) := by
    have h₁ : (sqrt t*z+y)^2 ≤ 2*((sqrt t*z)^2+y^2) := by nlinarith [sq_nonneg (sqrt t*z-y)]
    have h₂ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    have h₃ : ((sqrt t*z)^2+y^2)^2 ≤ 2*((sqrt t*z)^4+y^4) := by nlinarith [sq_nonneg ((sqrt t*z)^2-y^2)]
    have h₄ : (sqrt t*z)^4 = t^2*z^4 := by rw [mul_pow,show (sqrt t)^4=(sqrt t^2)^2 by ring,Real.sq_sqrt ht]
    nlinarith only [h₂,h₃,h₄]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (8*(y^4+t^2*z^4)) ∂gaussianReal 0 1 :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hp z)
    _ = _ := by
      have e : (fun z : ℝ => ENNReal.ofReal (8*(y^4+t^2*z^4))) = fun z => 8*(ENNReal.ofReal (y^4)+ENNReal.ofReal (t^2)*ENNReal.ofReal (z^4)) := by
        funext z
        rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (8:ℝ)),ENNReal.ofReal_add (by positivity : 0 ≤ y^4) (by positivity : 0 ≤ t^2*z^4),ENNReal.ofReal_mul (sq_nonneg t)]
        norm_num
      rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl

end Unified.Local16
#print axioms Unified.Local16.heatBorel_square
#print axioms Unified.Local16.heatBorel_fourth
