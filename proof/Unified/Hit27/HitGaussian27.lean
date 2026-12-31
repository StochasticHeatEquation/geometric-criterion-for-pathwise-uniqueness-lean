import SheTheorem.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/- A normalized wider Gaussian absorbs the spatial integral. The resulting
   constant is independent of the mesh, centre and regularization. -/
noncomputable section
open MeasureTheory Set Filter Real SheTheorem
namespace Unified.Hit27

def test (x R u b : ℝ) := (Metric.ball x (3/4*R*√u)).indicator
  (fun _ => ((u^b)^2)⁻¹)

def lag (u : ℝ) := u / (1+|log u|)^2

variable {u v τ R x y z b M : ℝ}

theorem lag_pos (hu : 0 < u) : 0 < lag u := by unfold lag; positivity

theorem lag_small (hu : 0 < u) (hl : 7 ≤ |log u|) : lag u ≤ u/64 := by
  apply div_le_div_of_nonneg_left hu.le (by norm_num : (0:ℝ) < 64)
  nlinarith [sq_nonneg (|log u|-7)]

theorem log_bound (hu : 0 < u) (b M : ℝ) :
    exp (-(u / (4*lag u))) * ((u^b)^2)⁻¹ ≤ exp ((M+2*b)^2) * u^M := by
  have h : u / (4*lag u) = (1+|log u|)^2/4 := by
    have hp : 0 < 1+|log u| := by positivity
    unfold lag
    field_simp
  rw [h,Real.rpow_def_of_pos hu,Real.rpow_def_of_pos hu,sq (exp _),
    ← exp_add,← exp_neg,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  nlinarith [sq_nonneg (log u / 2 + (M+2*b)),sq_abs (log u),abs_nonneg (log u)]

theorem distances (hu : 0 < u) (hR : 8 ≤ R) (hy : y ∉ Metric.ball x (R*√u))
    (hz : y+z ∈ Metric.ball x (3/4*R*√u)) :
    64*u ≤ (x-y)^2 ∧ (x-y)^2 ≤ 16*(0-z)^2 := by
  have he : R*√u ≤ |x-y| := by
    rw [← Real.dist_eq,dist_comm]
    exact le_of_not_gt hy
  have hi : |x-(y+z)| < 3/4*R*√u := by
    rw [← Real.dist_eq,dist_comm]
    exact hz
  have h₁ : 8*√u ≤ |x-y| :=
    (mul_le_mul_of_nonneg_right hR (sqrt_nonneg _)).trans he
  have ht := abs_add_le (x-(y+z)) z
  rw [show x-(y+z)+z=x-y by ring] at ht
  have h₂ : |x-y| ≤ 4 * |z| := by linarith
  constructor
  · have hs := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [mul_pow,sq_sqrt hu.le,sq_abs] at hs
    norm_num at hs
    exact hs
  · have hs := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs,mul_pow,sq_abs] at hs
    simpa only [zero_sub,neg_sq,show (4:ℝ)^2 = 16 by norm_num] using hs

theorem exponent (hu : 0 < u) (ht : 0 < τ) (hs : τ ≤ u/64)
    (hv : 0 < v) (hv' : v ≤ 2*τ) {d z : ℝ}
    (h₁ : 64*u ≤ d^2) (h₂ : d^2 ≤ 16*z^2) :
    -(3*z^2/(8*v)) ≤ -(u/(4*τ)) + -(d^2)/(2*(2*u)) := by
  have a : u/(4*τ) ≤ d^2/(256*τ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ ht.le]
  have b : d^2/(2*(2*u)) ≤ d^2/(256*τ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have c : d^2/(128*τ) ≤ 3*z^2/(8*v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hv' (sq_nonneg d),
      mul_le_mul_of_nonneg_right h₂ ht.le,mul_nonneg (sq_nonneg z) ht.le]
  have e : d^2/(128*τ) = 2*(d^2/(256*τ)) := by ring
  rw [e] at c
  rw [neg_div]
  linarith

theorem dilation (hv : 0 < v) (z : ℝ) :
    heatKernel v z = 2 * heatKernel (4*v) z * exp (-(3*z^2/(8*v))) := by
  have h : 0 < 4*v := by positivity
  have sq : √(2*π*(4*v)) = 2 * √(2*π*v) := by
    rw [show 2*π*(4*v) = 2^2*(2*π*v) by ring,
      sqrt_mul (by positivity),sqrt_sq (by norm_num)]
  simp only [heatKernel,if_pos hv,if_pos h,sq]
  have he : -(z^2)/(2*v) = -(z^2)/(2*(4*v)) + -(3*z^2/(8*v)) := by ring
  rw [he,exp_add,mul_inv_rev]
  ring

theorem point_bound (hu : 0 < u) (hu1 : u ≤ 1) (ht : 0 < τ) (hs : τ ≤ u/64)
    (hv : 0 < v) (hv' : v ≤ 2*τ) (hR : 8 ≤ R) (hy : y ∉ Metric.ball x (R*√u))
    (b z : ℝ) :
    heatKernel v (0-z) * test x R u b (y+z) ≤
      heatKernel (4*v) (0-z) * (2 * √(4*π) * (exp (-(u/(4*τ))) * ((u^b)^2)⁻¹) *
        heatKernel (2*u) (x-y)) := by
  have hf := heatKernel_nonneg (4*v) (0-z)
  have hg := heatKernel_nonneg (2*u) (x-y)
  unfold test
  by_cases hz : y+z ∈ Metric.ball x (3/4*R*√u)
  · rw [indicator_of_mem hz,dilation hv]
    obtain ⟨h₁,h₂⟩ := distances hu hR hy hz
    have he := exp_le_exp.mpr (exponent hu ht hs hv hv' h₁ h₂)
    rw [exp_add] at he
    have hd : exp (-((x-y)^2)/(2*(2*u))) ≤ √(4*π) * heatKernel (2*u) (x-y) := by
      have H : 0 < √(2*π*(2*u)) := by positivity
      calc
        _ = √(2*π*(2*u)) * heatKernel (2*u) (x-y) := by
          rw [heatKernel,if_pos (by positivity),← mul_assoc (√(2*π*(2*u))) _ _,mul_inv_cancel₀ H.ne',one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by
          nlinarith [mul_le_mul_of_nonneg_left hu1 pi_pos.le])) hg
    have hn := he.trans (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hf)) (by positivity : 0 ≤ ((u^b)^2)⁻¹)).trans_eq ?_
    ring
  rw [indicator_of_notMem hz,mul_zero]
  positivity

theorem outside (hu : 0 < u) (hu1 : u ≤ 1) (hl : 7 ≤ |log u|)
    (hv : 0 < v) (hv' : v ≤ 2*lag u) (hR : 8 ≤ R)
    (hy : y ∉ Metric.ball x (R*√u)) (b M : ℝ) :
    (∫ z, heatKernel v (0-z) * test x R u b (y+z)) ≤
      2 * √(4*π) * exp ((M+2*b)^2) * u^M * heatKernel (2*u) (x-y) := by
  let K := 2 * √(4*π) * (exp (-(u/(4*lag u))) * ((u^b)^2)⁻¹) * heatKernel (2*u) (x-y)
  have hv4 : 0 < 4*v := by positivity
  have hi := (integrable_heatKernel_sub hv4 0).mul_const K
  have hnonneg (z : ℝ) : 0 ≤ heatKernel v (0-z) * test x R u b (y+z) :=
    mul_nonneg (heatKernel_nonneg _ _) (indicator_nonneg (fun _ _ => by positivity) _)
  refine (integral_mono_of_nonneg (ae_of_all _ hnonneg) hi
    (ae_of_all _ (point_bound hu hu1 (lag_pos hu) (lag_small hu hl) hv hv' hR hy b))).trans ?_
  rw [integral_mul_const,integral_heatKernel_sub hv4,one_mul]
  unfold K
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_bound hu b M)
    (by positivity : 0 ≤ 2 * √(4*π))) (heatKernel_nonneg _ _)).trans_eq ?_
  ring

end Unified.Hit27
