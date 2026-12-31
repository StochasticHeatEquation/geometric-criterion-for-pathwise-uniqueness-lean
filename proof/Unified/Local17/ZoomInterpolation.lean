import Unified.Local17.HeatProbe

/-! Interpolation at the time actually read by unitQ. The coefficient is
variable in b, unlike the fixed 128 versus 256 interpolation in MissControl. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def exponent (b : ℝ) := 128*b/(1+127*b)
def peak (t : ℝ) := (Real.sqrt (2*Real.pi*t))⁻¹
def price (b : ℝ) :=
  peak (1+127*b) / (peak 1 ^ (1-exponent b) * peak 128 ^ exponent b)

variable {b : ℝ}

theorem exponent_mem (hb : b ∈ Ioo (0:ℝ) 1) : exponent b ∈ Ioo (0:ℝ) 1 := by
  have p := hb.1
  unfold exponent
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith [hb.2])⟩

theorem price_pos (hb : 0 < b) : 0 < price b := by unfold price peak; positivity

theorem kernel_interpolate (hb : 0 < b) (x : ℝ) : heatKernel (1+127*b) x =
    price b * (heatKernel 1 x ^ (1-exponent b) * heatKernel 128 x ^ exponent b) := by
  have p : 0 < peak 1 := by unfold peak; positivity
  have q : 0 < peak 128 := by unfold peak; positivity
  have t : 0 < 1+127*b := by positivity
  rw [heatKernel, ite_eq_left t, heatKernel, ite_eq_left zero_lt_one, heatKernel,
    ite_eq_left (by norm_num : (0:ℝ) < 128)]
  change peak (1+127*b) * _ = price b *
    ((peak 1 * _) ^ (1-exponent b) * (peak 128 * _) ^ exponent b)
  rw [Real.mul_rpow p.le (Real.exp_pos _).le, Real.mul_rpow q.le (Real.exp_pos _).le,
    mul_mul_mul_comm _ (Real.exp _ ^ (1-exponent b)), ← Real.exp_mul,
    ← Real.exp_mul, ← Real.exp_add]
  have e : -x^2/(2*1)*(1-exponent b) + -x^2/(2*128)*exponent b =
      -x^2/(2*(1+127*b)) := by unfold exponent; field_simp; ring
  rw [e, price, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

private theorem kernel_mem (μ : FM) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    MemLp (fun x => heatKernel t x ^ u) (ENNReal.ofReal u⁻¹) (μ : Measure ℝ) := by
  refine MemLp.of_bound ((continuous_heatKernel ht).measurable.pow_const u).aestronglyMeasurable
    (heatKernel t 0 ^ u) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (heatKernel_nonneg _ _) _)]
  exact Real.rpow_le_rpow (heatKernel_nonneg _ _) (heatKernel_le_at_zero ht x) hu.le

theorem moment_interpolate (hb : b ∈ Ioo (0:ℝ) 1) (μ : FM) :
    moment μ (1+127*b) ≤ price b *
      (moment μ 1 ^ (1-exponent b) * moment μ 128 ^ exponent b) := by
  let u := 1-exponent b
  let v := exponent b
  let f := fun x => heatKernel 1 x ^ u
  let g := fun x => heatKernel 128 x ^ v
  have up : 0 < u := sub_pos.mpr (exponent_mem hb).2
  have vp : 0 < v := (exponent_mem hb).1
  have pq : Real.HolderConjugate u⁻¹ v⁻¹ := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ up).mpr (sub_lt_self _ vp), by rw [inv_inv, inv_inv]; exact sub_add_cancel _ _⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg pq
    (show 0 ≤ᵐ[(μ : Measure ℝ)] f from ae_of_all _ fun _ =>
      Real.rpow_nonneg (heatKernel_nonneg _ _) _)
    (show 0 ≤ᵐ[(μ : Measure ℝ)] g from ae_of_all _ fun _ =>
      Real.rpow_nonneg (heatKernel_nonneg _ _) _)
    (kernel_mem μ zero_lt_one up) (kernel_mem μ (by norm_num) vp)
  have e (x) : f x ^ u⁻¹ = heatKernel 1 x := by
    unfold f
    rw [← Real.rpow_mul (heatKernel_nonneg _ _),
      mul_inv_cancel₀ up.ne', Real.rpow_one]
  have d (x) : g x ^ v⁻¹ = heatKernel 128 x := by
    unfold g
    rw [← Real.rpow_mul (heatKernel_nonneg _ _), mul_inv_cancel₀ vp.ne', Real.rpow_one]
  simp_rw [e, d, one_div, inv_inv] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (price_pos hb.1).le)
  unfold moment
  simp_rw [kernel_interpolate hb.1, integral_const_mul]
  exact le_rfl

end Unified.Local17.Physical
