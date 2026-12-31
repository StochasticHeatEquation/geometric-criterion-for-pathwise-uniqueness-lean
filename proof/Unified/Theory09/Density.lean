import Unified.Theory09.Diagonal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter Topology
noncomputable section
namespace Unified.Theory09

/-- a = √(c/h), w = h^(-k) p_h(x-·). The Jacobian and the exact
heat denominator z are both retained. -/
def normalized (a x z : ℝ) (w u : ℝ → ℝ) (t : ℝ) :=
  (a*z)⁻¹ * (w (x+a⁻¹*t) * u (x+a⁻¹*t))

theorem normalized_push (a x z : ℝ) (ha : 0 < a) (w u g : ℝ → ℝ) :
    (∫ t, normalized a x z w u t * g t) =
      z⁻¹ * ∫ y, w y * u y * g (a*(y-x)) := by
  let F := fun y => w y * u y * g (a*(y-x))
  have he (t : ℝ) : normalized a x z w u t * g t = (a*z)⁻¹ * F (x+a⁻¹*t) := by
    unfold normalized F
    rw [add_sub_cancel_left, mul_inv_cancel_left₀ ha.ne', mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left (fun s => F (x+s)),
    integral_add_left_eq_self, abs_of_pos ha, smul_eq_mul, ← mul_assoc, mul_inv_rev,
    mul_assoc z⁻¹ a⁻¹ a, inv_mul_cancel₀ ha.ne', mul_one]

theorem normalized_energy {a x z δ W : ℝ} {w u : ℝ → ℝ}
    (ha : 0 < a) (hd : 0 < δ) (hz : δ ≤ z) (hw : Measurable w)
    (hb : ∀ y, |w y| ≤ W) (hu : Measurable u) (h2 : MemLp u 2 volume) :
    MemLp (normalized a x z w u) 2 volume ∧
    (∫ t, normalized a x z w u t ^ 2) ≤
      ((a*δ)⁻¹ ^ 2 * W^2 * a) * (∫ y, u y ^ 2) := by
  let v := fun y => u y ^ 2
  have hv : Integrable v volume := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp h2
  have hv' : Integrable (fun t => v (x+a⁻¹*t)) volume :=
    ((measurePreserving_add_left volume x).integrable_comp_of_integrable hv).comp_mul_left'
      (inv_ne_zero ha.ne')
  have hi := hv'.const_mul ((a*δ)⁻¹ ^ 2 * W^2)
  have hm : Measurable (normalized a x z w u) := by unfold normalized; fun_prop
  have hle (t : ℝ) : normalized a x z w u t ^ 2 ≤
      ((a*δ)⁻¹ ^ 2 * W^2) * v (x+a⁻¹*t) := by
    have hp := hd.trans_le hz
    have hi' := one_div_le_one_div_of_le (mul_pos ha hd) (mul_le_mul_of_nonneg_left hz ha.le)
    simp only [one_div] at hi'
    have hi₂ : (a*z)⁻¹ ^ 2 ≤ (a*δ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hi' _
    have hw₂ : w (x+a⁻¹*t) ^ 2 ≤ W^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb (x+a⁻¹*t)) 2
    unfold normalized v
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hi₂ hw₂ (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hh : Integrable (fun t => normalized a x z w u t ^ 2) volume := by
    apply hi.mono' (by fun_prop)
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle t
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hh,
    (integral_mono hh hi hle).trans_eq ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left (fun s => v (x+s)),
    integral_add_left_eq_self, abs_of_pos ha, smul_eq_mul, ← mul_assoc]

theorem normalized_stopped_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (κ : Measure ℝ) [IsProbabilityMeasure κ] {a δ W : ℝ} (x : ℝ)
    {w : ℝ → ℝ} {z : Ω → ℝ} {u : Ω → ℝ → ℝ}
    (ha : 0 < a) (hd : 0 < δ) (hz : ∀ᵐ ω ∂μ, δ ≤ z ω)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ W) (hmz : Measurable z)
    (hu : Measurable (Function.uncurry u)) (h2 : ∀ᵐ ω ∂μ, MemLp (u ω) 2 volume)
    (hclock : Integrable (fun ω => ∫ y, u ω y ^ 2) μ) :
    Tendsto (fun η => ∫ ω, diagonal κ (normalized a x (z ω) w (u ω)) η ∂μ) (𝓝 0)
      (𝓝 (∫ ω, ∫ t, normalized a x (z ω) w (u ω) t ^ 2 ∂volume ∂μ)) := by
  let n := fun ω => normalized a x (z ω) w (u ω)
  have hm : Measurable (Function.uncurry n) := by
    have h : Measurable (fun p : Ω × ℝ => u p.1 (x+a⁻¹*p.2)) :=
      hu.comp (measurable_fst.prodMk (measurable_const.add (measurable_const.mul measurable_snd)))
    unfold Function.uncurry n normalized
    exact ((measurable_const.mul (hmz.comp measurable_fst)).inv).mul
      ((hw.comp (measurable_const.add (measurable_const.mul measurable_snd))).mul h)
  apply stopped_diagonal_limit κ hm
  · filter_upwards [hz,h2] with ω hω hω'
    exact (normalized_energy (x := x) ha hd hω hw hb (hu.comp measurable_prodMk_left) hω').1
  · apply (hclock.const_mul ((a*δ)⁻¹ ^ 2 * W^2 * a)).mono'
      ((hm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
    filter_upwards [hz,h2] with ω hω hω'
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (normalized_energy (x := x) ha hd hω hw hb (hu.comp measurable_prodMk_left) hω').2

#print axioms normalized_push
#print axioms normalized_energy
#print axioms normalized_stopped_limit
end Unified.Theory09
