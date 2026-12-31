import Mathlib.Tactic.LinearCombination
import Unified.DotTakeover.RSV.Recurrence

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.DotTakeover.RSV

open Unified.Theory08
open Unified.BetaInversion (betaKernel betaKernel_integrable betaKernel_nonneg)

set_option maxHeartbeats 800000

variable {p z a b e c : ℝ} {B u : ℝ → ℝ}

theorem unit_image :
    (fun x : ℝ => 1/(1+x)) '' Ioi 0 = Ioo 0 1 := by
  rw [← Unified.BetaInversion.reciprocal_image (z := 1) zero_lt_one]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨1+x, lt_add_of_pos_right (1:ℝ) (show 0 < x from hx), rfl⟩
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w-1, sub_pos.mpr (show (1:ℝ) < w from hw), ?_⟩
    dsimp only
    rw [show 1+(w-1) = w by ring]

theorem unit_inj : InjOn (fun x : ℝ => 1/(1+x)) (Ioi 0) := by
  intro x hx y hy he
  exact add_left_cancel (Unified.BetaInversion.reciprocal_injOn (z := 1) zero_lt_one
    (show 1+x ∈ Ioi (1:ℝ) from lt_add_of_pos_right (1:ℝ) (show 0 < x from hx))
    (show 1+y ∈ Ioi (1:ℝ) from lt_add_of_pos_right (1:ℝ) (show 0 < y from hy)) he)

theorem unit_deriv (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
    HasDerivWithinAt (fun x : ℝ => 1/(1+x)) (-1/(1+x)^2) (Ioi 0) x := by
  have hd := (hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).const_add 1)
    (show 1+x ≠ 0 from (add_pos zero_lt_one hx).ne')
  simpa only [zero_mul, one_mul, zero_sub] using hd.hasDerivWithinAt (s := Ioi 0)

/-- Absolute Jacobian for y = 1/(1+x). This does not divide by the
Gamma coefficient, hence makes no assumption about the sign of B. -/
theorem kernel_transport (p : ℝ) (F : ℝ → ℝ) :
    (∫ y in Ioo (0:ℝ) 1, betaKernel p (1-p) y * F y) =
    (∫ x in Ioi (0:ℝ), x^(-p) * (F (1/(1+x))/(1+x))) := by
  rw [← unit_image, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi unit_deriv unit_inj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  have h1 : 0 < 1+x := by positivity
  have he : 1-1/(1+x) = x/(1+x) := by field_simp; ring
  have hpw : (1+x)^(p-1) * (1+x)^(-p) = (1+x)⁻¹ := by
    rw [← Real.rpow_add h1, show p-1 + -p = -1 by ring, Real.rpow_neg_one]
  dsimp only
  rw [smul_eq_mul, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by norm_num : (-1:ℝ) ≤ 0) (sq_nonneg (1+x))), neg_div, neg_neg, betaKernel,
    he, show 1-p-1 = -p by ring, Real.div_rpow zero_le_one h1.le,
    Real.div_rpow hx.le h1.le, Real.one_rpow]
  calc
    _ = (x^(-p)*F (1/(1+x))) / (((1+x)^(p-1)*(1+x)^(-p))*(1+x)^2) := by
      field_simp [(Real.rpow_pos_of_pos h1 (p-1)).ne', (Real.rpow_pos_of_pos h1 (-p)).ne']

    _ = _ := by rw [hpw]; field_simp

theorem Moment.transport (α : Stable.Index) {F : ℝ → ℝ}
    (hm : Moment p (fun y => betaKernel p (1-p) y * F y) c)
    (hp : p = α.val-1) :
    (∫ x in Ioi (0:ℝ), x^(1-α.val) * (F (1/(1+x))/(1+x))) /
      Real.Gamma (2-α.val) = c := by
  rw [← hm.eqn, kernel_transport, show 2-α.val = 1-p by linarith,
      show 1-α.val = -p by linarith, div_eq_mul_inv, mul_comm]

/-- The three old-shape modes at orders 0, 1 and 2 combine linearly.
The coefficient e records both single slots and the diagonal. -/
def numerator (B : ℝ → ℝ) (z a b e y : ℝ) :=
  (delta (delta B) (z/y)-delta B (z/y)) * weight a b e y +
  2 * delta B (z/y) * speed b e y + 2 * e * y^2 * B (z/y)

theorem mode_reduction (hp : 0 < p) (hp1 : p < 1)
    (hz : 0 < z) (hb : EulerC1 B) (hd : EulerC1 (delta B)) :
    T p 1 (delta (delta B)) z - T p 1 (delta B) z =
      T p 0 (delta (delta B)) z - p*T p 0 (delta B) z ∧
    T p 2 (delta (delta B)) z - 3*T p 2 (delta B) z + 2*T p 2 B z =
      T p 0 (delta (delta B)) z - (2*p+1)*T p 0 (delta B) z +
        (p+1)*p*T p 0 B z := by
  have h0 := T_step hp hp1 (i := 0) le_rfl hz hb
  have h0' := T_step hp hp1 (i := 0) le_rfl hz hd
  have h1 := T_step hp hp1 (i := 1) zero_le_one hz hb
  have h1' := T_step hp hp1 (i := 1) zero_le_one hz hd
  simp only [zero_add, add_zero, one_mul, one_add_one_eq_two] at h0 h0' h1 h1'
  constructor
  · linarith only [h0']
  · linear_combination -h1' + h1 - h0' + (p+1)*h0

theorem numerator_moment (hp : 0 < p) (hp1 : p < 1) (hz : 0 < z)
    (hb : EulerC1 B) (hd : EulerC1 (delta B)) (a b e : ℝ) :
    Moment p (fun y => betaKernel p (1-p) y * numerator B z a b e y)
      (a*(T p 0 (delta (delta B)) z - p*T p 0 (delta B) z) +
        b*(p+1)*T p 0 (delta B) z + e*(p+1)*p*T p 0 B z) := by
  have h0 := (moment_T hp hp1 (i := 0) le_rfl hz hd.first).add
    (moment_T hp hp1 (i := 0) le_rfl hz hb.first)
  have h1 := (moment_T hp hp1 (i := 1) zero_le_one hz hd.first).sub
    (moment_T hp hp1 (i := 1) zero_le_one hz hb.first)
  have h2 := ((moment_T hp hp1 (i := 2) (by norm_num) hz hd.first).sub
    ((moment_T hp hp1 (i := 2) (by norm_num) hz hb.first).scale 3)).add
      ((moment_T hp hp1 (i := 2) (by norm_num) hz hb.base).scale 2)
  have hm := ((h0.scale (b+e)).add (h1.scale (a-b-2*e))).add (h2.scale e)
  obtain ⟨he1,he2⟩ := mode_reduction hp hp1 hz hb hd
  rw [he1, he2] at hm
  have hel :
      (b+e) * (T p 0 (delta (delta B)) z + T p 0 (delta B) z) +
        (a-b-2*e) * (T p 0 (delta (delta B)) z - p*T p 0 (delta B) z) +
        e * (T p 0 (delta (delta B)) z - (2*p+1)*T p 0 (delta B) z +
          (p+1)*p*T p 0 B z) =
      a*(T p 0 (delta (delta B)) z - p*T p 0 (delta B) z) +
        b*(p+1)*T p 0 (delta B) z + e*(p+1)*p*T p 0 B z := by ring
  rw [hel] at hm
  apply hm.congr
  intro y hy
  have k1 : betaKernel (p+1) (1-p) y = y * betaKernel p (1-p) y := by
    simpa using kernel_succ hy.1 p 0
  have k2 : betaKernel (p+2) (1-p) y = y * betaKernel (p+1) (1-p) y := by
    simpa only [one_add_one_eq_two] using kernel_succ hy.1 p 1
  simp only [integrand, add_zero, k2, k1, numerator, weight, speed]
  ring

theorem levy_profile (α : Stable.Index) (h : Profile u B z a b e)
    (hz : 0 < z) (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) :
    let p := α.val - 1
    IntegrableOn (fun x => compError u x * Stable.density α x) (Ioi 0) ∧
    levy α u = a * (delta (delta (T p 0 B)) z - p * delta (T p 0 B) z) +
      b * α.val * delta (T p 0 B) z + e * α.val * p * T p 0 B z := by
  intro p
  have hp : 0 < p := sub_pos.mpr α.property.1
  have hp1 : p < 1 := by dsimp [p]; linarith [α.property.2]
  obtain ⟨hb0,hb1,hdd⟩ := log_jets hb hl
  obtain ⟨habs,_,hval⟩ := h.stable α hz hb hl
  have hm := numerator_moment hp hp1 hz hb0 hb1 a b e
  have ht := Moment.transport α (F := numerator B z a b e) hm rfl
  rw [show p+1 = α.val by dsimp [p]; ring] at ht
  refine ⟨habs,hval.trans ?_⟩
  rw [delta_delta_T hp hp1 le_rfl hz hb0 hb1, delta_T hp hp1 le_rfl hz hb0, ← ht]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  have hzx : 0 < z*(1+x) := by positivity
  dsimp only [transformed, numerator]
  rw [show z/(1/(1+x)) = z*(1+x) by field_simp, delta_twice (hdd _ hzx)]

theorem levy_primitive (α : Stable.Index) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) (n : Measure ℝ) (t : ℝ) :
    let u := relative (primitive B) z n t
    IntegrableOn (fun x => compError u x * Stable.density α x) (Ioi 0) ∧
    levy α u = delta (T (α.val-1) 0 B) z := by
  intro u
  have hp := sub_pos.mpr α.property.1
  have hp1 : α.val-1 < 1 := by linarith [α.property.2]
  have h0 := (log_jets hb hl).1
  obtain ⟨habs,hval⟩ := primitive_stable α hz hb hl n t
  have hm := moment_T hp hp1 (i := 0) le_rfl hz h0.first
  unfold integrand at hm
  rw [add_zero] at hm
  have ht := Moment.transport α (F := fun y => delta B (z/y)) hm rfl
  refine ⟨habs,hval.trans ?_⟩
  rw [delta_T hp hp1 le_rfl hz h0, ← ht]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  dsimp only
  rw [show z/(1/(1+x)) = z*(1+x) by field_simp]

end Unified.DotTakeover.RSV
