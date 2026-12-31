import Unified.Laplace30.Profile

/-! Pointwise nonlinear part of coarse-test-proof, with the actual
coefficient on the active interval. The estimate includes αγ=1. -/

open MeasureTheory Real Set
noncomputable section
namespace Unified.Laplace30.Coarse

variable {ξ α γ s u w d e K R y : ℝ}

def active (D : Set ℝ) (ξ γ y u : ℝ) : ℝ :=
  D.indicator (fun _ => (max u 0 + ξ)^γ - ξ^γ) y

theorem active_nn (D : Set ℝ) (hξ : 0 < ξ) (hg : 0 < γ) (y u : ℝ) :
    0 ≤ active D ξ γ y u := by
  apply indicator_nonneg
  intro _ _
  exact sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left (le_max_right ..)) hg.le)

theorem active_large {D : Set ℝ} (hy : y ∈ D) (hξ : 0 < ξ) (hg : 0 < γ)
    (hu : 0 ≤ u) (h : (2:ℝ)^γ⁻¹ * ξ ≤ u) :
    u^γ / 2 ≤ active D ξ γ y u := by
  have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^γ⁻¹ * ξ) h hg.le
  rw [Real.mul_rpow (by positivity) hξ.le, Real.rpow_inv_rpow (by norm_num) hg.ne'] at h1
  have h2 := Real.rpow_le_rpow hu (le_add_of_nonneg_right hξ.le : u ≤ u+ξ) hg.le
  rw [active,indicator_of_mem hy,max_eq_left hu]
  linarith

theorem choose_weight (hd : 0 < d) (he : 0 < e) (α : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ 3 * 2^α * e ≤ (K * exp (-2*e))^d := by
  let A := 3 * 2^α * e
  have ha : 0 < A := by unfold A; positivity
  let B := A^d⁻¹ / exp (-2*e)
  refine ⟨max 1 B, le_max_left .., ?_⟩
  have h := (div_le_iff₀ (exp_pos (-2*e))).mp (show A^d⁻¹ / exp (-2*e) ≤ max 1 B from le_max_right ..)
  have hh := Real.rpow_le_rpow (by positivity) h hd.le
  rwa [Real.rpow_inv_rpow ha.le hd.ne'] at hh

theorem active_weight (hK : 0 < K) (hs : 0 < s)
    (hd : 0 < d) (he : e*d = 2)
    (hKe : 3 * 2^α * e ≤ (K * exp (-2*e))^d)
    (hy : square R y ≤ 8*e*s) :
    3 * 2^α * e / s^2 ≤ (V K e R s y)^d := by
  have hlow : -2*e ≤ -(square R y)/(4*s) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hV : K * exp (-2*e) * s^(-e) ≤ V K e R s y := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hlow) (by positivity)
  calc
    _ ≤ (K * exp (-2*e))^d / s^2 := div_le_div_of_nonneg_right hKe (sq_nonneg _)
    _ = (K * exp (-2*e) * s^(-e))^d := by
      rw [Real.mul_rpow (by positivity : 0 ≤ K * exp (-2*e)) (by positivity),
        ← Real.rpow_mul hs.le, neg_mul e d, he, Real.rpow_neg hs.le, Real.rpow_two, div_eq_mul_inv]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hV hd.le

theorem critical_power {j U : ℝ} (hj : 1 ≤ j) (hj' : j ≤ 2)
    (hs : 0 < s) (hs' : s ≤ 3) (hU : s ≤ U) : s/3 * U ≤ U^j := by
  have h0 := hs.trans_le hU
  have H : s/3 ≤ s^(j-1) := by
    rcases le_total 1 s with h | h
    · exact (by linarith : s/3 ≤ 1).trans (Real.one_le_rpow h (sub_nonneg.mpr hj))
    · have h1 := Real.rpow_le_rpow_of_exponent_ge hs h (by linarith : j-1 ≤ 1)
      rw [Real.rpow_one] at h1
      linarith
  have h := H.trans (Real.rpow_le_rpow hs.le hU (sub_nonneg.mpr hj))
  exact (mul_le_mul_of_nonneg_right h h0.le).trans_eq
    (by rw [← Real.rpow_add_one h0.ne', sub_add_cancel])

theorem nonlinear_pays {b : ℝ} (ha : 0 < α) (hg : 0 < γ)
    (hl : 1 ≤ α*γ) (hr : α*γ ≤ 2) (hd : d = α-α*γ)
    (he : 0 < e) (hs : 0 < s) (hs' : s ≤ 3)
    (hu : 0 ≤ u) (hw : 0 < w) (hb : u^γ / 2 ≤ b)
    (hU : s ≤ u*w) (hW : 3*2^α*e/s^2 ≤ w^d) :
    e / s * (u*w) ≤ b^α * w^α := by
  have hu0 := Real.rpow_nonneg hu γ
  calc
    _ = (s/3 * (u*w)) * (3*2^α*e/s^2) / 2^α := by field_simp <;> ring
    _ ≤ (u*w)^(α*γ) * w^d / 2^α :=
      div_le_div_of_nonneg_right (mul_le_mul (critical_power hl hr hs hs' hU)
        hW (by positivity) (by positivity)) (by positivity)
    _ = (u^γ / 2)^α * w^α := by
      rw [Real.mul_rpow hu hw.le, mul_assoc, ← Real.rpow_add hw,
        hd, show α*γ + (α-α*γ) = α by ring,
        Real.div_rpow hu0 (by norm_num), ← Real.rpow_mul hu, mul_comm γ α]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hb ha.le)
      (Real.rpow_nonneg hw.le _)

def debt (K e ξ γ s : ℝ) := e + e/s * ((2:ℝ)^γ⁻¹ * ξ * (K*s^(-e)))

theorem drift_inner {D : Set ℝ} (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hl : 1/α ≤ γ) (hg' : γ < 1) (hK : 0 < K)
    (hd : d = α-α*γ) (he : e*d = 2)
    (hKe : 3 * 2^α * e ≤ (K * exp (-2*e))^d)
    (hs : 0 < s) (hs' : s ≤ 3) (hy : y ∈ D) (hu : 0 ≤ u) :
    -debt K e ξ γ s ≤
      u * heat K e R s y + (active D ξ γ y u)^α * (V K e R s y)^α := by
  have ha0 : 0 < α := by linarith
  have hg : 0 < γ := lt_of_lt_of_le (by positivity : 0 < 1/α) hl
  have hj : 1 ≤ α*γ := by rw [mul_comm]; exact (div_le_iff₀ ha0).mp hl
  have hj' : α*γ < α := by nlinarith [mul_lt_mul_of_pos_left hg' ha0]
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := pos_of_mul_pos_left (by linarith : 0 < e*d) hd0.le
  let w := V K e R s y
  let b := active D ξ γ y u
  have hw : 0 < w := V_pos hK hs
  have hb : 0 ≤ b := active_nn D hξ hg y u
  have hcost : 0 ≤ b^α * w^α := by positivity
  have hde : e ≤ debt K e ξ γ s := le_add_of_nonneg_right (by positivity)
  have hq : 0 ≤ side R y / (4*s) := div_nonneg
    (by unfold side; split <;> norm_num) (by positivity)
  have hsq : 0 ≤ square R y := sq_nonneg _
  have hlin : -(e/s * (u*w)) ≤ u * heat K e R s y := by
    have H : -(e/s) ≤ -e/s + side R y / (4*s) + square R y / (8*s^2) := by
      rw [neg_div]
      linarith [div_nonneg hsq (by positivity : 0 ≤ 8*s^2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H hw.le) hu)
    exact le_of_eq (by ring)
  change -debt K e ξ γ s ≤ u * heat K e R s y + b^α * w^α
  rcases le_total (8*e*s) (square R y) with hyq | hyq
  · have h0 : e/s ≤ square R y / (8*s^2) := by
      rw [div_le_div_iff₀ hs (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hyq hs.le]
    have hh : 0 ≤ heat K e R s y := by
      unfold heat
      refine mul_nonneg ?_ hw.le
      rw [neg_div]
      linarith
    exact (by linarith : -debt K e ξ γ s ≤ 0).trans (add_nonneg (mul_nonneg hu hh) hcost)
  rcases le_total (u*w) s with hU | hU
  · have H := mul_le_mul_of_nonneg_left hU (div_nonneg he0.le hs.le)
    rw [div_mul_cancel₀ _ hs.ne'] at H
    linarith
  rcases le_total ((2:ℝ)^γ⁻¹ * ξ) u with hcut | hcut
  · have H : e/s * (u*w) ≤ b^α * w^α := nonlinear_pays ha0 hg hj (hj'.le.trans ha') hd
      he0 hs hs' hu hw (active_large hy hξ hg hu hcut) hU (active_weight hK hs hd0 he hKe hyq)
    linarith
  · have hupper : w ≤ K*s^(-e) := by
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq)
          (by positivity)))
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hcut hupper hw.le (by positivity))
      (div_nonneg he0.le hs.le)
    unfold debt
    linarith

theorem drift_outside (D : Set ℝ) (hξ : 0 < ξ) (hg : 0 < γ)
    (hK : 0 < K) (he : 0 < e) (hs : 0 < s) (hs' : s ≤ 3)
    (hy : R + Real.sqrt (24*e) ≤ |y|) (hu : 0 ≤ u) :
    0 ≤ u * heat K e R s y + (active D ξ γ y u)^α * (V K e R s y)^α :=
  add_nonneg (mul_nonneg hu (heat_far hK he hs hs' hy))
    (mul_nonneg (Real.rpow_nonneg (active_nn D hξ hg y u) _)
      (Real.rpow_nonneg (V_pos hK hs).le _))

end Unified.Laplace30.Coarse
