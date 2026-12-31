import Unified.BiasedShift.Rates

namespace Unified.BiasedShift
noncomputable section
set_option maxHeartbeats 1500000

def level (α γ F δ A : ℝ) := F*δ^(c α γ)*A^(K α γ)
def cap (α γ C₀ F δ A : ℝ) := C₀*δ^(κ α γ)*(1+level α γ F δ A)^(j α γ)
def pref (α γ C₀ : ℝ) := C₀*2^(j α γ)

theorem level_pos {α γ F δ A : ℝ} (hF : 1 ≤ F) (hδ : 0 < δ) (hA : 1 ≤ A) :
    0 < level α γ F δ A := by
  unfold level
  exact mul_pos (mul_pos (zero_lt_one.trans_le hF) (Real.rpow_pos_of_pos hδ _)) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _)

theorem cap_nonneg {α γ C₀ F δ A : ℝ} (hC : 0 ≤ C₀) (hF : 1 ≤ F) (hδ : 0 < δ) (hA : 1 ≤ A) :
    0 ≤ cap α γ C₀ F δ A := by
  unfold cap
  exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hδ.le _))
    (Real.rpow_nonneg (by have := level_pos (α:=α) (γ:=γ) hF hδ hA; linarith) _)

theorem cap_le {α γ C₀ F δ A : ℝ} (h : Range α γ) (hC : 0 ≤ C₀)
    (hF : 1 ≤ F) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A) :
    cap α γ C₀ F δ A ≤ pref α γ C₀ * δ^(κ α γ)*F^(j α γ)*A^(K α γ*j α γ) := by
  have hd : δ^(c α γ) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (c_pos h).le
  have hAp : 0 ≤ A^(K α γ) := Real.rpow_nonneg (zero_le_one.trans hA) _
  have hAa : 1 ≤ A^(K α γ) := Real.one_le_rpow hA (K_pos h).le
  have hG : 1 ≤ F*A^(K α γ) := one_le_mul_of_one_le_of_one_le hF hAa
  have hlevel : level α γ F δ A ≤ F*A^(K α γ) := by
    unfold level
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hF)) hAp |>.trans_eq (by ring)
  have h₁ : 1+level α γ F δ A ≤ 2*F*A^(K α γ) := by nlinarith
  have h₂ := Real.rpow_le_rpow (by have := level_pos (α:=α) (γ:=γ) hF hδ hA; linarith : 0 ≤ 1+level α γ F δ A) h₁ (j_pos h).le
  unfold cap pref
  apply (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC (Real.rpow_nonneg hδ.le _))).trans_eq
  rw [Real.mul_rpow (by positivity : 0 ≤ 2*F) hAp, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans hF), ← Real.rpow_mul (zero_le_one.trans hA)]
  ring

theorem monomial_bound {α γ C₀ F δ A q t u : ℝ} (h : Range α γ) (hC : 0 ≤ C₀)
    (hF : 1 ≤ F) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A) (hq : 0 ≤ q) :
    (level α γ F δ A)^(-t) * (cap α γ C₀ F δ A)^q * (2*A)^u ≤
    ((pref α γ C₀)^q * 2^u) * δ^(κ α γ*q-c α γ*t) * F^(j α γ*q-t) *
      A^(K α γ*(j α γ*q-t)+u) := by
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hpref : 0 ≤ pref α γ C₀ := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hb := Real.rpow_le_rpow (cap_nonneg hC hF hδ hA) (cap_le h hC hF hδ hδ1 hA) hq
  have hℓ := level_pos (α:=α) (γ:=γ) hF hδ hA
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hℓ.le _))
    (Real.rpow_nonneg (by positivity) _)).trans_eq
  unfold level
  rw [Real.mul_rpow (mul_nonneg hF0.le (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hA0.le _),
    Real.mul_rpow hF0.le (Real.rpow_nonneg hδ.le _),
    Real.mul_rpow (mul_nonneg (mul_nonneg hpref (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hF0.le _)) (Real.rpow_nonneg hA0.le _),
    Real.mul_rpow (mul_nonneg hpref (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hF0.le _),
    Real.mul_rpow hpref (Real.rpow_nonneg hδ.le _),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hA0.le]
  simp only [← Real.rpow_mul hδ.le, ← Real.rpow_mul hF0.le, ← Real.rpow_mul hA0.le]
  calc
    _ = ((pref α γ C₀)^q*2^u) * (δ^(κ α γ*q)*δ^(c α γ * -t)) *
      (F^(j α γ*q)*F^(-t)) * (A^(K α γ*j α γ*q)*A^(K α γ * -t)*A^u) := by ring
    _ = _ := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hF0, ← Real.rpow_add hA0, ← Real.rpow_add hA0]
      rw [show κ α γ*q + c α γ * -t = κ α γ*q - c α γ*t by ring,
        show j α γ*q + -t = j α γ*q-t by ring,
        show K α γ*j α γ*q + K α γ * -t + u = K α γ*(j α γ*q-t)+u by ring]

theorem monomial1 {α γ C₀ F δ A : ℝ} (h : Range α γ) (hC : 0 ≤ C₀)
    (hF : 1 ≤ F) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A) :
    (level α γ F δ A)^(-α) * cap α γ C₀ F δ A ≤
      pref α γ C₀ * δ^(κ α γ/2) * F^(-d α γ) * A^(-K α γ*d α γ) := by
  have hb := monomial_bound (q:=1) (t:=α) (u:=0) h hC hF hδ hδ1 hA (by norm_num)
  simp only [Real.rpow_one, Real.rpow_zero,mul_one,add_zero] at hb
  rw [delta_exp1 h] at hb
  have hFexp : j α γ-α = -d α γ := by unfold d; ring
  have hAexp : K α γ*(j α γ-α) = -K α γ*d α γ := by unfold d; ring
  rwa [hAexp,hFexp] at hb

theorem monomial2 {α γ C₀ F δ A : ℝ} (h : Range α γ) (hC : 0 ≤ C₀)
    (hF : 1 ≤ F) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A) :
    (level α γ F δ A)^(-p α) * (cap α γ C₀ F δ A)^(p α/α) * (2*A)^(1/α) ≤
      ((pref α γ C₀)^(p α/α)*2^(1/α)) * δ^(κ α γ*p α/(2*α)) *
        F^(-(p α*d α γ/α)) * A^(-(1/α)) := by
  have hq : 0 ≤ p α/α := div_nonneg (p_pos h).le (a_pos h).le
  have hb := monomial_bound (q:=p α/α) (t:=p α) (u:=1/α) h hC hF hδ hδ1 hA hq
  have hδexp : κ α γ*(p α/α) - c α γ*p α = κ α γ*p α/(2*α) := by
    rw [← delta_exp2 h]; ring
  have hFexp : j α γ*(p α/α)-p α = -(p α*d α γ/α) := by unfold d; field_simp [(a_pos h).ne']; ring
  have hAexp : K α γ*(j α γ*(p α/α)-p α)+1/α = -(1/α) := by
    rw [hFexp]
    have heq : K α γ * -(p α*d α γ/α) = -(K α γ*p α*d α γ)/α := by ring
    rw [heq,Kpd_eq_two h]
    ring
  rwa [hδexp,hAexp,hFexp] at hb

theorem commonRate {α γ C₀ F δ A : ℝ} (h : Range α γ) (hC : 0 ≤ C₀)
    (hF : 1 ≤ F) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A) :
    (level α γ F δ A)^(-α) * cap α γ C₀ F δ A +
      (level α γ F δ A)^(-p α) * (cap α γ C₀ F δ A)^(p α/α) * (2*A)^(1/α) ≤
    (pref α γ C₀ + (pref α γ C₀)^(p α/α)*2^(1/α)) *
      δ^(cPrime α γ) * F^(-cPrime α γ) * A^(-(1/2:ℝ)) := by
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hpref : 0 ≤ pref α γ C₀ := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨he1,he2,he3,he4⟩ := cPrime_bounds (α:=α) (γ:=γ)
  have hAexp1 : -K α γ*d α γ ≤ -(1/2:ℝ) := by linarith [Kd_ge_two h]
  have hAexp2 : -(1/α) ≤ -(1/2:ℝ) := by
    have he : (1:ℝ)/2 ≤ 1/α := one_div_le_one_div_of_le (a_pos h) h.a2
    linarith
  have h1 := monomial1 h hC hF hδ hδ1 hA
  have h2 := monomial2 h hC hF hδ hδ1 hA
  have h1' : pref α γ C₀ * δ^(κ α γ/2) * F^(-d α γ) * A^(-K α γ*d α γ) ≤
    pref α γ C₀ * δ^(cPrime α γ) * F^(-cPrime α γ) * A^(-(1/2:ℝ)) := by
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he3) hpref)
      (Real.rpow_le_rpow_of_exponent_le hF (neg_le_neg he1)) (Real.rpow_nonneg hF0.le _) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hA hAexp1) (Real.rpow_nonneg hA0.le _) (by positivity)
  have h2' : ((pref α γ C₀)^(p α/α)*2^(1/α)) * δ^(κ α γ*p α/(2*α)) * F^(-(p α*d α γ/α)) * A^(-(1/α)) ≤
    ((pref α γ C₀)^(p α/α)*2^(1/α)) * δ^(cPrime α γ) * F^(-cPrime α γ) * A^(-(1/2:ℝ)) := by
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he4) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hF (neg_le_neg he2)) (Real.rpow_nonneg hF0.le _) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hA hAexp2) (Real.rpow_nonneg hA0.le _) (by positivity)
  exact (add_le_add (h1.trans h1') (h2.trans h2')).trans_eq (by ring)
end
end Unified.BiasedShift
