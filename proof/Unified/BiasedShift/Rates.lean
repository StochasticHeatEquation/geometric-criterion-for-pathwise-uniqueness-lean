import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Unified.BiasedShift
noncomputable section

def p (α : ℝ) := α-1
def j (α γ : ℝ) := α*γ
def κ (α γ : ℝ) := 1-j α γ/2
def c (α γ : ℝ) := κ α γ/(2*α)
def d (α γ : ℝ) := α-j α γ
def K (α γ : ℝ) := 2/(p α * d α γ)
def cPrime (α γ : ℝ) := min (min (d α γ) (p α*d α γ/α))
    (min (κ α γ/2) (κ α γ*p α/(2*α)))

structure Range (α γ : ℝ) : Prop where
  a1 : 1 < α
  a2 : α ≤ 2
  g1 : 1/α ≤ γ
  g2 : γ < 1

theorem p_pos {α γ} (h : Range α γ) : 0 < p α := sub_pos.mpr h.a1
theorem p_le_one {α γ} (h : Range α γ) : p α ≤ 1 := by unfold p; linarith [h.a2]
theorem a_pos {α γ} (h : Range α γ) : 0 < α := zero_lt_one.trans h.a1
theorem g_pos {α γ} (h : Range α γ) : 0 < γ := (one_div_pos.mpr (a_pos h)).trans_le h.g1
theorem j_ge_one {α γ} (h : Range α γ) : 1 ≤ j α γ := by
  unfold j
  exact (div_le_iff₀' (a_pos h)).mp h.g1
theorem j_pos {α γ} (h : Range α γ) : 0 < j α γ := zero_lt_one.trans_le (j_ge_one h)
theorem j_lt_a {α γ} (h : Range α γ) : j α γ < α := by unfold j; exact mul_lt_of_lt_one_right (a_pos h) h.g2
theorem κ_pos {α γ} (h : Range α γ) : 0 < κ α γ := by unfold κ; linarith [j_lt_a h,h.a2]
theorem c_pos {α γ} (h : Range α γ) : 0 < c α γ := by unfold c; exact div_pos (κ_pos h) (mul_pos (by norm_num) (a_pos h))
theorem d_pos {α γ} (h : Range α γ) : 0 < d α γ := sub_pos.mpr (j_lt_a h)
theorem K_pos {α γ} (h : Range α γ) : 0 < K α γ := by unfold K; exact div_pos (by norm_num) (mul_pos (p_pos h) (d_pos h))
theorem cPrime_pos {α γ} (h : Range α γ) : 0 < cPrime α γ := by
  unfold cPrime
  have hp := p_pos h
  have ha := a_pos h
  have hk := κ_pos h
  have hd := d_pos h
  exact lt_min (lt_min hd (by positivity)) (lt_min (by positivity) (by positivity))

theorem cPrime_bounds {α γ} :
    cPrime α γ ≤ d α γ ∧ cPrime α γ ≤ p α*d α γ/α ∧ cPrime α γ ≤ κ α γ/2 ∧
    cPrime α γ ≤ κ α γ*p α/(2*α) := by
  unfold cPrime
  exact ⟨le_trans (min_le_left ..) (min_le_left ..),
    le_trans (min_le_left ..) (min_le_right ..),
    le_trans (min_le_right ..) (min_le_left ..),
    le_trans (min_le_right ..) (min_le_right ..)⟩

theorem Kpd_eq_two {α γ} (h : Range α γ) : K α γ*p α*d α γ = 2 := by
  unfold K
  field_simp [(p_pos h).ne',(d_pos h).ne']

theorem Kd_ge_two {α γ} (h : Range α γ) : 2 ≤ K α γ*d α γ := by
  rw [← Kpd_eq_two h]
  rw [mul_right_comm]
  exact mul_le_of_le_one_right (mul_nonneg (K_pos h).le (d_pos h).le) (p_le_one h)

theorem Kpd_exp {α γ} (h : Range α γ) : (K α γ*p α*d α γ-1)/α = 1/α := by rw [Kpd_eq_two h]; norm_num

theorem delta_exp1 {α γ} (h : Range α γ) : κ α γ - c α γ * α = κ α γ/2 := by
  unfold c
  field_simp [(a_pos h).ne']
  ring

theorem delta_exp2 {α γ} (h : Range α γ) : p α*(κ α γ/α-c α γ) = κ α γ*p α/(2*α) := by
  unfold c
  field_simp [(a_pos h).ne']
  ring

end
end Unified.BiasedShift
