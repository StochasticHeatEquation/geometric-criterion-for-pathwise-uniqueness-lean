import Unified.Theory07.Energy

open MeasureTheory Set Filter Real
open scoped Convolution
noncomputable section
namespace Unified.Theory07
variable {b ℓ s m : ℝ} {h : ℝ → ℝ}

theorem left_empty (hl : 0 < ℓ) (hh : Density h) {a : ℝ}
    (hd : slope ℓ h a = ℓ * potential ℓ h a) :
    ∀ᵐ x ∂volume.restrict (Iic a), h x = 0 := by
  have hL : leftMass ℓ h a = 0 := by
    rw [split_potential hl hh, slope] at hd
    exact (mul_eq_zero.mp (show ℓ * leftMass ℓ h a = 0 by linarith)).resolve_left hl.ne'
  rw [leftMass] at hL
  have hi := weight_integrable hh ℓ a measurableSet_Iic
      (fun _ hy => mul_le_mul_of_nonneg_left hy hl.le)
  have hn : 0 ≤ᵐ[volume.restrict (Iic a)] weight ℓ h := by
    filter_upwards [ae_mono Measure.restrict_le_self hh.nonneg] with x hx
    exact mul_nonneg (exp_pos _).le hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    ((mul_eq_zero.mp hL).resolve_left (exp_pos _).ne')
  filter_upwards [hz] with x hx
  exact (mul_eq_zero.mp (show exp (ℓ*x) * h x = 0 from hx)).resolve_left (exp_pos _).ne'

theorem outside_left (hl : 0 < ℓ) (hh : Density h) {a x : ℝ}
    (hd : slope ℓ h a = ℓ * potential ℓ h a) (hx : x ≤ a) :
    potential ℓ h x = exp (ℓ*(x-a)) * potential ℓ h a := by
  have hz := (ae_restrict_iff' measurableSet_Iic).mp (left_empty hl hh hd)
  unfold potential
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  by_cases ha : y ≤ a
  · simp [hy ha]
  · have hay := le_of_not_ge ha
    dsimp only [kernel]
    rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hay)), abs_of_nonpos (sub_nonpos.mpr hay),
      ← mul_assoc, ← exp_add]
    ring_nf

theorem outside_right (hl : 0 < ℓ) (hh : Density h) {a x : ℝ}
    (hd : slope ℓ h a = -ℓ * potential ℓ h a) (hx : a ≤ x) :
    potential ℓ h x = exp (-ℓ*(x-a)) * potential ℓ h a := by
  have hz := (ae_restrict_iff' measurableSet_Ioi).mp (right_empty hl hh hd)
  unfold potential
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  by_cases ha : a < y
  · simp [hy ha]
  · have hya := le_of_not_gt ha
    dsimp only [kernel]
    rw [abs_of_nonneg (sub_nonneg.mpr (hya.trans hx)), abs_of_nonneg (sub_nonneg.mpr hya),
      ← mul_assoc, ← exp_add]
    ring_nf

/-- Exponential tails and the oscillatory interior with the same translation. -/
theorem matched_potential (hb : 0 < b) (hl : 0 < ℓ) (hs : s = 2/(ℓ*(1+b^2)))
    (hh : Density h) (he : energy ℓ s h = m) (hp : 0 < m)
    (hm : ∀ k, Density k → energy ℓ s k ≤ energy ℓ s h) :
    ∃ c, (∀ x ≤ c-radius b ℓ, potential ℓ h x = exp (ℓ*(x-(c-radius b ℓ))) * m) ∧
      (∀ x ∈ Icc (c-radius b ℓ) (c+radius b ℓ), potential ℓ h x = arc b ℓ m c x) ∧
      (∀ x ∈ Ioo (c-radius b ℓ) (c+radius b ℓ), m < potential ℓ h x) ∧
      (∀ x ≥ c+radius b ℓ, potential ℓ h x = exp (-ℓ*(x-(c+radius b ℓ))) * m) := by
  obtain ⟨c,eq,hdL,hdR,_⟩ := maximizer_arc hb hl hs hh he hp hm
  have hab : c - radius b ℓ ≤ c + radius b ℓ := by linarith [radius_pos hb hl]
  have heq : ∀ x ∈ Icc (c-radius b ℓ) (c+radius b ℓ), potential ℓ h x = arc b ℓ m c x :=
    fun x hx => congrArg Prod.fst (eq hx)
  obtain ⟨h₁,_,h₂,_⟩ := arc_ends hb hl m c
  have hL := (heq _ (left_mem_Icc.mpr hab)).trans h₁
  have hR := (heq _ (right_mem_Icc.mpr hab)).trans h₂
  refine ⟨c,?_,heq,?_,?_⟩
  · intro x hx
    rw [outside_left hl hh (by rw [hL,hdL]) hx,hL]
  · intro x hx
    rw [heq _ (Ioo_subset_Icc_self hx)]
    exact arc_strict hb hl hp hx
  · intro x hx
    rw [outside_right hl hh (by rw [hR,hdR]) hx,hR]

theorem parameter_range (hb : 0 < b) (hl : 0 < ℓ) :
    0 < 2/(ℓ*(1+b^2)) ∧ 2/(ℓ*(1+b^2)) < 2/ℓ := by
  constructor
  · positivity
  · exact div_lt_div_of_pos_left (by norm_num) hl (by nlinarith [mul_pos hl (pow_pos hb 2)])

/-- Exact certificate statement with the separate attainment result as input.
Positivity of the optimal value is not needed for the inequality. -/
theorem cert_energy_of_attainment (hb : 0 < b) (hl : 0 < ℓ)
    (attainment : ∀ t : ℝ, 0 < t → t < 2/ℓ →
      ∃ g, Density g ∧ ∀ k, Density k → energy ℓ t k ≤ energy ℓ t g)
    (hn : ∀ᵐ x ∂volume, 0 ≤ h x) (hi : Integrable h) (h₂ : MemLp h 2 volume) :
    (∫ x, h x * (expKernel ℓ ⋆ h) x) ≤
      (2/(ℓ*(1+b^2))) * (∫ x, h x^2) +
      b^2 / ((1+b^2)*(1+ℓ*((π-arctan b)/(b*ℓ)))) * (∫ x, h x)^2 := by
  obtain ⟨h₁,h₂'⟩ := parameter_range hb hl
  rw [← potential_eq_convolution]
  exact cert_energy hb hl rfl (attainment _ h₁ h₂') hn hi h₂

#print axioms left_empty
#print axioms outside_left
#print axioms outside_right
#print axioms matched_potential
#print axioms parameter_range
#print axioms cert_energy_of_attainment
#check cert_energy_of_attainment
end Unified.Theory07
