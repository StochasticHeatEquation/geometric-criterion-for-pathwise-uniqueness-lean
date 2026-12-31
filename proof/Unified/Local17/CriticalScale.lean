import Unified.Local17.LargeDrift

/-! A concrete sufficient scale at k = 1/2 and above. This choice
does not involve the spectral exponent ρ. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem critical_scale {b k : ℝ} (hb : b ∈ Ioc (0:ℝ) (1/1024)) (hk : 1/2 ≤ k) :
    driftScale b k := by
  let D := b ^ (-k)
  have bp := hb.1
  have dp : 0 < D := Real.rpow_pos_of_pos bp _
  have sp := Real.sqrt_pos.mpr bp
  have e : (Real.sqrt b)⁻¹ ≤ D := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg bp.le]
    exact Real.rpow_le_rpow_of_exponent_ge bp (by linarith [hb.2]) (neg_le_neg hk)
  have sq := Real.sq_sqrt bp.le
  have h : 4 ≤ D := by
    apply le_trans _ e
    rw [← one_div,le_div_iff₀ sp]
    nlinarith [hb.2]
  refine ⟨h,?_⟩
  have q : priceH b k ≤ 13*D := by
    have m : Real.sqrt 128 ≤ 12 := by
      rw [Real.sqrt_le_iff]
      norm_num
    change 1+D*Real.sqrt 128 ≤ _
    nlinarith
  have r : (4/D)^8 * (13*D) = 4^8 * 13 * (D⁻¹)^7 := by
    field_simp
  have i : D⁻¹ ≤ Real.sqrt b := by
    have j := inv_anti₀ (inv_pos.mpr sp) e
    rwa [inv_inv] at j
  have limit : (4:ℝ)^8 * 13 * b^2 < 1 := by
    have s := pow_le_pow_left₀ bp.le hb.2 2
    linarith
  calc
    _ ≤ (4/D)^8 * (13*D) := mul_le_mul_of_nonneg_left q (by positivity)
    _ = 4^8 * 13 * (D⁻¹)^7 := r
    _ ≤ 4^8 * 13 * (Real.sqrt b)^7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) i _) (by positivity)
    _ = (4^8 * 13 * b^2) * (b*Real.sqrt b) := by
      rw [show (Real.sqrt b)^7 = ((Real.sqrt b)^2)^3 * Real.sqrt b by ring,sq]
      ring
    _ < b*Real.sqrt b := mul_lt_of_lt_one_left (by positivity) limit

end Unified.Local17.Physical

#check Unified.Local17.Physical.critical_scale
#print axioms Unified.Local17.Physical.critical_scale
