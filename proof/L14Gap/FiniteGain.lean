import L14Gap.Gain
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem Unified
open scoped NNReal ENNReal
namespace SHEUnified.L14Gain
variable {α γ x u v s t : ℝ}


open SHEClosed.Conditional
variable {y : ℝ} {k : ℕ}

/-- Exact coefficient on the interior of the actual finite scheme. -/
theorem coefficient_identity (α : ℝ) (hg : 0 < γ) (hy : |y| ≤ k)
    {z : ℝ≥0} (hz : (z:ℝ) ≤ k) :
    (coefficient (.power (α:=α)) γ k y z).toReal ^ α = rate α γ (1/k) z := by
  have hs : 0 ≤ (1:ℝ)/k := by positivity
  have h : 0 ≤ ((z:ℝ)+1/k)^γ - (1/(k:ℝ))^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow hs (le_add_of_nonneg_left z.val_nonneg) hg.le)
  simp only [coefficient,ite_eq_left hy,min_eq_left hz,ENNReal.toReal_ofReal h,rate]

theorem finite_lower (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hy : |y| ≤ k) {z w : ℝ≥0} (hl : w ≤ z) (hz : (z:ℝ) ≤ k) :
    ((2:ℝ)^γ-1)^α * ((z:ℝ)-w)^(α*γ) ≤
      (coefficient (.power (α:=α)) γ k y z).toReal ^ α -
      (coefficient (.power (α:=α)) γ k y w).toReal ^ α +
      ((2:ℝ)^γ-1)^α * (1/(k:ℝ))^(α*γ) := by
  have pa := zero_lt_one.trans ha.1
  have pg := (one_div_pos.mpr pa).trans_le hg.1
  have hj : 1 ≤ α*γ := by rw [mul_comm]; exact (div_le_iff₀ pa).mp hg.1
  have h := excess_lower (u:=(w:ℝ)) (v:=(z:ℝ)-(w:ℝ)) pa pg hg.2 hj (by positivity : 0 ≤ (1:ℝ)/k) w.val_nonneg
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hl))
  rw [show (w:ℝ)+((z:ℝ)-w) = z by ring] at h
  rw [coefficient_identity α pg hy hz,
    coefficient_identity α pg hy ((NNReal.coe_le_coe.mpr hl).trans hz)]
  exact h

theorem positive_factor (α : ℝ) (hg : 0 < γ) : 0 < ((2:ℝ)^γ-1)^α := by
  have e : frac γ 1 = (2:ℝ)^γ-1 := by simp [frac,one_add_one_eq_two]
  exact Real.rpow_pos_of_pos ((frac_pos hg zero_le_one).trans_eq e) _

theorem finite_loss_zero (ha : 0 < α) (hg : 0 < γ) :
    Tendsto (fun k : ℕ => ((2:ℝ)^γ-1)^α * (1/(k:ℝ))^(α*γ)) atTop (𝓝 0) := by
  have e : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (e.rpow_const (Or.inr (mul_pos ha hg).le)).const_mul (((2:ℝ)^γ-1)^α)
  rwa [Real.zero_rpow (mul_pos ha hg).ne',mul_zero] at h

end SHEUnified.L14Gain
end
#print axioms SHEUnified.L14Gain.finite_lower
#print axioms SHEUnified.L14Gain.finite_loss_zero
