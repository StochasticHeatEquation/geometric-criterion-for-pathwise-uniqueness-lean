import L14Gap.FiniteGain
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem Unified
open scoped NNReal ENNReal
namespace SHEUnified.L14Gain
variable {α γ x u v s t : ℝ}


open SHEClosed.Conditional

def finiteRate (α γ : ℝ) (k : ℕ) (y : ℝ) (z : ℝ≥0) :=
  (coefficient (.power (α:=α)) γ k y z).toReal ^ α

def residual (α γ : ℝ) (k : ℕ) (y : ℝ) (z w : ℝ≥0) :=
  (finiteRate α γ k y z - finiteRate α γ k y w) ^ (1/α)

variable {k : ℕ} {y : ℝ} {z w : ℝ≥0}

theorem truncate (α γ : ℝ) (k : ℕ) (y : ℝ) (z : ℝ≥0) :
    finiteRate α γ k y (min z k) = finiteRate α γ k y z := by
  unfold finiteRate coefficient
  simp

theorem finite_all (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hy : |y| ≤ k) (hl : w ≤ z) :
    ((2:ℝ)^γ-1)^α * (min (z:ℝ) k - min (w:ℝ) k)^(α*γ) ≤
      finiteRate α γ k y z - finiteRate α γ k y w +
      ((2:ℝ)^γ-1)^α * (1/(k:ℝ))^(α*γ) := by
  have e := finite_lower ha hg hy (min_le_min_right (k:ℝ≥0) hl) (show ((min z k:ℝ≥0):ℝ) ≤ k by simp)
  rw [← truncate α γ k y z,← truncate α γ k y w]
  simpa only [finiteRate,NNReal.coe_min,NNReal.coe_natCast] using e

theorem finite_mono (pa : 0 < α) (pg : 0 < γ) (hl : w ≤ z) :
    finiteRate α γ k y w ≤ finiteRate α γ k y z := by
  apply Real.rpow_le_rpow ENNReal.toReal_nonneg _ pa.le
  unfold coefficient
  dsimp only
  by_cases hy : |y| ≤ k
  · rw [ite_eq_left hy,ite_eq_left hy]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_sub (Real.rpow_le_rpow (by positivity) (add_le_add
      (min_le_min_right _ (NNReal.coe_le_coe.mpr hl)) le_rfl) pg.le) le_rfl
  rw [ite_eq_right hy,ite_eq_right hy]

theorem residual_split (pa : 0 < α) (pg : 0 < γ) (hl : w ≤ z) :
    finiteRate α γ k y w + (residual α γ k y z w)^α = finiteRate α γ k y z := by
  have e := sub_nonneg.mpr (finite_mono (k:=k) (y:=y) pa pg hl)
  unfold residual
  rw [← Real.rpow_mul e,one_div,inv_mul_cancel₀ pa.ne',Real.rpow_one]
  ring

theorem sync_strict {A B : ℝ} (ha : 1 < α) (hb : 0 < B) (lt : B < A) :
    (A-B)^α < A^α - B^α := by
  have pa := hb.trans lt
  have pp : 0 < α-1 := sub_pos.mpr ha
  have h (x : ℝ) (hx : 0 < x) (hu : x < A) : x^α < x * A^(α-1) := by
    have v := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hu pp) hx
    rwa [mul_comm x,← Real.rpow_add_one hx.ne',sub_add_cancel] at v
  have w : A * A^(α-1) = A^α := by
    rw [mul_comm,← Real.rpow_add_one pa.ne',sub_add_cancel]
  nlinarith [h B hb lt,h (A-B) (by linarith) (by linarith)]

end SHEUnified.L14Gain
end
#print axioms SHEUnified.L14Gain.finite_all
#print axioms SHEUnified.L14Gain.residual_split
#print axioms SHEUnified.L14Gain.sync_strict
