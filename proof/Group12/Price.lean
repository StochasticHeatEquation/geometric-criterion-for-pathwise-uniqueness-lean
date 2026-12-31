import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

noncomputable section
open Set
namespace SHEUnified.Group12.Price

/-- A short scale and a single additive drift suffice. The choice of d
    can depend on the heat width, with no change of the eigenvalue exponent. -/
theorem at_all_ratios {d ρ C L W H : ℝ} (hd : d ∈ Ioo (0:ℝ) 1)
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hw : 0 ≤ W) (hh : 0 ≤ H)
    (X : ℝ → ℝ)
    (short : ∀ t ∈ Icc d 1, X t ≤ C * W)
    (drift : ∀ t ∈ Ioc (0:ℝ) 1,
      X (t*d) ≤ d^(3/2:ℝ) * X t + L * (t^ρ * H))
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc d 1) :
    X (d^n*t) ≤ (d^n*t)^ρ *
      (C/d^ρ * W + L / (d^ρ-d^(3/2:ℝ)) * H) := by
  have dp := Real.rpow_pos_of_pos hd.1 ρ
  have qp := Real.rpow_pos_of_pos hd.1 (3/2:ℝ)
  have gap : 0 < d^ρ-d^(3/2:ℝ) := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_gt hd.1 hd.2 (by linarith [hr.2]))
  let Z := C/d^ρ * W + L / (d^ρ-d^(3/2:ℝ)) * H
  have pos : 0 ≤ Z := by unfold Z; positivity
  have pay : d^(3/2:ℝ) * Z + L * H ≤ d^ρ * Z := by
    have h : L * H ≤ (d^ρ-d^(3/2:ℝ)) * Z := by
      unfold Z
      rw [mul_add,← mul_assoc _ (L / _),mul_div_cancel₀ _ gap.ne']
      exact le_add_of_nonneg_left (by positivity)
    linarith
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    refine (short t ht).trans ((show C * W ≤ d^ρ * Z from ?_).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.1.le ht.1 hr.1.le) pos))
    unfold Z
    rw [mul_add,← mul_assoc _ (C / _),mul_div_cancel₀ _ dp.ne']
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    have s : d^n*t ∈ Ioc (0:ℝ) 1 :=
      ⟨mul_pos (pow_pos hd.1 _) (hd.1.trans_le ht.1),
        (mul_le_of_le_one_left (hd.1.le.trans ht.1) (pow_le_one₀ hd.1.le hd.2.le)).trans ht.2⟩
    rw [pow_succ,mul_right_comm,Real.mul_rpow s.1.le hd.1.le]
    apply (drift _ s).trans
    refine (add_le_add (mul_le_mul_of_nonneg_left ih qp.le) le_rfl).trans ?_
    have take := mul_le_mul_of_nonneg_left pay (Real.rpow_nonneg s.1.le ρ)
    unfold Z at take
    linarith only [take]

end SHEUnified.Group12.Price
end
#check SHEUnified.Group12.Price.at_all_ratios
#print axioms SHEUnified.Group12.Price.at_all_ratios
