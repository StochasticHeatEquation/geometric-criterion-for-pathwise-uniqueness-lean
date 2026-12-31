import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Unified.Group07

theorem exponent_room {k a ρ : ℝ}
    (hk : 1/2 ≤ k) (ha : a = k + 1/2)
    (hr : 0 < ρ) (_hr' : ρ < 1/2) (hrk : k + ρ < 1)
    (large : 3/4 ≤ k → k < 1 → 1-k ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < k → k < 3/4 → 9*k - 13/2 ≤ ρ) :
    (a-1)*(a+1-ρ) < 1/2 ∧
    ∃ σ b : ℝ, 0 < σ ∧ σ < ρ ∧ 0 < b ∧
      0 < b/a - a - 1 + σ ∧ 0 < 1/2 - b*(1-1/a) ∧ 2*σ + k/2 < 1 := by
  have ku : k < 3/4 := by
    by_contra! h
    linarith [large h (by linarith)]
  have alo : 1 ≤ a := by linarith
  have ap : 0 < a := by linarith
  have ax : 0 ≤ a-1 := by linarith
  have au : a-1 < 1 := by linarith
  let t : ℝ := min ρ (1/4)
  have tr : t ≤ ρ := min_le_left _ _
  have tu : t ≤ 1/4 := min_le_right _ _
  have tp : 0 < t := lt_min hr (by norm_num)
  have gap : (a-1)*(a+1-t) < 1/2 := by
    rcases le_or_gt k (Real.sqrt (3/2)-1/2) with kl|kl
    · have a2 : a^2 ≤ 3/2 := by
        have hle : a ≤ Real.sqrt (3/2) := by linarith
        exact (pow_le_pow_left₀ ap.le hle 2).trans_eq (Real.sq_sqrt (by norm_num))
      rcases ax.eq_or_lt with h|h
      · rw [← h,zero_mul]
        norm_num
      · nlinarith [mul_pos h tp]
    · have low : 9*k - 13/2 ≤ t := le_min (mid kl ku) (by linarith)
      have bound := mul_le_mul_of_nonneg_left low ax
      rw [ha] at bound ⊢
      nlinarith [sq_pos_of_pos (sub_pos.mpr ku)]
  refine ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left tr _) ax).trans_lt gap, ?_⟩
  let δ := 1/2 - (a-1)*(a+1-t)
  have dp : 0 < δ := sub_pos.mpr gap
  obtain ⟨e,ep,em⟩ := exists_between (lt_min tp dp)
  have et : e < t := (lt_min_iff.mp em).1
  have ed : e < δ := (lt_min_iff.mp em).2
  let σ := t-e
  have sp : 0 < σ := sub_pos.mpr et
  have sr : σ < t := sub_lt_self t ep
  let d := 1/2 - (a-1)*(a+1-σ)
  have dpos : 0 < d := by
    have h := (mul_lt_of_lt_one_left ep au).trans ed
    unfold δ at h
    unfold d σ
    linarith
  let q := a + 1 - σ + d
  have qp : 0 < q := by unfold q; linarith
  refine ⟨σ,a*q,sp,sr.trans_le tr,mul_pos ap qp,?_,?_,by linarith⟩
  · rw [mul_div_cancel_left₀ _ ap.ne']
    unfold q
    linarith
  · have id : a*q*(1-1/a) = (a-1)*q := by field_simp
    rw [id]
    have h := mul_lt_of_lt_one_left dpos au
    unfold q
    have de : d = 1/2 - (a-1)*(a+1-σ) := rfl
    linarith

end Unified.Group07

#check Unified.Group07.exponent_room
#print axioms Unified.Group07.exponent_room
