import Unified.Local16.Barrier
import Unified.Local16.Threshold

/-! Relate the predictable threshold test to a crossing with a strict
pre-jump gap. Any such selected atom excludes all later atoms. -/
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {ω : Ω} {b w : ℝ}
  {R : Ω → ℝ≥0 → ℝ → ℝ} {p : Point}

theorem select_iff (hc : IsCadlag (fun t => Z t ω)) (ht : 0 < p.1)
    (hp : 0 < Function.leftLim (fun t => Z t ω) p.1)
    (hr : 0 ≤ R ω p.1 p.2.1) (hz : 0 < p.2.2)
    (hj : Z p.1 ω = Function.leftLim (fun t => Z t ω) p.1 * (1+p.2.2*R ω p.1 p.2.1)) :
    jumpTest R (barrier Z b) w (ω,p) = 1 ↔
      (∀ s < p.1, Z s ω ≤ exp b) ∧ Function.leftLim (fun t => Z t ω) p.1 < exp b ∧
        exp (b+w) < Z p.1 ω := by
  by_cases h : ∀ s < p.1, Z s ω ≤ exp b
  · have hj' := hj
    rw [mul_comm p.2.2] at hj'
    have h₁ := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr hz.le)
    have hx (u : Prop) [Decidable u] : (if u then (1:ℝ) else 0) = 1 ↔ u := by
      by_cases h : u <;> simp [h]
    rw [iff_true_intro h,true_and]
    simp only [jumpTest,exceed,barrier_eq hc b ht hp h,hj',hx,
      ← Real.log_lt_iff_lt_exp hp,← Real.lt_log_iff_exp_lt (mul_pos hp h₁),
      Real.log_mul hp.ne' h₁.ne']
    exact and_congr (sub_pos) (by constructor <;> intro e <;> linarith)
  · have he : (p.1,ω) ∉ clean Z b := mt (clean_iff hc b).mp h
    simp [jumpTest,exceed,barrier,he,h]

theorem selected_time_unique {q : Point} (hw : 0 ≤ w)
    (h : (∀ s < p.1, Z s ω ≤ exp b) ∧ exp (b+w) < Z p.1 ω)
    (k : (∀ s < q.1, Z s ω ≤ exp b) ∧ exp (b+w) < Z q.1 ω) : p.1 = q.1 := by
  have he := Real.exp_le_exp.mpr (le_add_of_nonneg_right (a := b) hw)
  exact le_antisymm (not_lt.mp fun hl => (he.trans_lt k.2).not_ge (h.1 _ hl))
    (not_lt.mp fun hl => (he.trans_lt h.2).not_ge (k.1 _ hl))

end Unified.Local16
