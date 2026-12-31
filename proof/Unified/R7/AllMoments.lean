import Unified.R7.MomentTangents
import Unified.R7.Support24

noncomputable section
namespace L29Moment
open MeasureTheory Real Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem cert_moments {n : ℝ → ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2)) (x β : ℝ) (_hx : 1/3 ≤ x)
    (_hx' : x ≤ 1633/4000) (hb : 0 ≤ β) (hp : β ≤ 1/2) :
    let Y := actualY n β
    (∀ i, 0 ≤ Y i) ∧ Y 2 ≤ Y 13 ∧ Y 13 ≤ Y 15 ∧ Y 15 ≤ Y 1 + Y 5/phiZero ∧
    Y 1 + Y 5/phiZero ≤ Y 1 + 3*Y 5 ∧ Y 6 ≤ 1 ∧ Y 9 ≤ 1 ∧
    Y 7 ≤ Y 1 ∧ Y 8 ≤ Y 1 ∧ Y 10 ≤ Y 1 ∧ Y 12 ≤ Y 1 ∧
    Y 11 ≤ 2/exp 1 ∧ Y 16 ≤ Y 9 ∧ Y 16 ≤ 1/4 ∧ Y 16 ≤ Y 11/2 ∧
    Y 14 ≤ -Y 6*log (Y 6) ∧ Y 11 ≤ -2*Y 9*log (Y 9) ∧
    -2*log (Y 9) ≤ Y 3+Y 4 ∧ Y 17 ≤ Y 9-Y 16 ∧ 9/(125*(Y 5)^2) ≤ Y 3 ∧
    (∀ h, 0 < h → lam h*(1-Y 9) ≤ (coef h*(Y 3+Y 4)+Y 11)/2 ∧
      Y 16 ≤ (1-exp (-h)*(1+h))*Y 9 + exp (-h)*Y 11/2) ∧
    (∀ y, 0 < y → y < 1 → (base y+slope y*y)*(1-Y 9)-slope y*Y 16 ≤ (Y 3+Y 4)/2) := by
  intro Y
  have hy := R7Support.bounds hn hm hb hp
  have hg := PowersFull.r_pos hn (le_refl 0) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [zeta_zero] at hg
  change 0 < G n at hg
  obtain ⟨_,hq1,hq2,hq3,hq4⟩ := CertMoments.q_chain hn hb hp
  obtain ⟨_,hz1,hz2,hz3⟩ := CertMoments.z_bounds hn
  have he : Y 3 + Y 4 = m n := sub_add_cancel _ _
  refine ⟨actualY_nonneg hn hm hb hp,hq1,hq2,hq3,hq4,
    hy.small 6 (by simp),hy.small 9 (by simp),hy.mid 7 (by simp),hy.mid 8 (by simp),
    hy.mid 10 (by simp),hy.mid 12 (by simp),?_,hz1,hz2,?_,U_log hn,?_,?_,hz3,
    (sharp_variance hn hm).2,?_,?_⟩
  · have hh := T_tan hn hm (exp_pos (-1))
    rw [log_exp,exp_neg] at hh
    change T n ≤ _
    rw [div_eq_mul_inv]
    linarith only [hh]
  · change Z n ≤ T n/2
    simpa using heat hn hm 0
  · change T n ≤ -2*G n*log (G n)
    linarith only [T_tan hn hm hg]
  · rw [he]
    have hh := m_tan hn hm hg
    rw [div_self hg.ne'] at hh
    change -2*log (G n) ≤ _
    linarith only [hh]
  · intro h hh
    rw [he]
    exact ⟨exponential hn hm hh,heat hn hm h⟩
  · intro y hy hy'
    rw [he]
    exact lower hn hm hy hy'

#check cert_moments
#print axioms cert_moments
end L29Moment
