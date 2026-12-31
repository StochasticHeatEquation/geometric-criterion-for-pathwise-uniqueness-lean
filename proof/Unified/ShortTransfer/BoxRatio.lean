import SheTheorem.HeatKernel
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set SheTheorem
namespace SHEUnified.K3.Physical
/-- Arbitrarily small ratios p_s/p_128 outside one closed centred
interval, uniformly over all y and all finite starts. -/
theorem heat_ratio_tail {s η : ℝ} (hs : 0 < s) (hs' : s < 128) (hη : 0 < η) :
    ∃ R > (0:ℝ), ∀ y : ℝ, R ≤ |y| → heatKernel s y ≤ η * heatKernel 128 y := by
  let A := (Real.sqrt (2*Real.pi*s))⁻¹
  let B := (Real.sqrt (2*Real.pi*128))⁻¹
  let d := 1/(2*s) - 1/256
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hd : 0 < d := by
    unfold d
    exact sub_pos.mpr (div_lt_div_of_pos_left one_pos (by positivity) (by linarith))
  let e := η * B / A
  have ep : 0 < e := by unfold e; positivity
  let R := max 1 (-Real.log e / d) + 1
  have rp : 0 < R := by unfold R; linarith [le_max_left (1:ℝ) (-Real.log e/d)]
  refine ⟨R,rp,fun y hy => ?_⟩
  have r1 : 1 ≤ R := by unfold R; linarith [le_max_left (1:ℝ) (-Real.log e/d)]
  have y1 : 1 ≤ |y| := r1.trans hy
  have yy : R ≤ y^2 := by
    have h := mul_nonneg (sub_nonneg.mpr y1) (abs_nonneg y)
    nlinarith [sq_abs y]
  have hk : -Real.log e / d ≤ R := by
    unfold R
    linarith [le_max_right (1:ℝ) (-Real.log e/d)]
  have hk' : -Real.log e ≤ d * y^2 := by
    have h := (div_le_iff₀ hd).mp (hk.trans yy)
    linarith
  have he : -(y^2)/(2*s) ≤ Real.log e + -(y^2)/256 := by
    unfold d at hk'
    rw [show (1/(2*s)-1/256)*y^2 = y^2/(2*s)-y^2/256 by ring] at hk'
    simp only [neg_div] ; linarith only [hk']
  have ee := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_log ep] at ee
  have h1 : heatKernel s y = A * Real.exp (-(y^2)/(2*s)) := by
    simp only [heatKernel,ite_eq_left hs,A]
  have h2 : heatKernel 128 y = B * Real.exp (-(y^2)/256) := by
    norm_num [heatKernel,ite_eq_left (by norm_num : (0:ℝ) < 128), B]
  have ha : A * e = η * B := by
    change A * (η*B/A) = η*B
    rw [mul_comm,div_mul_cancel₀ _ hA.ne']
  calc
    heatKernel s y = _ := h1
    _ ≤ A * (e * Real.exp (-(y^2)/256)) := mul_le_mul_of_nonneg_left ee hA.le
    _ = η * (B * Real.exp (-(y^2)/256)) := by rw [← mul_assoc,ha,mul_assoc]
    _ = η * heatKernel 128 y := by rw [h2]



#print axioms heat_ratio_tail
end SHEUnified.K3.Physical
