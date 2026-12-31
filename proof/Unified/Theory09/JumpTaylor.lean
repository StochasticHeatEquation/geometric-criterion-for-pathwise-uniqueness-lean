import Unified.Theory09.ProjectionAtoms
import Unified.ClockIto

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open Laplace

def secondError (φ d : ℝ → ℝ) (y z : ℝ) := φ (y + z) - φ y - d y * z

theorem smooth_cost {φ d d₂ : ℝ → ℝ} {B : ℝ}
    (hd : ∀ x, HasDerivAt φ (d x) x) (h₂ : ∀ x, HasDerivAt d (d₂ x) x)
    (hb : ∀ x, ‖d x‖ ≤ B) (hc : ∀ x, ‖d₂ x‖ ≤ B) (y z : ℝ) :
    ‖secondError φ d y z‖ ≤ (2 * B) * (Stable.cost z).toReal := by
  have hB := (norm_nonneg _).trans (hb y)
  have hLip (x : ℝ) : ‖d x - d y‖ ≤ B * ‖x - y‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ => (h₂ w).hasDerivWithinAt) (fun w _ => hc w) (mem_univ _) (mem_univ _)
  have hlin (x : ℝ) : ‖d x - d y‖ ≤ 2*B :=
    (norm_sub_le ..).trans (by rw [two_mul]; exact add_le_add (hb _) (hb _))
  have hbound (C : ℝ) (h : ∀ t ∈ Icc (0:ℝ) 1, ‖d (y+t*z) - d y‖ ≤ C) :
      ‖secondError φ d y z‖ ≤ C * ‖z‖ := by
    let G := fun t : ℝ => secondError φ d y (t*z)
    have hG (t : ℝ) : HasDerivAt G ((d (y+t*z)-d y)*z) t := by
      have htz := (hasDerivAt_id' t).mul_const z
      convert (((hd _).comp t (htz.const_add y)).sub_const (φ y)).sub
        (htz.const_mul (d y)) using 1
      · rfl
      · simp [sub_mul]
    have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hG t).hasDerivWithinAt)
      (fun t ht => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg z))
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [G,secondError] using he
  rcases min_choice (‖z‖ₑ ^ 2) ‖z‖ₑ with he|he
  · rw [Stable.cost,he,ENNReal.toReal_pow,toReal_eNorm, sq,← mul_assoc]
    apply hbound
    intro t ht
    apply (hLip _).trans
    rw [add_sub_cancel_left,norm_mul,Real.norm_of_nonneg ht.1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [ht.2]) (norm_nonneg _)
  · rw [Stable.cost,he,toReal_eNorm]
    exact hbound _ fun _ _ => hlin _

def expError (y z : ℝ) := Real.exp (-y) * psi z

theorem expError_cost {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ‖expError y z‖ ≤ 1 * (Stable.cost z).toReal := by
  rw [expError,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))
    (by simpa only [toReal_eNorm] using ENNReal.toReal_mono (cost_finite _) (psi_cost hz))
    (norm_nonneg _) zero_le_one

end Unified.Theory09
