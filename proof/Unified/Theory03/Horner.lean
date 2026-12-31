import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Unified.Theory03

def coeff (j : ℕ) : ℝ := 1 / (2 * (j : ℝ) + 1)

def horner (D : ℝ → ℝ) (u : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, j => D (u * horner D u n (j+1)) + D (coeff j)

theorem step {e w u a b c p q : ℝ}
    (hm : 0 ≤ u*b-p ∧ u*b-p ≤ e) (hr : 0 ≤ c-q ∧ c-q ≤ e)
    (hu : 0 ≤ u) (hw : w ≤ 1/9) (huw : u ≤ w) (hg : w-u ≤ 2*e)
    (ha : 0 ≤ a) (ha' : a ≤ 9/8) (hab : b ≤ a) :
    let r := w*a+c - (p + q)
    0 ≤ r ∧ r ≤ (a-b)/9 + (2*(9/8)+2)*e := by
  dsimp
  have hp := mul_nonneg (sub_nonneg.mpr huw) ha
  have hq := mul_nonneg hu (sub_nonneg.mpr hab)
  have hx := mul_le_mul hg ha' ha (by linarith : 0 ≤ 2*e)
  have hy := mul_le_mul_of_nonneg_right (huw.trans hw) (sub_nonneg.mpr hab)
  constructor <;> linarith only [hp,hq,hx,hy,hm.1,hm.2,hr.1,hr.2]

theorem rounded_horner {e w u : ℝ} (D : ℝ → ℝ)
    (hd : ∀ x : ℝ, 0 ≤ x - D x ∧ x - D x ≤ e)
    (hu : 0 ≤ u) (hw : w ≤ 1/9) (huw : u ≤ w) (hg : w-u ≤ 2*e)
    (n j : ℕ) :
    let a := horner id w n j
    let b := horner D u n j
    0 ≤ a ∧ a ≤ 9/8 ∧ 0 ≤ a-b ∧ a-b ≤ 5*e := by
  have he : 0 ≤ e := (hd 0).1.trans (hd 0).2
  induction n generalizing j with
  | zero => norm_num [horner, he]
  | succ n ih =>
    obtain ⟨ha,hb,hc,hf⟩ := ih (j+1)
    have h := step (hd (u * horner D u n (j+1))) (hd (coeff j)) hu hw huw hg ha hb (sub_nonneg.mp hc)
    have h0 : 0 ≤ coeff j := by unfold coeff; positivity
    have h1 : coeff j ≤ 1 := by
      unfold coeff
      rw [div_le_iff₀ (by positivity : 0 < 2 * (j : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    simp only [horner, id_eq]
    refine ⟨add_nonneg (mul_nonneg (hu.trans huw) ha) h0, ?_, h.1, ?_⟩
    · linarith only [mul_le_mul hw hb ha (by norm_num : (0:ℝ) ≤ 1/9), h1]
    · linarith only [h.2, hf, he]

/-- No consistency of the two rounding choices across steps is needed. -/
theorem rounded_inner {e w u : ℝ} (he : 0 ≤ e)
    (hu : 0 ≤ u) (hw : w ≤ 1/9) (huw : u ≤ w) (hg : w-u ≤ 2*e)
    (b p q : ℕ → ℝ) (base : b 75 = 0)
    (hm : ∀ j < 75, 0 ≤ u*b (j+1)-p j ∧ u*b (j+1)-p j ≤ e)
    (hr : ∀ j < 75, 0 ≤ coeff j-q j ∧ coeff j-q j ≤ e)
    (hbrec : ∀ j < 75, b j = p j + q j) (j : ℕ) (hj : j ≤ 75) :
    let a := horner id w (75-j) j
    0 ≤ a ∧ a ≤ 9/8 ∧ 0 ≤ a-b j ∧ a-b j ≤ 5*e := by
  induction hj using Nat.decreasingInduction with
  | self => norm_num [horner,base,he]
  | of_succ j hj ih =>
    obtain ⟨ha,hb,hc,hf⟩ := ih
    have h := step (hm j hj) (hr j hj) hu hw huw hg ha hb (sub_nonneg.mp hc)
    have h0 : 0 ≤ coeff j := by unfold coeff; positivity
    have h1 : coeff j ≤ 1 := by
      unfold coeff
      rw [div_le_iff₀ (by positivity : 0 < 2 * (j : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [show 75-j = 75-(j+1)+1 by omega, hbrec j hj]
    simp only [horner, id_eq]
    refine ⟨add_nonneg (mul_nonneg (hu.trans huw) ha) h0, ?_, h.1, ?_⟩
    · linarith only [mul_le_mul hw hb ha (by norm_num : (0:ℝ) ≤ 1/9), h1]
    · linarith only [h.2,hf,he]

#print axioms rounded_inner
#print axioms step
#print axioms rounded_horner
end Unified.Theory03
