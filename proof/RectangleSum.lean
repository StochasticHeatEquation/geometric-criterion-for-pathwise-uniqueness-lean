import RectangleJoin
open Real Finset
noncomputable section
namespace RectangleScreen

def term (h p : ℝ) (i : ℕ) := h * (((i:ℝ)+1)*h)^(-p)

theorem increment {h p : ℝ} (hh : 0 < h) (hp : 0 ≤ p) (hp' : p < 1) (i : ℕ) :
    (1-p) * term h p i ≤ (((i:ℝ)+1)*h)^(1-p) - ((i:ℝ)*h)^(1-p) := by
  let x := ((i:ℝ)+1)*h
  have hx : 0 < x := by unfold x; positivity
  have hl : h ≤ x := by unfold x; nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  have ha := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ -h/x by rw [le_div_iff₀ hx]; linarith)
    (show 0 ≤ 1-p by linarith) (show 1-p ≤ 1 by linarith)
  have eq : (1 + -h/x)*x = (i:ℝ)*h := by
    rw [add_mul,div_mul_cancel₀ _ hx.ne']
    unfold x
    ring
  have hb := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hx.le (1-p))
  rw [← Real.mul_rpow (by linarith [show -1 ≤ -h/x by rw [le_div_iff₀ hx]; linarith]) hx.le,eq] at hb
  have hc : x^(1-p) = x * x^(-p) := by
    rw [sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one]
  change (1-p) * (h * x^(-p)) ≤ x^(1-p) - _
  rw [hc] at hb ⊢
  rw [show (1+(1-p)*(-h/x))*(x*x^(-p)) = x*x^(-p) - (1-p)*(h*x^(-p)) by field_simp; ring] at hb
  linarith

theorem row {h p : ℝ} (hh : 0 < h) (hp : 0 ≤ p) (hp' : p < 1)
    {n : ℕ} (hn : (n:ℝ)*h ≤ 4) :
    ∑ i ∈ range n, term h p i ≤ (4:ℝ)^(1-p)/(1-p) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-p),mul_comm,mul_sum]
  have hs := sum_le_sum (s:=range n) (fun i _ => increment hh hp hp' i)
  have htel := sum_range_sub (fun i : ℕ => ((i:ℝ)*h)^(1-p)) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,Real.zero_rpow
    (by linarith : 1-p ≠ 0), sub_zero] at htel
  exact hs.trans (htel.trans_le (Real.rpow_le_rpow (by positivity) hn (by linarith)))

#print axioms row
end RectangleScreen
