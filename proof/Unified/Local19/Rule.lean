import Unified.Local19.Kernel

/-! Cert-quadrature and cert-tests, 25b7dffd. The Legendre input used
for interpolation is just node containment, positivity and exact mass. -/

noncomputable section
open Finset

namespace Unified.Local19

structure Rule19 where
  t : Fin 19 → ℝ
  w : Fin 19 → ℝ
  inside : ∀ n, t n ∈ Set.Icc (-1) 1
  positive : ∀ n, 0 < w n
  mass : ∑ n, w n = 2

namespace Rule19

variable (g : Rule19) {x β v : ℝ}

def nodeAt (a h : ℝ) (n : Fin 19) := a + h / 2 * (1 + g.t n)

def weightAt (h : ℝ) (n : Fin 19) := h / 2 * g.w n

def smallNode (p : Fin 90 × Fin 19) := g.nodeAt (smallLeft p.1) (smallLeft p.1) p.2

def smallWeight (x β : ℝ) (p : Fin 90 × Fin 19) :=
  g.weightAt (smallLeft p.1) p.2 * kernel0 x β (g.smallNode p)

theorem node_mem {a h : ℝ} (hh : 0 ≤ h) (n : Fin 19) :
    g.nodeAt a h n ∈ Set.Icc a (a + h) := by
  obtain ⟨hl, hu⟩ := g.inside n
  unfold nodeAt
  constructor <;> nlinarith

theorem small_mem (p : Fin 90 × Fin 19) :
    g.smallNode p ∈ Set.Icc (smallLeft p.1) 1 := by
  obtain ⟨ha, hb⟩ := smallLeft_bounds p.1
  obtain ⟨hl, hu⟩ := g.node_mem (a := smallLeft p.1) ha.le p.2
  exact ⟨hl, hu.trans (by linarith)⟩

theorem panel_mass (a : ℝ) : ∑ n, g.weightAt a n = a := by
  unfold weightAt
  rw [← mul_sum, g.mass]
  ring

theorem panel_abs (hx : x ∈ Set.Icc (1/3) (1633/4000)) (hβ : β ∈ Set.Icc 0 (1/2))
    (j : Fin 90) : ∑ n, |g.smallWeight x β (j,n)| ≤ 2 * (2/3 : ℝ) ^ (Fin.revPerm j).val := by
  have ha := (smallLeft_bounds j).1
  apply le_of_mul_le_mul_right _ ha
  rw [sum_mul]
  calc
    _ ≤ ∑ n, g.weightAt (smallLeft j) n * (2 * (2/3 : ℝ) ^ (Fin.revPerm j).val) := by
      refine sum_le_sum fun n _ => ?_
      have hw : 0 ≤ g.weightAt (smallLeft j) n :=
        mul_nonneg (by positivity) (g.positive n).le
      unfold smallWeight
      rw [abs_mul, abs_of_nonneg hw, mul_assoc]
      exact mul_le_mul_of_nonneg_left (kernel_piece hx hβ j (g.small_mem (j,n)).1) hw
    _ = _ := by rw [← sum_mul, g.panel_mass, mul_comm]

theorem small_abs (hx : x ∈ Set.Icc (1/3) (1633/4000)) (hβ : β ∈ Set.Icc 0 (1/2)) :
    ∑ p, |g.smallWeight x β p| ≤ 6 := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun j _ => g.panel_abs hx hβ j).trans ?_
  rw [← mul_sum, Equiv.sum_comp Fin.revPerm (fun j : Fin 90 => (2/3 : ℝ) ^ j.val),
    Fin.sum_univ_eq_sum_range (fun j => (2/3 : ℝ) ^ j)]
  linarith [geom_sum_mul (2/3 : ℝ) 90, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2/3) 90]

/-- No disc or total variation hypothesis is required from the caller. -/
theorem weighted_shift_error (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) (hv : v ∈ Set.Icc 0 1) (i : Fin 20) :
    |(∑ p, g.smallWeight x β p * shifted v i (g.smallNode p)) -
        ∑ p, g.smallWeight x β p * shiftedPanel.apply (shifted v i) (g.smallNode p)| ≤
      48 * 10 ^ 8 * (5 / 33) ^ 32 := by
  refine shifted_weighted_error (shift_unit_disc hv i) univ g.smallNode (g.smallWeight x β)
    (fun p _ => ?_) (g.small_abs hx hβ)
  exact ⟨(smallLeft_bounds p.1).1.le.trans (g.small_mem p).1, (g.small_mem p).2⟩

end Rule19
end Unified.Local19
