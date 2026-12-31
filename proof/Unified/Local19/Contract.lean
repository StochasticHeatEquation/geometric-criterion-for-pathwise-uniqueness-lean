import Unified.Local19.Rule
import Unified.Local19.Rounding

/-! The two exact contractions of cert-tests. Fin 90 × Fin 19 is in
increasing panel order. The last 25 panels start at 1, 2, 7/2, …, 73/2. -/

noncomputable section
open Finset Polynomial

namespace Unified.Local19

def Panel.cardinal (p : Panel) (s : ℝ) (j : Fin p.n) : ℝ :=
  (∏ k ∈ univ.erase j, (s - p.point k)) /
    ∏ k ∈ univ.erase j, (p.point j - p.point k)

theorem Panel.cardinal_row (p : Panel) (s : ℝ) (j : Fin p.n) :
    p.cardinal s j = row ((coordinate p.lo p.hi).eval s) j := by
  let P : ℝ[X] := ∏ k ∈ univ.erase j, (X - C (p.point k))
  have hd : P.natDegree < p.n := by
    unfold P
    rw [natDegree_prod_of_monic (h := fun k _ => monic_X_sub_C (p.point k))]
    simpa [card_erase_of_mem] using Nat.sub_lt p.pos (by decide : 0 < 1)
  have he (t : ℝ) : P.eval t = ∏ k ∈ univ.erase j, (t - p.point k) := by
    simp [P, Polynomial.eval_prod]
  have hn : P.eval (p.point j) ≠ 0 := by
    rw [he]
    refine prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr ?_
    exact fun h => (mem_erase.mp hk).1 ((node_strictMono p.lt _).injective h).symm
  have h := p.fit_exact P hd s
  rw [Panel.apply, Panel.fit_sum, sum_eq_single j] at h
  · unfold cardinal
    rw [← he, ← he]
    exact (div_eq_iff hn).mpr h.symm
  · intro k _ hkj
    rw [Function.comp_apply, he, prod_eq_zero (mem_erase.mpr ⟨hkj, mem_univ k⟩)
      (by simp), mul_zero]
  · simp

abbrev SmallRow := Fin 90 × Fin 19
abbrev LastRow := Fin 25 × Fin 19
abbrev JointRow := Fin shiftedPanel.n ⊕ LastRow

namespace Rule19

variable (g : Rule19)

def lastLeft (j : Fin 25) : ℝ := if j.val = 0 then 1 else 2 + (j.val - 1 : ℕ) * (3/2 : ℝ)
def lastWidth (j : Fin 25) : ℝ := if j.val = 0 then 1 else 3/2

def lastNode (p : LastRow) : ℝ := g.nodeAt (lastLeft p.1) (lastWidth p.1) p.2

def lastWeight (x β : ℝ) (p : LastRow) : ℝ :=
  g.weightAt (lastWidth p.1) p.2 * kernel0 x β (g.lastNode p)

def first (x β : ℝ) (j : Fin shiftedPanel.n) : ℝ :=
  ∑ p : SmallRow, g.smallWeight x β p * shiftedPanel.cardinal (g.smallNode p) j

def jointWeight (x β : ℝ) : JointRow → ℝ :=
  Sum.elim (g.first x β) (g.lastWeight x β)

def jointNode : JointRow → ℝ := Sum.elim shiftedPanel.point g.lastNode

def discrete (x β v : ℝ) (i : Fin 20) : ℝ :=
  ∑ p, g.jointWeight x β p * shifted v i (g.jointNode p)

def direct (x β v : ℝ) (i : Fin 20) : ℝ :=
  (∑ p, g.smallWeight x β p * shifted v i (g.smallNode p)) +
    ∑ p, g.lastWeight x β p * shifted v i (g.lastNode p)

theorem first_sum (x β : ℝ) (f : ℝ → ℝ) :
    ∑ j, g.first x β j * f (shiftedPanel.point j) =
      ∑ p, g.smallWeight x β p * shiftedPanel.apply f (g.smallNode p) := by
  simp only [first, sum_mul, Panel.cardinal_row, Panel.apply, Panel.fit_sum,
    Function.comp_apply, mul_sum, mul_assoc]
  rw [sum_comm]

theorem discrete_error {x β v : ℝ} (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) (hv : v ∈ Set.Icc 0 1) (i : Fin 20) :
    |g.direct x β v i - g.discrete x β v i| ≤ 48 * 10 ^ 8 * (5 / 33) ^ 32 := by
  unfold direct discrete
  rw [Fintype.sum_sum_type]
  simp only [jointWeight, jointNode, Sum.elim_inl, Sum.elim_inr]
  rw [g.first_sum, add_sub_add_right_eq_sub]
  exact g.weighted_shift_error hx hβ hv i

end Rule19
end Unified.Local19
