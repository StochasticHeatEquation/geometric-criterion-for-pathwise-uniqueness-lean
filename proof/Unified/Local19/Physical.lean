import Unified.Local19.Assembly
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The panel schedule, integral and error budget in cert-data and
cert-quadrature-proof (25b7dffd). No bounds on tails or Gauss errors
are imposed on the table entries themselves. -/

noncomputable section
open Real MeasureTheory

namespace Unified.Local19

def edge (j : ℕ) : ℝ :=
  if j < 50 then (3/2 : ℝ) ^ j / 2 ^ 30 else 1/2 + (j - 50 : ℕ) / (10 : ℝ)

theorem edge_initial : edge 0 = 1 / 2 ^ 30 := by norm_num [edge]

theorem edge_final : edge 55 = 1 := by norm_num [edge]

theorem edge_rule {j : ℕ} (hj : j < 50) :
    edge (j+1) = min (3 * edge j / 2) (1/2) := by
  by_cases h : j + 1 < 50
  · have hp : (3/2 : ℝ) ^ (j+1) ≤ (3/2 : ℝ) ^ 49 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hm : (3/2 : ℝ) ^ (j+1) / 2 ^ 30 ≤ 1/2 :=
      (div_le_div_of_nonneg_right hp (by positivity)).trans (by norm_num)
    rw [edge, ite_eq_left h, edge, ite_eq_left hj,
      show 3 * ((3/2 : ℝ) ^ j / 2 ^ 30) / 2 = (3/2 : ℝ) ^ (j+1) / 2 ^ 30 by
        rw [pow_succ]; ring, min_eq_left hm]
  · have he : j = 49 := by omega
    subst j
    norm_num [edge]

theorem edge_tenth {j : ℕ} (hj : 50 ≤ j) : edge (j+1) = edge j + 1/10 := by
  rw [edge, ite_eq_right (by omega), edge, ite_eq_right (by omega),
    show j + 1 - 50 = j - 50 + 1 by omega]
  push_cast
  ring

theorem edge_step (j : ℕ) : edge j < edge (j+1) := by
  by_cases hj : j < 50
  · have hp : (3/2 : ℝ) ^ j ≤ (3/2 : ℝ) ^ 49 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [edge_rule hj, edge, ite_eq_left hj, lt_min_iff]
    exact ⟨by linarith [pow_pos (by norm_num : (0 : ℝ) < 3/2) j],
      (div_le_div_of_nonneg_right hp (by positivity)).trans_lt (by norm_num)⟩
  · rw [edge_tenth (by omega : 50 ≤ j)]
    linarith

def positivePanel (r : Fin 55) : Panel :=
  ⟨edge r.val, edge (r.val+1), 22, edge_step r.val, by decide⟩

def amplitudeNode (r : Fin 55) (k : Fin 22) : ℝ := (positivePanel r).point k

theorem amplitude_mem (r : Fin 55) (k : Fin 22) : amplitudeNode r k ∈ Set.Icc 0 1 := by
  have hm := (strictMono_nat_of_lt_succ edge_step).monotone
  obtain ⟨hl, hu⟩ := (positivePanel r).point_mem k
  have h0 : 0 ≤ edge 0 := by rw [edge_initial]; positivity
  exact ⟨(h0.trans (hm (Nat.zero_le r.val))).trans hl,
    hu.trans ((hm (show r.val + 1 ≤ 55 by omega)).trans_eq edge_final)⟩

def exactBasis (x β v : ℝ) (i : Fin 20) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), kernel0 x β s * shifted v i s

def basisNodes : TableArray ℝ :=
  fun r k j l i => exactBasis (globalX.point j) (globalBeta.point l) (amplitudeNode r k) i

def directBudget : ℝ :=
  1 / 2 ^ 59 + 2 * exp (-38) + 384 * (2/7) ^ 38 + 144000 * (15/56) ^ 38

theorem total_budget :
    directBudget + 48 * 10 ^ 8 * (5/33) ^ 32 < 1.202 / 10 ^ 16 := by
  have he : exp (-38) ≤ 1 / (2.71828 : ℝ) ^ 38 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ exp 1 ^ 38 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 38 := by rw [← exp_ofNat_mul, mul_one]
  unfold directBudget
  grw [he]
  norm_num

namespace Rule19

set_option maxRecDepth 8192

variable (g : Rule19)

attribute [local irreducible] direct discrete exactBasis

private theorem combine_budget {u w z : ℝ} (h : |u - w| ≤ directBudget)
    (h' : |w - z| ≤ 48 * 10 ^ 8 * (5/33) ^ 32) :
    |u - z| < 1.202 / 10 ^ 16 :=
  (abs_sub_le u w z).trans_lt ((add_le_add h h').trans_lt total_budget)

theorem quadrature_error {x β v : ℝ} (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) (hv : v ∈ Set.Icc 0 1) (i : Fin 20)
    (h : |exactBasis x β v i - g.direct x β v i| ≤ directBudget) :
    |exactBasis x β v i - g.discrete x β v i| < 1.202 / 10 ^ 16 :=
  combine_budget (u := exactBasis x β v i) (w := g.direct x β v i) (z := g.discrete x β v i)
    h (g.discrete_error hx hβ hv i)

def Assembly.integralTable {T : TestedTable} (a : g.Assembly amplitudeNode T)
    (h : ∀ r k j l i, |basisNodes r k j l i -
      g.direct (globalX.point j) (globalBeta.point l) (amplitudeNode r k) i| ≤ directBudget) :
    SharedTable :=
  a.shared basisNodes fun r k j l i => by
    apply le_trans _ (by norm_num : (1.202 : ℝ) / 10 ^ 16 ≤ 1 / 10 ^ 15)
    exact (g.quadrature_error (globalX.point_mem j) (globalBeta.point_mem l)
      (amplitude_mem r k) i (h r k j l i)).le

end Rule19
end Unified.Local19
