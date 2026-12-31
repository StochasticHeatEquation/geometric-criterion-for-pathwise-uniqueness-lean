import Unified.Theory03.Cache
import Unified.Theory03.ExpData
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Unified.Theory03.Fixed
noncomputable section
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem holds_one : Holds one 1 := by simpa [one] using of_point 1

theorem holds_order {a : I} {x : ℝ} (h : Holds a x) : a.lo ≤ a.hi := by
  exact_mod_cast h.1.trans h.2

theorem scaleInt : 0 < S := by decide

theorem mul_floor {a b : I} {x y : ℝ} (ha : Holds a x) (hb : Holds b y)
    (ha' : 0 ≤ a.lo) (hb' : 0 ≤ b.lo) :
    (mul a b).lo = a.lo*b.lo / S := by
  have H := holds_order ha
  have K := holds_order hb
  have h₁ := mul_le_mul_of_nonneg_left K ha'
  have h₂ := mul_le_mul_of_nonneg_right H hb'
  have h₃ := mul_le_mul_of_nonneg_left K (ha'.trans H)
  simp only [mul, min_eq_left h₁, min_eq_left h₃, min_eq_left h₂]

def series (x : ℝ) (j n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), x^i * j.factorial / (j+i).factorial

theorem series_succ (x : ℝ) (j n : ℕ) :
    series x j (n+1) = 1 + x * series x (j+1) n / ((j:ℝ)+1) := by
  unfold series
  rw [sum_range_succ', pow_zero, one_mul, add_zero,
    div_self (by positivity : (j.factorial:ℝ) ≠ 0), add_comm _ (1:ℝ),
    mul_sum, div_eq_mul_inv (∑ i ∈ range (n+1), _) ((j:ℝ)+1), sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ, show j+(i+1) = j+1+i by omega, Nat.factorial_succ j]
  push_cast
  field_simp

theorem taylor_horner {a : I} {x : ℝ} (h : Holds a x) (hp : 0 ≤ a.lo)
    (n j : ℕ) (hn : j+n = 42) :
    Holds (expTerms a n) (series x j n) ∧ S ≤ (expTerms a n).lo := by
  induction n generalizing j with
  | zero =>
    have eq : series x j 0 = 1 := by simp [series, Nat.factorial_ne_zero]
    rw [eq,expTerms]
    exact ⟨holds_one, by simp [one,point]⟩
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (j+1) (by omega)
    have hq : 0 < 42-(n:ℤ) := by omega
    have hz := of_divInt (of_mul h ha) (k := 42-(n:ℤ)) (by exact_mod_cast hq)
    rw [show ((42-(n:ℤ):ℤ):ℝ) = (j:ℝ)+1 by
      exact_mod_cast (show 42-(n:ℤ) = (j:ℤ)+1 by omega)] at hz
    rw [series_succ, expTerms]
    refine ⟨of_add holds_one hz, ?_⟩
    change S ≤ (point 1).lo + (mul a (expTerms a n)).lo / (42-(n:ℤ))
    rw [mul_floor h ha hp (scaleInt.le.trans hb)]
    have hpos := Int.ediv_nonneg (Int.ediv_nonneg
      (mul_nonneg hp (scaleInt.le.trans hb)) scaleInt.le) hq.le
    simpa [point] using add_le_add_right hpos S

theorem taylor_tail {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    0 ≤ Real.exp x - series x 0 42 ∧ Real.exp x - series x 0 42 ≤ eps := by
  have eq : series x 0 42 = ∑ i ∈ range 43, x^i / i.factorial := by
    simp [series]
  rw [eq]
  refine ⟨sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hx _), ?_⟩
  have h := Real.exp_bound' hx (by linarith) (n := 43) (by decide)
  apply (sub_le_iff_le_add').mpr
  refine h.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (1/4:ℝ)^43 * ((43:ℝ)+1) / ((Nat.factorial 43 : ℝ)*43) := by
      gcongr <;> norm_num
    _ ≤ eps := by norm_num [eps, Nat.factorial]

theorem reduced_exp {a : I} {x : ℝ} (h : Holds a x) (hp : 0 ≤ a.lo)
    (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    Holds (add (expTerms a 42) ⟨0,1⟩) (Real.exp x) ∧
    S ≤ (add (expTerms a 42) ⟨0,1⟩).lo := by
  obtain ⟨ha,hb⟩ := taylor_horner h hp 42 0 rfl
  obtain ⟨l,r⟩ := taylor_tail hx hu
  have herr : Holds ⟨0,1⟩ (Real.exp x - series x 0 42) := by
    simp only [Holds,Int.cast_zero,Int.cast_one]
    exact ⟨mul_nonneg l scale_pos.le, (mul_le_mul_of_nonneg_right r scale_pos.le).trans
      (by norm_num [eps,S])⟩
  refine ⟨?_, by simpa [add] using hb⟩
  have result := of_add ha herr
  rwa [show series x 0 42 + (Real.exp x - series x 0 42) = Real.exp x by ring] at result

#print axioms holds_one
#print axioms holds_order
#print axioms scaleInt
#print axioms mul_floor
#print axioms series_succ
#print axioms taylor_horner
#print axioms taylor_tail
#print axioms reduced_exp
end
end Unified.Theory03.Fixed
