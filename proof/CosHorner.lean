import OrdinaryArithmetic
open Finset Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
namespace CertOrdinary
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def divisor (i : ℕ) : ℤ := (2*(i:ℤ)+2)*(2*(i:ℤ)+1)
def cosH (u : Interval) : ℕ → ℕ → Interval
  | 0,_ => one
  | n+1,i => add one (divInt (mul (neg (mul u u)) (cosH u n (i+1))) (divisor i))

noncomputable def realH (x : ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 1
  | n+1,i => 1 + (-(x*x))*realH x n (i+1) / (divisor i:ℝ)

theorem cosH_inside {u : Interval} {x : ℝ} (h : inside u x) (n i : ℕ) :
    inside (cosH u n i) (realH x n i) := by
  induction n generalizing i with
  | zero => exact one_mem
  | succ n ih =>
    have hp : 0 < divisor i := by unfold divisor; positivity
    exact add_mem one_mem (divInt_mem (mul_mem (neg_mem (mul_mem h h)) (ih (i+1))) hp)

noncomputable def term (x : ℝ) (i : ℕ) := (-1:ℝ)^i * x^(2*i) / (Nat.factorial (2*i):ℝ)

theorem term_step (x : ℝ) (i : ℕ) :
    term x (i+1) = term x i * (-(x*x)) / (divisor i:ℝ) := by
  unfold term divisor
  rw [show 2*(i+1) = 2*i+2 by omega, Nat.factorial_succ, Nat.factorial_succ,
    pow_succ (-1:ℝ),pow_add]
  push_cast
  have hp : (0:ℝ) < Nat.factorial (2*i) := by positivity
  field_simp
  <;> ring

theorem realH_series (x : ℝ) (n i : ℕ) :
    term x i * realH x n i = ∑ j ∈ range (n+1), term x (i+j) := by
  induction n generalizing i with
  | zero => simp [realH]
  | succ n ih =>
    rw [sum_range_succ',realH]
    rw [Nat.add_zero,show (fun j => term x (i+(j+1))) = (fun j => term x (i+1+j)) by
      funext j; congr 1; omega, ← ih,term_step]
    ring

theorem literal_cosine {u : Interval} {x : ℝ} (h : inside u x) (hx : |x| ≤ 4) :
    inside (widen (cosH u 52 0)) (Real.cos x) := by
  have he : realH x 52 0 = cos104 x := by
    have e := realH_series x 52 0
    rw [show term x 0 = 1 by simp [term],one_mul] at e
    simpa only [Nat.zero_add,cos104,term] using e
  apply cos104_inside hx
  rw [← he]
  exact cosH_inside h 52 0

#print axioms cosH_inside
#print axioms term_step
#print axioms realH_series
#print axioms literal_cosine
end CertOrdinary

