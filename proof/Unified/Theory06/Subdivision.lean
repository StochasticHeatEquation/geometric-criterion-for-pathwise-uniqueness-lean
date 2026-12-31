import Unified.Theory06.Curve

noncomputable section
namespace Unified.Theory06
open Finset

def basis (n i : ℕ) (t : ℝ) := (n.choose i : ℝ) * t^i * (1-t)^(n-i)

private theorem pascal (n i : ℕ) (hi : i ≤ n) (t : ℝ) :
    basis (n+1) (i+1) t = t*basis n i t + (1-t)*basis n (i+1) t := by
  unfold basis
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ t]
  rcases hi.eq_or_lt with rfl | h
  · simp
    ring
  · have e : (1-t)^(n-i) = (1-t)^(n-(i+1))*(1-t) := by
      rw [← pow_succ, show n - (i+1) + 1 = n-i by omega]
    rw [e]
    ring

/-- Identification with the binomial polynomial used in cert-data. -/
theorem binomial (n : ℕ) (t : ℝ) (a : ℕ → ℝ) :
    curve n t a = ∑ i ∈ range (n+1), basis n i t * a i := by
  induction n generalizing a with
  | zero => simp [curve, basis]
  | succ n ih =>
    rw [curve, ih, ih, sum_range_succ' (fun i => basis (n+1) i t * a i)]
    have e : (∑ i ∈ range (n+1), basis (n+1) (i+1) t * a (i+1)) =
        t * (∑ i ∈ range (n+1), basis n i t * a (i+1)) +
        (1-t) * (∑ i ∈ range (n+1), basis n (i+1) t * a (i+1)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [pascal n i (by exact Nat.le_of_lt_succ (mem_range.mp hi))]
      ring
    have h := sum_range_succ' (fun i => basis n i t * a i) (n+1)
    rw [sum_range_succ] at h
    have z : basis n (n+1) t = 0 := by simp [basis]
    have b : basis (n+1) 0 t = (1-t) * basis n 0 t := by simp [basis, pow_succ']
    rw [z, zero_mul, add_zero] at h
    rw [e, b, mix, h]
    ring

/-- Rounded midpoint triangle. The two children read opposite edges. -/
def tri (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => a i
  | k+1, i => - (-(tri a k i + tri a k (i+1)) / 2)

def lower (a : ℕ → ℤ) (i : ℕ) := tri a i 0
def upper (n : ℕ) (a : ℕ → ℤ) (i : ℕ) := tri a (n-i) i

def evalI (n : ℕ) (t : ℝ) (a : ℕ → ℤ) := curve n t (fun i => (a i : ℝ))

private theorem half_le (a : ℕ → ℤ) (k j : ℕ) :
    curve k (1/2) (fun i => (a (j+i) : ℝ)) ≤ tri a k j := by
  induction k generalizing j with
  | zero => simp [curve, tri]
  | succ k ih =>
    rw [curve]
    have e : (fun i : ℕ => (a (j+(i+1)) : ℝ)) = fun i => (a (j+1+i) : ℝ) := by
      funext i
      rw [show j+(i+1) = j+1+i by omega]
    rw [e]
    refine (mix_le (t := 1/2) (by constructor <;> norm_num) (ih j) (ih (j+1))).trans ?_
    have h : tri a k j + tri a k (j+1) ≤ 2 * tri a (k+1) j := by rw [tri]; omega
    have g : (tri a k j : ℝ) + tri a k (j+1) ≤ 2 * (tri a (k+1) j : ℝ) := by exact_mod_cast h
    unfold mix
    linarith

private theorem left_id (n : ℕ) (t : ℝ) (a : ℕ → ℝ) :
    curve n t (fun i => curve i (1/2) a) = curve n (t/2) a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [curve, curve]
    simp only [curve, mix]
    rw [linear n t _ _ (fun i => curve i (1/2) a)
      (fun i => curve i (1/2) (fun j => a (j+1))), ih, ih]
    ring

private theorem right_id (n : ℕ) (t : ℝ) (a : ℕ → ℝ) :
    curve n t (fun i => curve (n-i) (1/2) (fun j => a (i+j))) =
      curve n ((1+t)/2) a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    let f := fun i : ℕ => curve (n-i) (1/2) (fun j => a (i+j))
    let g := fun i : ℕ => curve (n-i) (1/2) (fun j => a (i+j+1))
    have ef : curve n t f = curve n ((1+t)/2) a := ih a
    have eg : curve n t g = curve n ((1+t)/2) (fun j => a (j+1)) := ih (fun j => a (j+1))
    have p : curve n t (fun i => curve (n+1-i) (1/2) (fun j => a (i+j))) =
        curve n t (fun i => (1-1/2)*f i + (1/2)*g i) := by
      have eq : ∀ i ≤ n, curve (n+1-i) (1/2) (fun j => a (i+j)) =
          (1-1/2)*f i + (1/2)*g i := by
        intro i hi
        rw [show n+1-i = n-i+1 by omega, curve]
        simp only [f, g, mix, Nat.add_assoc]
      rw [binomial, binomial]
      exact sum_congr rfl fun i hi => congrArg _ (eq i (Nat.le_of_lt_succ (mem_range.mp hi)))
    have q : (fun i : ℕ => curve (n+1-(i+1)) (1/2) (fun j => a (i+1+j))) = g := by
      funext i
      simp only [g, Nat.succ_sub_succ_eq_sub, Nat.add_right_comm i 1]
    rw [curve, p, q, linear, ef, eg, curve]
    unfold mix
    ring

theorem lower_bound (n : ℕ) {t : ℝ} (ht : UnitPt t) (a : ℕ → ℤ) :
    evalI n (t/2) a ≤ evalI n t (lower a) := by
  unfold evalI
  rw [← left_id]
  apply mono ht
  intro i _
  simpa [lower] using half_le a i 0

theorem upper_bound (n : ℕ) {t : ℝ} (ht : UnitPt t) (a : ℕ → ℤ) :
    evalI n ((1+t)/2) a ≤ evalI n t (upper n a) := by
  unfold evalI
  rw [← right_id]
  exact mono ht fun i _ => half_le a (n-i) i

#print axioms binomial
#print axioms lower_bound
#print axioms upper_bound
end Unified.Theory06
