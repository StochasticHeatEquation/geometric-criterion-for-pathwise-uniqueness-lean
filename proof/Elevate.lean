import Transfer
import Boxes
noncomputable section
namespace CertSign
open Finset Set CertBoxes
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def basis (n i : ℕ) (v : ℝ) := (n.choose i:ℝ)*v^i*(1-v)^(n-i)
def poly (a : ℕ → ℝ) (v : ℝ) := ∑ i ∈ range 18, a i * basis 17 i v

theorem smooth (a : ℕ → ℝ) : ContDiff ℝ 1 (poly a) := by
  unfold poly basis
  fun_prop

theorem cut_pow (n : ℕ) (t : ℝ) : (n:ℝ)*t^(n-1)*t = n*t^n := by
  cases n with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ,mul_assoc]

theorem weighted (i : ℕ) (hi : i ≤ 17) (v : ℝ) :
    v*(1-v)*deriv (basis 17 i) v = ((i:ℝ)-17*v)*basis 17 i v := by
  have h := (((hasDerivAt_id' v).fun_pow i).const_mul ((17:ℕ).choose i:ℝ)).mul
    (((hasDerivAt_id' v).const_sub 1).fun_pow (17-i))
  have hh : HasDerivAt (basis 17 i) _ v := h
  rw [hh.deriv]
  unfold basis
  have hc : ((17-i:ℕ):ℝ) = 17-i := by rw [Nat.cast_sub hi]; norm_num
  linear_combination
    ((17:ℕ).choose i:ℝ)*(1-v)*(1-v)^(17-i)*cut_pow i v -
    ((17:ℕ).choose i:ℝ)*v*v^i*cut_pow (17-i) (1-v) -
    ((17:ℕ).choose i:ℝ)*v*v^i*(1-v)^(17-i)*hc

theorem D_poly (a : ℕ → ℝ) (v : ℝ) :
    D (poly a) v = ∑ i ∈ range 18, a i*((i:ℝ)-23*v)*basis 17 i v := by
  have h : HasDerivAt (poly a) (∑ i ∈ range 18, a i * deriv (basis 17 i) v) v := by
    apply HasDerivAt.fun_sum
    intro i _
    have he : DifferentiableAt ℝ (basis 17 i) v := by unfold basis; fun_prop
    exact he.hasDerivAt.const_mul (a i)
  unfold D
  rw [h.deriv]
  unfold poly
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  linear_combination a i * weighted i (Nat.le_of_lt_succ (mem_range.mp hi)) v

theorem elevateL (i : ℕ) (hi : i ≤ 17) (v : ℝ) :
    (18-(i:ℝ))*basis 18 i v = 18*(1-v)*basis 17 i v := by
  have h : (18-(i:ℝ)) * ((18:ℕ).choose i:ℝ) = 18*((17:ℕ).choose i:ℝ) := by
    interval_cases i <;> norm_num [Nat.choose]
  unfold basis
  rw [show 18-i = 17-i+1 by omega,pow_succ]
  linear_combination v^i*(1-v)^(17-i)*(1-v)*h

theorem elevateR (i : ℕ) (hi : i ≤ 17) (v : ℝ) :
    ((i:ℝ)+1)*basis 18 (i+1) v = 18*v*basis 17 i v := by
  have h : ((i:ℝ)+1) * ((18:ℕ).choose (i+1):ℝ) = 18*((17:ℕ).choose i:ℝ) := by
    interval_cases i <;> norm_num [Nat.choose]
  unfold basis
  rw [show 18-(i+1) = 17-i by omega,pow_succ]
  linear_combination v^(i+1)*(1-v)^(17-i)*h

def coef (a : ℕ → ℝ) (A B : ℝ) (i : ℕ) :=
  (18-(i:ℝ))*(A-B*i)*a i + i*(A+B*(24-i))*a (i-1)

theorem elevate (a : ℕ → ℝ) (A B v : ℝ) :
    (∑ i ∈ range 19, coef a A B i * basis 18 i v) =
      18*(A*poly a v-B*D (poly a) v) := by
  let f := fun i : ℕ => (18-(i:ℝ))*(A-B*i)*a i * basis 18 i v
  let g := fun i : ℕ => (i:ℝ)*(A+B*(24-i))*a (i-1)*basis 18 i v
  have h : (∑ i ∈ range 19, coef a A B i * basis 18 i v) =
      (∑ i ∈ range 18, f i) + ∑ i ∈ range 18, g (i+1) := by
    simp only [coef,add_mul,sum_add_distrib]
    change (∑ i ∈ range 19, f i) + (∑ i ∈ range 19, g i) = _
    rw [show 19 = 18+1 by rfl,sum_range_succ f,sum_range_succ' g,
      show f 18 = 0 by norm_num [f],show g 0 = 0 by simp [g],add_zero,add_zero]
  rw [h,← sum_add_distrib,D_poly]
  unfold poly
  rw [mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h' := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [f,g,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linear_combination
    (A-B*i)*a i * elevateL i h' v + (A+B*(23-i))*a i * elevateR i h' v

#print axioms elevate
end CertSign
