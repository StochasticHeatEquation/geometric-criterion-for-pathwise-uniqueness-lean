import ActualSign
noncomputable section
namespace CertLiteral
open CertSign CertBoxes Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
def polyB (a : ℕ → ℝ) (v : ℝ) := ∑ i ∈ range 19, a i * basis 18 i v

theorem smoothB (a : ℕ → ℝ) : ContDiff ℝ 1 (polyB a) := by
  unfold polyB basis
  fun_prop

theorem cut_powB (n : ℕ) (t : ℝ) : (n:ℝ)*t^(n-1)*t = n*t^n := by
  cases n with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ,mul_assoc]

theorem weightedB (i : ℕ) (hi : i ≤ 18) (v : ℝ) :
    v*(1-v)*deriv (basis 18 i) v = ((i:ℝ)-18*v)*basis 18 i v := by
  have h := (((hasDerivAt_id' v).fun_pow i).const_mul ((18:ℕ).choose i:ℝ)).mul
    (((hasDerivAt_id' v).const_sub 1).fun_pow (18-i))
  have hh : HasDerivAt (basis 18 i) _ v := h
  rw [hh.deriv]
  unfold basis
  have hc : ((18-i:ℕ):ℝ) = 18-i := by rw [Nat.cast_sub hi]; norm_num
  linear_combination
    ((18:ℕ).choose i:ℝ)*(1-v)*(1-v)^(18-i)*cut_powB i v -
    ((18:ℕ).choose i:ℝ)*v*v^i*cut_powB (18-i) (1-v) -
    ((18:ℕ).choose i:ℝ)*v*v^i*(1-v)^(18-i)*hc

theorem D_polyB (a : ℕ → ℝ) (v : ℝ) :
    D (polyB a) v = ∑ i ∈ range 19, a i*((i:ℝ)-24*v)*basis 18 i v := by
  have h : HasDerivAt (polyB a) (∑ i ∈ range 19, a i * deriv (basis 18 i) v) v := by
    apply HasDerivAt.fun_sum
    intro i _
    have he : DifferentiableAt ℝ (basis 18 i) v := by unfold basis; fun_prop
    exact he.hasDerivAt.const_mul (a i)
  unfold D
  rw [h.deriv]
  unfold polyB
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  linear_combination a i * weightedB i (Nat.le_of_lt_succ (mem_range.mp hi)) v

theorem elevateLB (i : ℕ) (hi : i ≤ 18) (v : ℝ) :
    (19-(i:ℝ))*basis 19 i v = 19*(1-v)*basis 18 i v := by
  have h : (19-(i:ℝ)) * ((19:ℕ).choose i:ℝ) = 19*((18:ℕ).choose i:ℝ) := by
    interval_cases i <;> norm_num [Nat.choose]
  unfold basis
  rw [show 19-i = 18-i+1 by omega,pow_succ]
  linear_combination v^i*(1-v)^(18-i)*(1-v)*h

theorem elevateRB (i : ℕ) (hi : i ≤ 18) (v : ℝ) :
    ((i:ℝ)+1)*basis 19 (i+1) v = 19*v*basis 18 i v := by
  have h : ((i:ℝ)+1) * ((19:ℕ).choose (i+1):ℝ) = 19*((18:ℕ).choose i:ℝ) := by
    interval_cases i <;> norm_num [Nat.choose]
  unfold basis
  rw [show 19-(i+1) = 18-i by omega,pow_succ]
  linear_combination v^(i+1)*(1-v)^(18-i)*h

def coefB (a : ℕ → ℝ) (A B : ℝ) (i : ℕ) :=
  (19-(i:ℝ))*(A-B*i)*a i + i*(A+B*(25-i))*a (i-1)

theorem elevateB (a : ℕ → ℝ) (A B v : ℝ) :
    (∑ i ∈ range 20, coefB a A B i * basis 19 i v) =
      19*(A*polyB a v-B*D (polyB a) v) := by
  let f := fun i : ℕ => (19-(i:ℝ))*(A-B*i)*a i * basis 19 i v
  let g := fun i : ℕ => (i:ℝ)*(A+B*(25-i))*a (i-1)*basis 19 i v
  have h : (∑ i ∈ range 20, coefB a A B i * basis 19 i v) =
      (∑ i ∈ range 19, f i) + ∑ i ∈ range 19, g (i+1) := by
    simp only [coefB,add_mul,sum_add_distrib]
    change (∑ i ∈ range 20, f i) + (∑ i ∈ range 20, g i) = _
    rw [show 20 = 19+1 by rfl,sum_range_succ f,sum_range_succ' g,
      show f 19 = 0 by norm_num [f],show g 0 = 0 by simp [g],add_zero,add_zero]
  rw [h,← sum_add_distrib,D_polyB]
  unfold polyB
  rw [mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h' := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [f,g,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linear_combination
    (A-B*i)*a i * elevateLB i h' v + (A+B*(24-i))*a i * elevateRB i h' v


def lift17 (a : ℕ → ℝ) (A B : ℝ) (i : ℕ) := coef a A B i /18
def lift18 (a : ℕ → ℝ) (A B : ℝ) (i : ℕ) := coefB a A B i /19
def eval (a : ℕ → ℝ) (v : ℝ) := ∑ i ∈ range 20, a i * basis 19 i v
theorem l17 (a : ℕ → ℝ) (A B v : ℝ) :
    polyB (lift17 a A B) v = A*poly a v-B*D (poly a) v := by
  unfold polyB lift17
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,elevate]; ring
theorem l18 (a : ℕ → ℝ) (A B v : ℝ) :
    eval (lift18 a A B) v = A*polyB a v-B*D (polyB a) v := by
  unfold eval lift18
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,elevateB]; ring

def base (a : ℕ → ℝ) := lift18 (lift17 a 1 0) 1 0
def first (a : ℕ → ℝ) := lift18 (lift17 a 0 (-1)) 1 0
def second (a : ℕ → ℝ) := lift18 (lift17 a 0 (-1)) 0 (-1)
theorem three (a : ℕ → ℝ) :
    eval (base a) = poly a ∧ eval (first a) = D (poly a) ∧
      eval (second a) = D (D (poly a)) := by
  have h : polyB (lift17 a 0 (-1)) = D (poly a) := by funext v; simp [l17]
  refine ⟨?_,?_,?_⟩ <;> funext v <;> simp [base,first,second,l18,h,l17]

def quot (a : ℕ → ℝ) (i : ℕ) := (19-(i:ℝ))/(i+1)*a (i+1)
theorem qstep (i : ℕ) (hi : i ≤ 18) (v : ℝ) :
    v*((19-(i:ℝ))/(i+1)*basis 19 i v) = (1-v)*basis 19 (i+1) v := by
  have hp : (i:ℝ)+1 ≠ 0 := by positivity
  field_simp
  linear_combination v*elevateLB i hi v - (1-v)*elevateRB i hi v

theorem qid (a : ℕ → ℝ) (h : a 0 = 0) (v : ℝ) :
    v*eval (quot a) v = (1-v)*eval a v := by
  unfold eval
  rw [show 20=19+1 by rfl,sum_range_succ,sum_range_succ' (fun i => a i * basis 19 i v),
    h,zero_mul,add_zero,show quot a 19 = 0 by norm_num [quot],zero_mul,add_zero,
    mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  unfold quot
  linear_combination a (i+1)*qstep i (Nat.le_of_lt_succ (mem_range.mp hi)) v

theorem cont (a : ℕ → ℝ) : Continuous (eval a) := by unfold eval basis; fun_prop
#print axioms three
#print axioms qid
end CertLiteral
