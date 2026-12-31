import Guard
import Cardinal
open Finset Unified.Theory06
noncomputable section
namespace CertConversion
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def step (n : ℕ) (l h : ℝ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  (((n:ℝ)+1-i)*l*a i+i*h*a (i-1))/(n+1:ℝ)

theorem left {n i : ℕ} (hi : i ≤ n) (v : ℝ) :
    basis (n+1) i v*((n:ℝ)+1-i) = (n+1:ℝ)*(1-v)*basis n i v := by
  have hh := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq n i)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ n+1),Nat.cast_succ] at hh
  unfold basis
  rw [show n+1-i = n-i+1 by omega,pow_succ]
  linear_combination -v^i*(1-v)^(n-i)*(1-v)*hh

theorem right {n i : ℕ} (hi : i ≤ n) (v : ℝ) :
    basis (n+1) (i+1) v*((i:ℝ)+1) = (n+1:ℝ)*v*basis n i v := by
  have hh := congrArg (Nat.cast (R := ℝ))
    ((Nat.choose_succ_right_eq (n+1) i).trans (Nat.choose_mul_succ_eq n i).symm)
  push_cast at hh
  unfold basis
  rw [Nat.succ_sub_succ_eq_sub,pow_succ]
  linear_combination v^(i+1)*(1-v)^(n-i)*hh

theorem step_eval (n : ℕ) (v l h : ℝ) (a : ℕ → ℝ) :
    curve (n+1) v (step n l h a) = mix v l h * curve n v a := by
  let f := fun i : ℕ => basis (n+1) i v * (((n:ℝ)+1-i)*l*a i/(n+1:ℝ))
  let g := fun i : ℕ => basis (n+1) i v * (i*h*a (i-1)/(n+1:ℝ))
  have he : curve (n+1) v (step n l h a) =
      (∑ i ∈ range (n+1), f i) + ∑ i ∈ range (n+1), g (i+1) := by
    rw [binomial]
    simp only [step,add_div,mul_add,sum_add_distrib]
    change (∑ i ∈ range (n+1+1), f i) + (∑ i ∈ range (n+1+1), g i) = _
    rw [sum_range_succ f,sum_range_succ' g,
      show f (n+1) = 0 by simp [f],show g 0 = 0 by simp [g],add_zero,add_zero]
  rw [he,← sum_add_distrib,binomial,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have ht := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [f,g,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mix]
  field_simp
  linear_combination l*a i*left ht v + h*a i*right ht v

variable {ι : Type}
def fold (f : ι → ℝ × ℝ) : ℕ → (ℕ → ℝ) → List ι → ℕ → ℝ
  | _,a,[] => a
  | n,a,j::js => fold f (n+1) (step n (f j).1 (f j).2 a) js

theorem fold_eval (f : ι → ℝ × ℝ) (v : ℝ) (js : List ι) (n : ℕ) (a : ℕ → ℝ) :
    curve (n+js.length) v (fold f n a js) =
      curve n v a * (js.map (fun j => mix v (f j).1 (f j).2)).prod := by
  induction js generalizing n a with
  | nil => simp [fold]
  | cons j js ih =>
    rw [List.length_cons,show n+(js.length+1)=n+1+js.length by omega,fold,ih,step_eval,
      List.map_cons,List.prod_cons]
    ring

variable {n : ℕ}

def other (i : Fin n) := (univ.erase i).sort (· ≤ ·)
def endpoints (t : Fin n → ℝ) (i j : Fin n) :=
  (-t j/(t i-t j),(1-t j)/(t i-t j))

def column (t : Fin n → ℝ) (i : Fin n) :=
  fold (endpoints t i) 0 (fun _ => 1) (other i)

theorem column_eval (t : Fin n → ℝ) (i : Fin n) (v : ℝ) :
    curve (n-1) v (column t i) =
    (∏ j ∈ univ.erase i, (v-t j))/(∏ j ∈ univ.erase i, (t i-t j)) := by
  have he := fold_eval (endpoints t i) v (other i) 0 (fun _ => 1)
  have hn : (other i).length = n-1 := by simp [other,card_erase_of_mem]
  rw [zero_add,hn,curve,one_mul,← List.prod_toFinset _
    (show (other i).Nodup from Finset.sort_nodup _ _)] at he
  have hu : (other i).toFinset = univ.erase i := by ext j; simp [other]
  rw [hu] at he
  unfold column
  rw [he,← prod_div_distrib]
  apply prod_congr rfl
  intro j _
  unfold mix endpoints
  dsimp only
  ring

theorem contract (t : Fin n → ℝ) (y : Fin n → ℝ) (v : ℝ) :
    curve (n-1) v (fun k => ∑ i, y i * column t i k) =
      ∑ i, y i * ((∏ j ∈ univ.erase i, (v-t j))/(∏ j ∈ univ.erase i, (t i-t j))) := by
  simp_rw [← column_eval]
  simp only [binomial,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

#print axioms step_eval
#print axioms column_eval
#print axioms contract
end CertConversion
