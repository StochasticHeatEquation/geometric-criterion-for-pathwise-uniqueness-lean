import LiteralLeaf
open CertStream Unified.Local19 Finset Metric
noncomputable section
namespace CertDisc
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
def P (z d a k p α : ℂ) (F : ℕ → ℂ) : ℕ → ℂ
  | 0 => (z*a) * F 0 + (z*k*d) * F 5 + (z/2) * F 1 + (z/2) * F 2
  | 1 => (z*(17/25)*d) * F 9 + (z*(17/25)*d^2) * F 10 + (-(z*(17/25)*d)) * F 11 + (z*(17/25)*α*p) * F 12
  | 2 => (-(z^2/(2*d))) * F 1 + (-(z^2/(2*d))) * F 2
  | 3 => (-(z^2/(2*d))) * F 1 + (-(z^2/(2*d))) * F 2 + (-(z^2/2)) * F 6
  | 4 => (-(2*d*(119/100))) * F 3
  | 5 => (z*a+d*(119/100)^2) * F 3 + (z*k*d) * F 7
  | 6 => (z*(17/25)*α*p) * F 12 + (-(z*(17/25)*(α+p)*d)) * F 13 + (z*(17/25)*d^2) * F 14
  | 7 => (-(2*z*(17/25)*α*p)) * F 12 + (2*z*(17/25)*α*d) * F 13
  | 8 => (z*a-d/2) * F 4 + (z*k*d) * F 8
  | 9 => (-(z*(17/25)*p*d)) * F 15 + (z*(17/25)*d^2) * F 16
  | 10 => ((z+d)/2) * F 4
  | 11 => (z*(17/25)*α*d) * F 15
  | 12 => (z/2) * F 3
  | 13 => (-1) * F 0
  | 14 => (-1) * F 0 + (-1) * F 4
  | _ => 0


def atom (z d a k p α : ℂ) (j i : ℕ) :=
  P z d a k p α (fun u => if u = i then 1 else 0) j

theorem both (z d a k p α : ℂ)
    (hz : ‖z‖ ≤ 1.8) (hd : ‖d‖ ≤ 1.4) (hl : 0.08 ≤ ‖d‖)
    (ha : ‖a‖ ≤ 107) (hk : ‖k‖ ≤ 10) (hp : ‖p‖ ≤ 2.7) (hu : ‖α‖ ≤ 3.7)
    (j : ℕ) (hj : j < 15) :
    (∑ i : Fin 9, ‖atom z d a k p α j i‖) ≤ 250 ∧
    (∑ i : Fin 8, ‖atom z d a k p α j (9+i.val)‖) ≤ 40 := by
  have hs : ‖α+p‖ ≤ 6.4 := (norm_add_le _ _).trans (by linarith)
  have hq : ‖z+d‖ ≤ 3.2 := (norm_add_le _ _).trans (by linarith)
  have b0 : ‖(z*a : ℂ)‖ ≤ 193 := by
    refine le_trans ?_ (show (1.8*107 : ℝ) ≤ 193 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b1 : ‖(z*k*d : ℂ)‖ ≤ 26 := by
    refine le_trans ?_ (show (1.8*10*1.4 : ℝ) ≤ 26 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b2 : ‖(z/2 : ℂ)‖ ≤ 1 := by
    refine le_trans ?_ (show (1.8/2 : ℝ) ≤ 1 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b3 : ‖(z*(17/25)*d : ℂ)‖ ≤ 2 := by
    refine le_trans ?_ (show (1.8*(17/25)*1.4 : ℝ) ≤ 2 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b4 : ‖(z*(17/25)*d^2 : ℂ)‖ ≤ 3 := by
    refine le_trans ?_ (show (1.8*(17/25)*1.4^2 : ℝ) ≤ 3 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b5 : ‖(-(z*(17/25)*d) : ℂ)‖ ≤ 2 := by
    refine le_trans ?_ (show (1.8*(17/25)*1.4 : ℝ) ≤ 2 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b6 : ‖(z*(17/25)*α*p : ℂ)‖ ≤ 13 := by
    refine le_trans ?_ (show (1.8*(17/25)*3.7*2.7 : ℝ) ≤ 13 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b7 : ‖(-(z^2/(2*d)) : ℂ)‖ ≤ 21 := by
    refine le_trans ?_ (show (1.8^2/(2*0.08) : ℝ) ≤ 21 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b8 : ‖(-(z^2/2) : ℂ)‖ ≤ 2 := by
    refine le_trans ?_ (show (1.8^2/2 : ℝ) ≤ 2 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b9 : ‖(-(2*d*(119/100)) : ℂ)‖ ≤ 4 := by
    refine le_trans ?_ (show (2*1.4*(119/100) : ℝ) ≤ 4 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b10 : ‖(z*a+d*(119/100)^2 : ℂ)‖ ≤ 196 := by
    apply (norm_add_le _ _).trans
    refine le_trans ?_ (show (1.8*107+1.4*(119/100)^2 : ℝ) ≤ 196 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b11 : ‖(-(z*(17/25)*(α+p)*d) : ℂ)‖ ≤ 11 := by
    refine le_trans ?_ (show (1.8*(17/25)*6.4*1.4 : ℝ) ≤ 11 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b12 : ‖(-(2*z*(17/25)*α*p) : ℂ)‖ ≤ 25 := by
    refine le_trans ?_ (show (2*1.8*(17/25)*3.7*2.7 : ℝ) ≤ 25 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b13 : ‖(2*z*(17/25)*α*d : ℂ)‖ ≤ 13 := by
    refine le_trans ?_ (show (2*1.8*(17/25)*3.7*1.4 : ℝ) ≤ 13 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b14 : ‖(z*a-d/2 : ℂ)‖ ≤ 194 := by
    apply (norm_sub_le _ _).trans
    refine le_trans ?_ (show (1.8*107+1.4/2 : ℝ) ≤ 194 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b15 : ‖(-(z*(17/25)*p*d) : ℂ)‖ ≤ 5 := by
    refine le_trans ?_ (show (1.8*(17/25)*2.7*1.4 : ℝ) ≤ 5 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b16 : ‖((z+d)/2 : ℂ)‖ ≤ 2 := by
    refine le_trans ?_ (show (3.2/2 : ℝ) ≤ 2 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b17 : ‖(z*(17/25)*α*d : ℂ)‖ ≤ 7 := by
    refine le_trans ?_ (show (1.8*(17/25)*3.7*1.4 : ℝ) ≤ 7 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  have b18 : ‖(-1 : ℂ)‖ ≤ 1 := by
    refine le_trans ?_ (show (1 : ℝ) ≤ 1 by norm_num)
    simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(17:ℂ)‖ = 17 by norm_num,show ‖(25:ℂ)‖ = 25 by norm_num,show ‖(119:ℂ)‖ = 119 by norm_num,show ‖(100:ℂ)‖ = 100 by norm_num] <;> gcongr <;> first | norm_num | linarith
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  interval_cases j
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b0,b1,b2]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b3,b4,b5,b6]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b7]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b7,b8]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b9]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b10,b1]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b6,b11,b4]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b12,b13]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b14,b1]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b15,b4]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b16]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b17]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b2]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b18]
  · constructor <;> norm_num [atom,P,Fin.sum_univ_succ] <;> linarith only [b18]
#print axioms both
end CertDisc
