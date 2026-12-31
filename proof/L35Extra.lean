import L35Coordinate
noncomputable section
namespace Old104Geometry
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

set_option maxHeartbeats 1100000

def amount (e : ℕ → ℕ) (j : ℕ) :=
  match j with
  | 0 => 2*e 0+e 5+e 1+e 2
  | 1 => e 9+e 10+e 11+3*e 12
  | 2 => e 1+e 2
  | 3 => e 1+e 2+e 6
  | 4 => 3*e 3
  | 5 => 4*e 3+e 7
  | 6 => 3*e 12+3*e 13+e 14
  | 7 => 5*e 12+4*e 13
  | 8 => 3*e 4+e 8
  | 9 => 2*e 15+e 16
  | 10 => e 4
  | 11 => 2*e 15
  | 12 => e 3
  | 13 => e 0
  | 14 => e 0+e 4
  | _ => 0

private theorem read_map (e : ℕ → ℕ) (f : ℕ → ℤ) (j : ℕ) (hj : j < 15) :
    (([2*e 0+e 5+e 1+e 2,e 9+e 10+e 11+3*e 12,e 1+e 2,e 1+e 2+e 6,3*e 3,4*e 3+e 7,3*e 12+3*e 13+e 14,5*e 12+4*e 13,3*e 4+e 8,2*e 15+e 16,e 4,2*e 15,e 3,e 0,e 0+e 4].map f)[j]?).getD 0 = f (amount e j) := by
  interval_cases j <;> rfl

theorem extra_at (ps : List Poly) (j : ℕ) (hj : j < 15) :
    (extra ps)[j]?.getD 0 = (((amount (coordinateError ps) j + errorDen - 1)/errorDen:ℕ):ℤ) :=
  read_map (coordinateError ps) (fun n => Int.ofNat ((n+errorDen-1)/errorDen)) j hj

private theorem scalar {A : ℝ} {w : ℕ → ℝ} {e : ℕ → ℕ} (hc : ∀ i < 17, A*w i ≤ (e i:ℝ))
    (j : ℕ) (hj : j < 15) : A*CertRows.err w j ≤ (amount e j:ℝ) := by
  interval_cases j <;> simp only [CertRows.err,amount,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,one_mul]
  · linarith only [hc 0 (by decide),hc 5 (by decide),hc 1 (by decide),hc 2 (by decide)]
  · linarith only [hc 9 (by decide),hc 10 (by decide),hc 11 (by decide),hc 12 (by decide)]
  · linarith only [hc 1 (by decide),hc 2 (by decide)]
  · linarith only [hc 1 (by decide),hc 2 (by decide),hc 6 (by decide)]
  · linarith only [hc 3 (by decide)]
  · linarith only [hc 3 (by decide),hc 7 (by decide)]
  · linarith only [hc 12 (by decide),hc 13 (by decide),hc 14 (by decide)]
  · linarith only [hc 12 (by decide),hc 13 (by decide)]
  · linarith only [hc 4 (by decide),hc 8 (by decide)]
  · linarith only [hc 15 (by decide),hc 16 (by decide)]
  · linarith only [hc 4 (by decide)]
  · linarith only [hc 15 (by decide)]
  · linarith only [hc 3 (by decide)]
  · linarith only [hc 0 (by decide)]
  · linarith only [hc 0 (by decide),hc 4 (by decide)]

private theorem ceiling_bound {x : ℝ} {n d : ℕ} (hd : 0 < d)
    (h : 2^38*(d:ℝ)*x ≤ n) :
    ⌈2^38*x⌉ ≤ (((n+d-1)/d:ℕ):ℤ) := by
  rw [Int.ceil_le,Int.cast_natCast]
  suffices aux : 2^38*x*d ≤ (((n+d-1)/d:ℕ):ℝ)*d from
    le_of_mul_le_mul_right aux (by positivity)
  rw [mul_right_comm]
  refine h.trans ?_
  have hn := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((n+d-1)/d))
  rw [Nat.succ_mul] at hn
  have hx : n ≤ ((n+d-1)/d)*d := by omega
  exact_mod_cast hx

theorem extra_le {b : Box} {ps : List Poly} (h : Encoded b ps) (j : ℕ) (hj : j < 15) :
    ⌈2^38 * CertStream.allowance b j⌉ ≤ (extra ps)[j]?.getD 0 := by
  rw [extra_at ps j hj]
  exact ceiling_bound (show 0 < errorDen by decide +kernel)
    (scalar (w:=changes b) (e:=coordinateError ps) (A:=2^38*(errorDen:ℝ))
      (fun _ hi => coordinate h hi) j hj)

#print axioms scalar
#print axioms extra_at
#print axioms extra_le
end Old104Geometry
end
