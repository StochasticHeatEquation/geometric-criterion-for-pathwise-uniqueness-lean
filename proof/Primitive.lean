import Entry
import Unified.Theory04.Orthogonal
open Real Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed CertOps
noncomputable section
namespace CertRoot
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def timesNat (u : Interval) (i : ℕ) := mul (point i) u

theorem timesNat_mem {u : Interval} {x : ℝ} (hu : inside u x) (i : ℕ) :
    inside (timesNat u i) ((i:ℝ)*x) := by
  simpa only [timesNat,Int.cast_natCast] using mul_mem (point_mem i) hu

def P (u : Interval) : ℕ → Interval
  | 0 => one
  | 1 => u
  | n+2 => divInt (sub (mul (timesNat u (2*n+3)) (P u (n+1)))
      (timesNat (P u n) (n+1))) ((n:ℤ)+2)

theorem rec_eval (x : ℝ) (n : ℕ) :
    (rodrigues (n+2)).eval x =
      ((2*(n:ℝ)+3)*x*(rodrigues (n+1)).eval x - (n+1:ℝ)*(rodrigues n).eval x)/(n+2:ℝ) := by
  have h := congrArg (Polynomial.eval x) (Unified.Theory04.three n)
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_sub] at h
  apply (eq_div_iff (by positivity : (n:ℝ)+2 ≠ 0)).mpr
  rw [mul_comm,mul_assoc (2*(n:ℝ)+3)]
  exact h

theorem P_mem {u : Interval} {x : ℝ} (hu : inside u x) (n : ℕ) :
    inside (P u n) ((rodrigues n).eval x) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [P,rodrigues] using one_mem
  | one =>
    have he : (rodrigues 1).eval x = x := by
      norm_num [rodrigues,Polynomial.derivative_sub,Polynomial.derivative_pow]
      <;> ring
    rw [he]; exact hu
  | more n ih ih' =>
    have h := divInt_mem (sub_mem (mul_mem (timesNat_mem hu (2*n+3)) ih')
      (timesNat_mem ih (n+1))) (by positivity : (0:ℤ) < n+2)
    push_cast at h
    rw [rec_eval]
    exact h

def wd (u : Interval) := timesNat (mul (P u 18) (P u 18)) 361
def weight (u : Interval) := divide (timesNat (sub one (mul u u)) 2) (wd u)

theorem weight_mem {u : Interval} {x : ℝ} (hu : inside u x) (h : 0 < (wd u).lo) :
    inside (weight u) (legendreWeight x) := by
  have ht := P_mem hu 18
  have he := divide_mem (timesNat_mem (sub_mem one_mem (mul_mem hu hu)) 2)
    (timesNat_mem (mul_mem ht ht) 361) h
  push_cast at he
  unfold legendreWeight
  rw [show (19*(rodrigues 18).eval x)^2 = 361*((rodrigues 18).eval x*(rodrigues 18).eval x) by ring,
    pow_two]
  exact he

def theta {n : ℕ} (j : Fin n) := divInt (timesNat piGrid (2*j.val+1)) (2*(n:ℤ))

theorem theta_mem {n : ℕ} (j : Fin n) : inside (theta j) (angle n j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have h := divInt_mem (timesNat_mem piGrid_mem (2*j.val+1)) (by positivity : (0:ℤ)<2*n)
  push_cast at h
  exact h

def panelPoint {l h : ℝ} (a : Encl l) (b : Encl h) {n : ℕ} (j : Fin n) :
    Encl (node l h n j) := by
  have ha : |angle n j| ≤ 4 := by
    rw [abs_of_nonneg (angle_mem j).1]
    exact (angle_mem j).2.trans Real.pi_lt_four.le
  have hc := CertOrdinary.literal_cosine (theta_mem j) ha
  have he := divInt_mem (mul_mem (sub_mem b.mem a.mem) (sub_mem one_mem hc))
    (by decide : (0:ℤ) < 2)
  push_cast at he
  exact ⟨_,add_mem a.mem he⟩

def panel (X : Panel) (a : Encl X.lo) (b : Encl X.hi) (j : Fin X.n) :
    Encl (X.point j) := panelPoint a b j

#print axioms P_mem
#print axioms weight_mem
#print axioms panel
end CertRoot
