import Cached10
noncomputable section
namespace Old104Semantic
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed CertOrdinary
open Unified.Local19
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048

/-- Literally old Cardinal.series with the reverse loop counter. -/
def oldSeries (z : Interval) : ℕ → Interval
  | 0 => one
  | k+1 =>
    let j : ℤ := 52-k
    add one (divInt (mul z (oldSeries z k)) (2*j*(2*j-1)))

theorem series_eq (u : Interval) (n i : ℕ) (h : n+i=52) :
    oldSeries (neg (mul u u)) n = cosH u n i := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [oldSeries, cosH]
    rw [ih (i+1) (by omega)]
    have e : (52:ℤ)-k = i+1 := by omega
    rw [e]
    unfold divisor
    ring_nf

theorem interval_mul_comm (a b : Interval) : mul a b = mul b a := by
  cases a with
  | mk al ah =>
    cases b with
    | mk bl bh =>
      unfold mul
      simp only
      congr 1 <;>
        simp only [mul_comm bl al,mul_comm bh al,mul_comm bl ah,mul_comm bh ah] <;>
        congr 1 <;> ac_rfl

/-- The old exact angle is computed with the same literal pi interval. -/
def oldAngle (n i : ℕ) : Interval :=
  divInt (mul Guard10.pi224 (point (2*i+1))) (2*n)

theorem angle_eq {n : ℕ} (i : Fin n) : oldAngle n i = CertRoot.theta i := by
  unfold oldAngle CertRoot.theta CertRoot.timesNat
  rw [Guard10.pi_exact,interval_mul_comm]
  push_cast
  rfl

/-- Literal old Cardinal.node, with exact one-unit Taylor widening. -/
def oldNode (n i : ℕ) : Interval :=
  let x := oldAngle n i
  divInt (add one (neg (add (oldSeries (neg (mul x x)) 52) ⟨-1,1⟩))) 2

theorem widen_eq (a : Interval) : add a ⟨-1,1⟩ = widen a := by
  cases a with
  | mk lo hi => unfold add widen; congr 1

theorem node_inside {n : ℕ} (i : Fin n) :
    inside (oldNode n i) ((1-Real.cos (angle n i))/2) := by
  have ha : |angle n i| ≤ 4 := by
    rw [abs_of_nonneg (angle_mem i).1]
    exact (angle_mem i).2.trans Real.pi_lt_four.le
  have hc := literal_cosine (CertRoot.theta_mem i) ha
  unfold oldNode
  rw [angle_eq i]
  dsimp only
  rw [series_eq _ 52 0 (by decide),widen_eq]
  have hp := divInt_mem (add_mem one_mem (neg_mem hc)) (by decide : (0:ℤ)<2)
  push_cast at hp
  simpa [sub_eq_add_neg] using hp

#print axioms series_eq
#print axioms interval_mul_comm
#print axioms angle_eq
#print axioms node_inside
end Old104Semantic