import WeightLog
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Unified.Theory07.Grid.Lanes
noncomputable section
namespace CertDown
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
def hiRed (wide : Bool) (n : ℕ) := if wide then redLo n + 1 else redHi n
def high (wide : Bool) (n : ℕ) := squares (unit-1) (seriesN true (hiRed wide n) 42+1) (halves n)

theorem red (wide : Bool) (n : ℕ) :
    Band (redLo n) (hiRed wide n) ((n:ℝ)/S/2^(halves n)) := by
  refine ⟨(reduced n).1,(reduced n).2.trans ?_⟩
  apply Nat.cast_le.mpr
  unfold hiRed
  split
  · unfold redLo redHi
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    have hp : 0 < 2^halves n := by positivity
    have h := Nat.div_add_mod n (2^halves n)
    have hm := Nat.mod_lt n hp
    rw [← Nat.lt_succ_iff]
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul,Nat.add_mul,one_mul,mul_comm (n / _)]
    omega
  · exact le_rfl

theorem band_exp (wide : Bool) (n : ℕ) :
    Band (eLo n) (high wide n) (Real.exp ((n:ℝ)/S)) := by
  have hs := scale_pos
  have hn : n < 2^(222+halves n) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold halves; omega))
  have hi : (n:ℝ) < 2^(222+halves n) := by exact_mod_cast hn
  rw [pow_add] at hi
  have hu : (n:ℝ)/S/2^halves n ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(halves n)),div_le_iff₀ hs]
    unfold S
    push_cast
    linarith
  have h := plus_unit (exp_poly (red wide n) 42 0 rfl) (Series.taylor_tail (by positivity) hu)
  have ht := squares_mem h (halves n)
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^halves n ≠ 0)] at ht
  exact ht


variable (wide : Bool)
def wideAt (x : ℤ) : Interval :=
  let a : Interval := ⟨eLo x.natAbs,high wide x.natAbs⟩
  if x < 0 then inv a else a

def wideI (a : Interval) : Interval := ⟨(wideAt wide a.lo).lo,(wideAt wide a.hi).hi⟩

theorem wideAt_mem (n : ℤ) : inside (wideAt wide n) (Real.exp ((n:ℝ)/S)) := by
  have h : inside ⟨eLo n.natAbs,high wide n.natAbs⟩ (Real.exp ((n.natAbs:ℝ)/S)) := by
    rw [scaled]
    simp only [Int.cast_natCast,← same]
    exact band_exp wide n.natAbs
  unfold wideAt
  dsimp only
  split
  · next hn =>
    have he : (n.natAbs:ℝ) = -(n:ℝ) := by rw [← Int.cast_natCast (R := ℝ) n.natAbs,show (n.natAbs:ℤ) = -n by omega,Int.cast_neg]
    rw [he,neg_div,Real.exp_neg] at h
    have hr := inv_mem h (by exact_mod_cast eLo_pos n.natAbs : 0 < (eLo n.natAbs:ℤ))
    rwa [inv_inv] at hr
  · next hn =>
    have he : (n.natAbs:ℝ) = (n:ℝ) := by rw [← Int.cast_natCast (R := ℝ) n.natAbs,show (n.natAbs:ℤ) = n by omega]
    rwa [he] at h

theorem wideI_mem {a : Interval} {x : ℝ} (ha : inside a x) :
    inside (wideI wide a) (Real.exp x) := by
  rw [scaled]
  exact ⟨(scaled.mp (wideAt_mem wide a.lo)).1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (ends ha).1) scale_pos.le), (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (ends ha).2) scale_pos.le).trans (scaled.mp (wideAt_mem wide a.hi)).2⟩

#print axioms wideI_mem
end CertDown
