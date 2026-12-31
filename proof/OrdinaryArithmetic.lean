import Mathlib
import Unified.Theory07.GridPower
import Unified.Theory07.GridAtan
import Unified.Theory03.Enclosure
import Unified.Local19.Rounding

noncomputable section
open Finset Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
namespace CertOrdinary
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def cos104 (x : ℝ) : ℝ :=
  ∑ i ∈ range 53, (-1 : ℝ)^i * x^(2*i) / (Nat.factorial (2*i) : ℝ)

theorem cos104_error {x : ℝ} (hx : |x| ≤ 4) :
    |Real.cos x - cos104 x| ≤ 1 / 2^224 := by
  have hu : Real.cos x ≤ cos104 x := Real.cos_le_sum x (show Odd 53 from ⟨26,rfl⟩)
  have hd : cos104 x - x^106 / (Nat.factorial 106 : ℝ) ≤ Real.cos x := by
    by_cases hz : x = 0
    · subst x
      rw [show (0 : ℝ)^106 = 0 by norm_num, zero_div, sub_zero]
      unfold cos104
      rw [show 53 = 52 + 1 by rfl, sum_range_succ']
      simp [mul_add, pow_add]
    · have h := (Real.sum_lt_cos hz (show Even 54 from ⟨27,rfl⟩) (by decide)).le
      rw [show 54 = 53 + 1 by rfl, sum_range_succ] at h
      change cos104 x + (-1 : ℝ)^53 * x^106 / (Nat.factorial 106 : ℝ) ≤ _ at h
      rw [show (-1 : ℝ)^53 = -1 by norm_num, neg_one_mul, neg_div, ← sub_eq_add_neg] at h
      exact h
  have he : x^106 / (Nat.factorial 106 : ℝ) ≤ 1 / 2^224 := by
    have hp : x^106 ≤ (4 : ℝ)^106 :=
      (le_abs_self _).trans ((abs_pow x 106).le.trans (pow_le_pow_left₀ (abs_nonneg x) hx 106))
    exact (div_le_div_of_nonneg_right hp (by positivity : (0:ℝ) ≤ Nat.factorial 106)).trans
      (by norm_num [Nat.factorial])
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith only [hd,he]

def widen (a : Interval) : Interval := ⟨a.lo - 1, a.hi + 1⟩

theorem cos104_inside {a : Interval} {x : ℝ} (hx : |x| ≤ 4)
    (ha : inside a (cos104 x)) : inside (widen a) (Real.cos x) := by
  have he := abs_le.mp (cos104_error hx)
  unfold inside at ha ⊢
  unfold widen
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one, sub_div, add_div]
  constructor <;> linarith only [ha.1,ha.2,he.1,he.2]

def naturalPower (u : Interval) : ℕ → Interval
  | 0 => one
  | n+1 => mul (naturalPower u n) u

theorem naturalPower_mem {u : Interval} {x : ℝ} (h : inside u x) (n : ℕ) :
    inside (naturalPower u n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem
  | succ n ih => rw [pow_succ]; exact mul_mem ih h

def cosTerm (u : Interval) (i : ℕ) :=
  divInt (mul (point ((-1 : ℤ)^i)) (naturalPower u (2*i))) (Nat.factorial (2*i))

def cosPartial (u : Interval) : ℕ → Interval
  | 0 => point 0
  | n+1 => add (cosPartial u n) (cosTerm u n)

theorem cosPartial_mem {u : Interval} {x : ℝ} (h : inside u x) (n : ℕ) :
    inside (cosPartial u n)
      (∑ i ∈ range n, (-1 : ℝ)^i * x^(2*i) / (Nat.factorial (2*i) : ℝ)) := by
  induction n with
  | zero => simpa only [sum_range_zero,Int.cast_zero,cosPartial] using point_mem 0
  | succ n ih =>
    rw [sum_range_succ,cosPartial]
    refine add_mem ih ?_
    have hn : 0 < (Nat.factorial (2*n) : ℤ) := by exact_mod_cast Nat.factorial_pos (2*n)
    have ht := divInt_mem (mul_mem (point_mem ((-1 : ℤ)^n))
      (naturalPower_mem h (2*n))) hn
    simpa only [cosTerm,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] using ht

theorem cosine_grid {u : Interval} {x : ℝ} (h : inside u x) (hx : |x| ≤ 4) :
    inside (widen (cosPartial u 53)) (Real.cos x) :=
  cos104_inside hx (cosPartial_mem h 53)

theorem negative_inv {a : Interval} {x : ℝ} (ha : inside a x) (hn : a.hi < 0) :
    inside (neg (inv (neg a))) x⁻¹ := by
  have hp : 0 < (neg a).lo := neg_pos.mpr hn
  simpa only [inv_neg, neg_neg] using neg_mem (inv_mem (neg_mem ha) hp)

theorem negative_atan {a : Interval} {x : ℝ} (ha : inside a x)
    (hok : okAtan (neg a) = true) :
    inside (neg (atanGrid (neg a))) (Real.arctan x) := by
  simpa only [Real.arctan_neg, neg_neg] using neg_mem (atanGrid_mem (neg_mem ha) hok)

theorem positive_power {a b : Interval} {x y : ℝ} (ha : inside a x) (hb : inside b y)
    (hp : 0 < a.lo) : inside (Lanes.expI (mul (Lanes.logI a) b)) (x ^ y) := by
  have hx : 0 < x := (div_pos (by exact_mod_cast hp) scale_pos).trans_le (ends ha).1
  rw [Real.rpow_def_of_pos hx]
  exact Lanes.expI_mem (mul_mem (Lanes.logI_mem ha hp) hb)

theorem dot_charge {n : ℕ} (x y a b : Fin n → ℝ) {A B e f δ z : ℝ}
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ B)
    (hx : ∀ i, |x i - a i| ≤ e) (hy : ∀ i, |y i - b i| ≤ f)
    (hz : |(∑ i, a i * b i) - z| ≤ δ) :
    |(∑ i, x i * y i) - z| ≤ n * (e*B + A*f + e*f) + δ := by
  have row (i : Fin n) : |x i * y i - a i * b i| ≤ e*B + A*f + e*f := by
    rw [show x i * y i - a i * b i = (x i-a i)*b i + a i*(y i-b i) +
      (x i-a i)*(y i-b i) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul (hx i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
    · rw [abs_mul]; exact mul_le_mul (ha i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
    · rw [abs_mul]; exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
  refine (abs_sub_le _ (∑ i, a i * b i) _).trans (add_le_add ?_ hz)
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa [mul_add] using sum_le_sum (s := univ) (fun i _ => row i))

theorem dot_charge_shared {n : ℕ} (x y a b : Fin n → ℝ) {A B e f δ z : ℝ}
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |y i| ≤ B)
    (hx : ∀ i, |x i - a i| ≤ e) (hy : ∀ i, |y i - b i| ≤ f)
    (hz : |(∑ i, a i * b i) - z| ≤ δ) :
    |(∑ i, x i * y i) - z| ≤ n * (e*B + A*f) + δ := by
  have row (i : Fin n) : |x i * y i - a i * b i| ≤ e*B + A*f := by
    rw [show x i * y i - a i * b i = (x i-a i)*y i + a i*(y i-b i) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (hx i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
    · rw [abs_mul]; exact mul_le_mul (ha i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  refine (abs_sub_le _ (∑ i, a i * b i) _).trans (add_le_add ?_ hz)
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa [mul_add] using sum_le_sum (s := univ) (fun i _ => row i))

end CertOrdinary

#check CertOrdinary.cos104_error
#print axioms CertOrdinary.cos104_error

#check CertOrdinary.cos104_inside
#print axioms CertOrdinary.cos104_inside

#check CertOrdinary.naturalPower_mem
#print axioms CertOrdinary.naturalPower_mem

#check CertOrdinary.cosPartial_mem
#print axioms CertOrdinary.cosPartial_mem

#check CertOrdinary.cosine_grid
#print axioms CertOrdinary.cosine_grid

#check CertOrdinary.negative_inv
#print axioms CertOrdinary.negative_inv

#check CertOrdinary.negative_atan
#print axioms CertOrdinary.negative_atan

#check CertOrdinary.positive_power
#print axioms CertOrdinary.positive_power

#check CertOrdinary.dot_charge
#print axioms CertOrdinary.dot_charge

#check CertOrdinary.dot_charge_shared
#print axioms CertOrdinary.dot_charge_shared
