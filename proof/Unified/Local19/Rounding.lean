import Unified.Local19.Linked

/-! The two matrix products of cert-tests, 25b7dffd. The first product
rounds out to 224 bits, the second keeps its 448-bit scale. -/

noncomputable section
open Finset

namespace Unified.Local19

set_option exponentiation.threshold 512
set_option maxRecDepth 2048

structure Grid where
  lo : ℤ
  hi : ℤ

def Grid.contains (u : Grid) (x : ℝ) : Prop :=
  (u.lo : ℝ) ≤ 2 ^ 224 * x ∧ 2 ^ 224 * x ≤ (u.hi : ℝ)

def Grid.limits (u : Grid) (e A : ℤ) : Prop :=
  u.hi - u.lo ≤ e ∧ |u.lo| ≤ A ∧ |u.hi| ≤ A

theorem Grid.estimates {u : Grid} {x : ℝ} {e A : ℤ} (hx : u.contains x)
    (hu : u.limits e A) :
    |2 ^ 224 * x - u.lo| ≤ (e : ℝ) ∧ |2 ^ 224 * x| ≤ (A : ℝ) ∧
    |(u.lo : ℝ)| ≤ (A : ℝ) := by
  obtain ⟨hl, hr⟩ := hx
  obtain ⟨hw, ha, hb⟩ := hu
  have hw' : (u.hi : ℝ) - u.lo ≤ e := by exact_mod_cast hw
  have ha' : |(u.lo : ℝ)| ≤ A := by exact_mod_cast ha
  have hb' : |(u.hi : ℝ)| ≤ A := by exact_mod_cast hb
  exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith,
    abs_le.mpr ⟨(abs_le.mp ha').1.trans hl, hr.trans (abs_le.mp hb').2⟩, ha'⟩

/-- Lower endpoints are the centers, including for negative entries. -/
theorem Grid.product {u v : Grid} {x y : ℝ} {e f A B : ℤ} (hx : u.contains x)
    (hy : v.contains y) (hu : u.limits e A) (hv : v.limits f B) :
    |2 ^ 448 * (x * y) - ((u.lo * v.lo : ℤ) : ℝ)| ≤ ((e * B + A * f : ℤ) : ℝ) := by
  obtain ⟨hdx, _, ha⟩ := estimates hx hu
  obtain ⟨hdy, hb, _⟩ := estimates hy hv
  push_cast
  rw [show (2 : ℝ) ^ 448 = 2 ^ 224 * 2 ^ 224 by rw [← pow_add]]
  rw [show (2 : ℝ) ^ 224 * 2 ^ 224 * (x * y) - u.lo * (v.lo : ℝ) =
    (2 ^ 224 * x - u.lo) * (2 ^ 224 * y) + (u.lo : ℝ) * (2 ^ 224 * y - v.lo) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (u.lo : ℝ)]
  exact add_le_add (mul_le_mul hdx hb (abs_nonneg _) ((abs_nonneg _).trans hdx))
    (mul_le_mul ha hdy (abs_nonneg _) ((abs_nonneg _).trans ha))

variable {ι : Type} [Fintype ι]

def center (u v : ι → Grid) : ℤ := ∑ i, (u i).lo * (v i).lo

def charge (n : ℕ) (e f A B : ℤ) : ℤ := n * (e * B + A * f)

def encloses448 (z err : ℤ) (q : ℝ) : Prop := |2 ^ 448 * q - z| ≤ (err : ℝ)

theorem dot_enclosure {u v : ι → Grid} {x y : ι → ℝ} {e f A B : ℤ}
    (hx : ∀ i, (u i).contains (x i)) (hy : ∀ i, (v i).contains (y i))
    (hu : ∀ i, (u i).limits e A) (hv : ∀ i, (v i).limits f B) :
    encloses448 (center u v) (charge (Fintype.card ι) e f A B) (∑ i, x i * y i) := by
  unfold encloses448 center charge
  rw [mul_sum, Int.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ =>
    Grid.product (hx i) (hy i) (hu i) (hv i))).trans_eq ?_)
  simp [nsmul_eq_mul, mul_add]

def outward (z err : ℤ) : Grid :=
  ⟨(z - err) / 2 ^ 224, -((-(z + err)) / 2 ^ 224)⟩

theorem round_outward {z err : ℤ} {q : ℝ} (h : encloses448 z err q) :
    (outward z err).contains q := by
  have hl : (outward z err).lo * 2 ^ 224 ≤ z - err :=
    Int.ediv_mul_le _ (by norm_num : (2 : ℤ) ^ 224 ≠ 0)
  have hh : z + err ≤ (outward z err).hi * 2 ^ 224 := by
    change z + err ≤ -((-(z + err)) / 2 ^ 224) * 2 ^ 224
    rw [neg_mul]
    exact le_neg.mpr (Int.ediv_mul_le _ (by norm_num : (2 : ℤ) ^ 224 ≠ 0))
  have hl' : ((outward z err).lo : ℝ) * 2 ^ 224 ≤ (z : ℝ) - err := by exact_mod_cast hl
  have hh' : (z : ℝ) + err ≤ ((outward z err).hi : ℝ) * 2 ^ 224 := by exact_mod_cast hh
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have he : 2 ^ 224 * q * (2 : ℝ) ^ 224 = 2 ^ 448 * q := by
    rw [mul_right_comm, ← pow_add]
  have hp : 0 < (2 : ℝ) ^ 224 := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [he]
    exact hl'.trans (by linarith)
  · apply le_of_mul_le_mul_right _ hp
    rw [he]
    exact le_trans (by linarith) hh'

private theorem guard_cast {z err t d : ℤ} (hg : |z - d*t| + err < d) :
    |(z : ℝ) - (d : ℝ) * (t : ℝ)| + (err : ℝ) < (d : ℝ) := by
  exact_mod_cast hg

private theorem guard_divide {z err t d b q : ℝ}
    (hd : 0 < d) (hb : 0 < b) (h : |d * b * q - z| ≤ err)
    (hg : |z - d * t| + err < d) : |q - t / b| < 1 / b := by
  have hp := mul_pos hd hb
  have hu := (abs_sub_le (d*b*q) z (d*t)).trans_lt
    ((add_le_add h le_rfl).trans_lt (by rw [add_comm]; exact hg))
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub,
    show d*b * (t/b) = d*t by field_simp,
    show d*b * (1/b) = d by field_simp]
  exact hu

private theorem guard_units {z err t : ℤ} {q : ℝ} (n k : ℕ)
    (h : |(2:ℝ) ^ (n+k) * q - (z:ℝ)| ≤ (err:ℝ))
    (hg : |z - 2 ^ n * t| + err < 2 ^ n) :
    |q - (t : ℝ) / 2 ^ k| < 1 / 2 ^ k := by
  have hg' := guard_cast hg
  push_cast at hg'
  rw [pow_add] at h
  exact guard_divide (by positivity) (by positivity) h hg'

theorem table_guard {z err t : ℤ} {q : ℝ} (h : encloses448 z err q)
    (hg : |z - 2 ^ 398 * t| + err < 2 ^ 398) :
    |q - (t : ℝ) / 2 ^ 50| < 1 / 2 ^ 50 :=
  guard_units (q := q) (z := z) (err := err) (t := t) 398 50 h hg

theorem table_nodal {z err t : ℤ} {q y : ℝ} (h : encloses448 z err q)
    (hg : |z - 2 ^ 398 * t| + err < 2 ^ 398) (hy : |y - q| ≤ 1 / 10 ^ 15) :
    |y - (t : ℝ) / 2 ^ 50| ≤ 2 / 10 ^ 15 :=
  (abs_sub_le _ q _).trans ((add_le_add hy (table_guard h hg).le).trans (by norm_num))

end Unified.Local19
