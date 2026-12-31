import Unified.Theory03.Enclosure
import Unified.Theory03.Logs

namespace Unified.Theory03.Fixed
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def Holds (a : I) (x : ℝ) := (a.lo : ℝ) ≤ x * S ∧ x * S ≤ (a.hi : ℝ)

theorem scale_pos : (0:ℝ) < S := by norm_num [S]

theorem of_point (k : ℤ) : Holds (point k) (k:ℝ) := by simp [Holds, point]

theorem of_add {a b : I} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (add a b) (x+y) := by
  simp only [Holds, add, Int.cast_add, add_mul]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem of_neg {a : I} {x : ℝ} (ha : Holds a x) : Holds (neg a) (-x) := by
  simp only [Holds, neg, Int.cast_neg, neg_mul]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

theorem quotient {k n : ℤ} (hk : (0:ℝ) < k) :
    ((n/k : ℤ):ℝ) * k ≤ (n:ℝ) ∧ (n:ℝ) ≤ (up n k : ℝ) * k := by
  have h : k ≠ 0 := ne_of_gt (by exact_mod_cast hk : (0:ℤ) < k)
  constructor
  · exact_mod_cast Int.ediv_mul_le n h
  · have h' : (((-n)/k : ℤ):ℝ) * k ≤ ((-n:ℤ):ℝ) := by
      exact_mod_cast Int.ediv_mul_le (-n) h
    unfold up
    push_cast at h' ⊢
    linarith

theorem of_divInt {a : I} {x : ℝ} (ha : Holds a x) {k : ℤ} (hk : (0:ℝ) < k) :
    Holds (divInt a k) (x/k) := by
  simp only [Holds, divInt, div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ hk).mpr ((quotient hk).1.trans ha.1),
    (div_le_iff₀ hk).mpr (ha.2.trans (quotient hk).2)⟩

private theorem segment {l r t z p q : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (a : p ≤ l*z ∧ l*z ≤ q) (b : p ≤ r*z ∧ r*z ≤ q) :
    p ≤ t*z ∧ t*z ≤ q := by
  rcases le_total 0 z with h|h
  · exact ⟨a.1.trans (mul_le_mul_of_nonneg_right hl h),
      (mul_le_mul_of_nonneg_right hr h).trans b.2⟩
  · exact ⟨b.1.trans (mul_le_mul_of_nonpos_right hr h),
      (mul_le_mul_of_nonpos_right hl h).trans a.2⟩

theorem of_mul {a b : I} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (mul a b) (x*y) := by
  let l := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let r := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have corner (i j : ℤ) (hi : i = a.lo ∨ i = a.hi) (hj : j = b.lo ∨ j = b.hi) :
      (l:ℝ) ≤ (j:ℝ)*i ∧ (j:ℝ)*i ≤ (r:ℝ) := by
    rw [mul_comm]
    suffices l ≤ i*j ∧ i*j ≤ r by exact_mod_cast this
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [l,r,min_le_iff,le_max_iff]
  have edge (i : ℤ) (hi : i = a.lo ∨ i = a.hi) :
      (l:ℝ) ≤ (i:ℝ)*(y*S) ∧ (i:ℝ)*(y*S) ≤ (r:ℝ) := by
    rw [mul_comm]
    exact segment hb.1 hb.2 (corner i _ hi (.inl rfl)) (corner i _ hi (.inr rfl))
  have h := segment ha.1 ha.2 (edge _ (.inl rfl)) (edge _ (.inr rfl))
  rw [show x*S*(y*S) = x*y*S*S by ring] at h
  exact ⟨le_of_mul_le_mul_right ((quotient (n := l) scale_pos).1.trans h.1) scale_pos,
    le_of_mul_le_mul_right (h.2.trans (quotient (n := r) scale_pos).2) scale_pos⟩

theorem of_inv {a : I} {x : ℝ} (ha : Holds a x) (hp : (0:ℝ) < a.lo) :
    Holds (inv a) x⁻¹ := by
  have hx := lt_of_lt_of_le hp ha.1
  have ht := hx.trans_le ha.2
  have hs := scale_pos
  have h₁ := (quotient (n := S*S) ht).1
  have h₂ := (quotient (n := S*S) hp).2
  rw [Int.cast_mul] at h₁ h₂
  have eq : x⁻¹ * S = (S:ℝ)*S/(x*S) := by
    have xx : 0 < x := pos_of_mul_pos_left hx hs.le
    field_simp
  unfold Holds
  rw [eq]
  exact ⟨((le_div_iff₀ ht).mpr h₁).trans
      (div_le_div_of_nonneg_left (by positivity) hx ha.2),
    (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ (S:ℝ)*S) hp ha.1).trans
      ((div_le_iff₀ hp).mpr h₂)⟩

#print axioms scale_pos
#print axioms of_point
#print axioms of_add
#print axioms of_neg
#print axioms quotient
#print axioms of_divInt
#print axioms segment
#print axioms of_mul
#print axioms of_inv
end
end Unified.Theory03.Fixed
