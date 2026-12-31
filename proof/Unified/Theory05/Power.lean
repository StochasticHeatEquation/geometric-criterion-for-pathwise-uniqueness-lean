import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Theory05

noncomputable def exponent (j : ℕ) : ℝ := ((1000+j : ℕ) : ℝ) / j

theorem exponent_ge {j : ℕ} (hj : 0 < j) : 1 ≤ exponent j := by
  unfold exponent
  rw [le_div_iff₀ (by positivity : (0:ℝ) < j), one_mul]
  exact_mod_cast (show j ≤ 1000+j by omega)

def meets (j i p : ℕ) : Prop :=
  i^(1000+j) * 2^(28*j) ≤ p^j * 8192^(1000+j)

theorem knot_bound {j i p : ℕ} (hj : 0 < j) (h : meets j i p) :
    ((i:ℝ)/8192) ^ exponent j ≤ (p:ℝ) / 2^28 := by
  apply le_of_pow_le_pow_left₀ hj.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), exponent,
    div_mul_cancel₀ _ (by positivity : (j:ℝ) ≠ 0), Real.rpow_natCast,
    div_pow, div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  unfold meets at h
  exact_mod_cast h

def blend (f : ℕ → ℕ) (i r : ℕ) : ℕ :=
  (131072-r)*f i + r*f (min (i+1) 8192)

theorem blend_bound {j i r : ℕ} (hj : 0 < j) (hi : i ≤ 8192)
    (hr : r < 131072) (he : i = 8192 → r = 0)
    {f : ℕ → ℕ} (hf : ∀ k ≤ 8192, meets j k (f k)) :
    (((131072:ℝ)*i+r) / 2^30) ^ exponent j ≤ (blend f i r : ℝ) / 2^45 := by
  let k := min (i+1) 8192
  let a := (131072-(r:ℝ))/131072
  let b := (r:ℝ)/131072
  have hr' : (r:ℝ) ≤ 131072 := by exact_mod_cast hr.le
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr') (by norm_num)
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a+b=1 := by unfold a b; ring
  have hid : ((131072:ℝ)*i+r) / 2^30 = a*((i:ℝ)/8192)+b*((k:ℝ)/8192) := by
    unfold a b
    rcases hi.eq_or_lt with h|h
    · rw [he h]
      push_cast
      ring
    · rw [show k = i+1 from min_eq_left h]
      push_cast
      ring
  have hc := (convexOn_rpow (exponent_ge hj)).2
    (show (i:ℝ)/8192 ∈ Set.Ici (0:ℝ) from show 0 ≤ (i:ℝ)/8192 by positivity)
    (show (k:ℝ)/8192 ∈ Set.Ici (0:ℝ) from show 0 ≤ (k:ℝ)/8192 by positivity) ha hb hab
  simp only [smul_eq_mul] at hc
  rw [hid]
  refine hc.trans ((add_le_add (mul_le_mul_of_nonneg_left (knot_bound hj (hf i hi)) ha)
    (mul_le_mul_of_nonneg_left (knot_bound hj (hf k (min_le_right _ _))) hb)).trans_eq ?_)
  unfold blend a b k
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr.le, Nat.cast_mul]
  norm_num
  ring

def rounded (b v : ℕ) := (v*2^30+2^b-1)/2^b
def weight (f : ℕ → ℕ) (b v : ℕ) : ℕ :=
  blend f (rounded b v / 131072) (rounded b v % 131072)

theorem weight_bound {j b v : ℕ} (hj : 0 < j) (hv : v ≤ 2^b)
    {f : ℕ → ℕ} (hf : ∀ k ≤ 8192, meets j k (f k)) :
    ((v:ℝ)/2^b) ^ exponent j ≤ (weight f b v : ℝ) / 2^45 := by
  let u := rounded b v
  have hpos : 0 < 2^b := by positivity
  have hu : u ≤ 1073741824 := by
    unfold u rounded
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hpos]
    omega
  have hu' : v*2^30 ≤ u*2^b := by
    have h := Nat.mod_lt (v*2^30+2^b-1) hpos
    have h' := Nat.mod_add_div (v*2^30+2^b-1) (2^b)
    unfold u rounded
    rw [Nat.mul_comm _ (2^b)]
    omega
  have hv' : (v:ℝ)/2^b ≤ (u:ℝ)/2^30 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hu'
  have he : (u:ℝ) = 131072*((u/131072:ℕ):ℝ)+((u%131072:ℕ):ℝ) := by
    exact_mod_cast (Nat.div_add_mod u 131072).symm
  refine (Real.rpow_le_rpow (by positivity) hv' (zero_le_one.trans (exponent_ge hj))).trans ?_
  rw [he]
  exact blend_bound hj (by omega) (Nat.mod_lt u (by decide : 0 < 131072)) (by omega) hf

#print axioms knot_bound
#print axioms weight_bound
end Theory05
