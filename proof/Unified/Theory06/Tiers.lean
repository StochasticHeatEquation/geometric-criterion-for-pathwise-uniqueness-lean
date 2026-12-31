import Unified.Theory06.Packed

noncomputable section
namespace Unified.Theory06.Packed
open Finset

def factors (y : Row) := [1, y 6, 1-y 6, y 9, 1-y 9, y 1]

theorem factor_pos {y : Row} (hy : Bounds y) {v : ℝ} (hv : v ∈ factors y) :
    0 ≤ v := by
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact zero_le_one
  · exact hy.pos 6 (by decide)
  · exact sub_nonneg.mpr (hy.small 6 (by decide))
  · exact hy.pos 9 (by decide)
  · exact sub_nonneg.mpr (hy.small 9 (by decide))
  · exact hy.pos 1 (by decide)

/-- Exact tier expressions in left-minus-right form. -/
inductive Exact (y : Row) (a b c d : ℕ) : ℝ → Prop where
  | low {v} : v ∈ factors y → Exact y a b c d (a/(b:ℝ)*v - y 1*v)
  | high {v} : d ≠ 0 → v ∈ factors y → Exact y a b c d (y 1*v - c/(d:ℝ)*v)
  | secant : d ≠ 0 → Exact y a b c d
      (y 2 - ((a/(b:ℝ)+c/(d:ℝ))*y 1 - a/(b:ℝ)*(c/(d:ℝ))))

theorem Exact.nonpos {y : Row} {a b c d : ℕ} {z : ℝ} (e : Exact y a b c d z)
    (hy : Bounds y) (sq : y 2 = y 1 ^ 2) (hb : 0 < b)
    (lo : (a:ℝ) ≤ y 1*b) (hi : d = 0 ∨ y 1*d ≤ (c:ℝ)) : z ≤ 0 := by
  have left : (a:ℝ)/b ≤ y 1 := (div_le_iff₀ (show (0:ℝ) < b by exact_mod_cast hb)).mpr lo
  have right (hd : d ≠ 0) : y 1 ≤ (c:ℝ)/d :=
    (le_div_iff₀ (show (0:ℝ) < d by exact_mod_cast Nat.pos_of_ne_zero hd)).mpr
      (hi.resolve_left hd)
  cases e with
  | low hv => exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right left (factor_pos hy hv))
  | high hd hv =>
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (right hd) (factor_pos hy hv))
  | secant hd =>
    rw [sq]
    linarith only [mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr (right hd))]

/-- The base case uses cert-support. A tier row uses one positive scale. -/
inductive Source (y : Row) (a b c d w : ℕ) : Prop where
  | base : dot (support w) y ≤ 0 → Source y a b c d w
  | tier (m : Row) (scale : ℝ) : 0 < scale → Exact y a b c d (dot m y) →
      (∀ i < 19, support w i ≤ scale * m i) → Source y a b c d w

theorem Source.nonpos {y : Row} {a b c d w : ℕ} (s : Source y a b c d w)
    (hy : Bounds y) (sq : y 2 = y 1 ^ 2) (hb : 0 < b)
    (lo : (a:ℝ) ≤ y 1*b) (hi : d = 0 ∨ y 1*d ≤ (c:ℝ)) : dot (support w) y ≤ 0 := by
  cases s with
  | base h => exact h
  | tier m scale pos e le =>
    refine le_trans (b := scale * dot m y) ?_
      (mul_nonpos_of_nonneg_of_nonpos pos.le (e.nonpos hy sq hb lo hi))
    unfold dot
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le i (mem_range.mp hi)) (hy.pos i (mem_range.mp hi))

inductive Stream (y : Row) (drop : Bool) (r : ℕ) : ℕ → ℕ → Prop where
  | stop (u) : Stream y drop r u 0
  | next {u v a b c d : ℕ} (xs : List ℕ) (data : ℕ)
      (hv : 0 < v) (hb : 0 < b) (eq : a*v = u*b)
      (ord : if d = 0 then c = 0 else a*d < c*b)
      (src : ∀ w ∈ xs, Source y a b c d w)
      (test : Affine a b c d (diff drop r xs data))
      (rest : Stream y drop r c d) : Stream y drop r u v

theorem Stream.decode {y : Row} {drop : Bool} {r u v : ℕ} (s : Stream y drop r u v)
    (hy : Bounds y) (sq : y 2 = y 1 ^ 2) : Chain (expand drop (entry r)) y u v := by
  induction s with
  | stop => exact .stop _
  | next xs data hv hb eq ord src test _ ih =>
    exact .step hv hb eq ord (event xs data
      (fun lo hi w hw => (src w hw).nonpos hy sq hb lo hi) test) ih

theorem stream_bound {y : Row} {drop : Bool} {r : ℕ} (s : Stream y drop r 0 1)
    (hy : Bounds y) (sq : y 2 = y 1 ^ 2) : dot (expand drop (entry r)) y ≤ 0 :=
  allTiers hy (s.decode hy sq)

#print axioms stream_bound
end Unified.Theory06.Packed
