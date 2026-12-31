import L35Peak
noncomputable section
namespace Old104Geometry
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem coordinateBase {a r : ℝ} {x y : ℕ}
    (ha : (x:ℝ) = unit*a) (hr : r ≤ (y:ℝ)/unit) :
    2^38 * (errorDen:ℝ) * (19 * (1 / 2^30) * (a + 38 * (1 / 2^30) * r)) ≤
      ((19*lcm19*(2^30*x+38*y):ℕ):ℝ) := by
  refine le_trans (b := 2^38 * (errorDen:ℝ) *
    (19 * (1 / 2^30) * (a + 38 * (1 / 2^30) * ((y:ℝ)/unit)))) ?_ ?_
  · have hd := den_pos
    gcongr
  · push_cast
    rw [ha]
    apply le_of_eq
    have hb : 0 < (factor:ℝ) := by norm_num [factor]
    have hl := lcm_pos
    unfold unit errorDen
    push_cast
    field_simp
    <;> ring

private theorem coordinateMore {r : ℝ} {x : ℕ}
    (hr : r ≤ 19*(x:ℝ)/(unit*lcm19)) :
    2^38 * (errorDen:ℝ) * (6 * (1/2^30) * r) ≤ ((6*2^30*19*x:ℕ):ℝ) := by
  refine le_trans (b := 2^38 * (errorDen:ℝ) *
    (6 * (1/2^30) * (19*(x:ℝ)/(unit*lcm19)))) ?_ ?_
  · have hd := den_pos
    gcongr
  · apply le_of_eq
    have hb : 0 < (factor:ℝ) := by norm_num [factor]
    have hl := lcm_pos
    unfold unit errorDen
    push_cast
    field_simp
    <;> ring

def changes (b : Box) := CertZero.variation (CertStream.B b) (CertStream.L b)
  (CertStream.N b) (1/2^30)

theorem coordinate {b : Box} {ps : List Poly} (h : Encoded b ps)
    {i : ℕ} (hi : i < 17) :
    2^38 * (errorDen:ℝ) * changes b i ≤ (coordinateError ps i:ℝ) := by
  have hc := coordinateBase (delta h hi (k:=0) (by decide)) (jump_bound h hi)
  unfold changes CertZero.variation
  by_cases small : i < 9
  · rw [if_pos small,mul_add]
    have he : coordinateError ps i =
        19*lcm19*(2^30*changeAt ps i 0+38*jumping ps i) + 6*2^30*19*weighted ps i := by
      simp only [coordinateError,changeAt,field,jumping,deriv,weighted, if_pos small]
    rw [he,Nat.cast_add]
    exact add_le_add hc (coordinateMore (slope_bound h small))
  · rw [if_neg small,add_zero]
    have he : coordinateError ps i = 19*lcm19*(2^30*changeAt ps i 0+38*jumping ps i) := by
      simp only [coordinateError,changeAt,field,jumping,deriv,weighted, if_neg small]
    rw [he]
    exact hc

#print axioms coordinate
end Old104Geometry
end
