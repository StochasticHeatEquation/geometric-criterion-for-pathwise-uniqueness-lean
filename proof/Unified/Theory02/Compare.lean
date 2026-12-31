import Unified.Theory02.Adjugate
noncomputable section
open Real
namespace Unified.Theory02.Source

/-- Compare at both ends so the coefficient may have either sign. -/
def below (p n d : ℤ) : Bool :=
  decide (p*d*Radical.bot ≤ n*2^224*Radical.den ∧
    p*d*(Radical.bot+1 : ℤ) ≤ n*2^224*Radical.den)

theorem below_sound {p n d : ℤ} (hd : 0 < d) (h : below p n d = true) :
    (p:ℝ)/2^224 ≤ (n:ℝ)/((d:ℝ)*√π) := by
  simp only [below, decide_eq_true_eq] at h
  have h₁ := (Int.cast_le (R := ℝ)).mpr h.1
  have h₂ := (Int.cast_le (R := ℝ)).mpr h.2
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Int.cast_add, Int.cast_one] at h₁ h₂
  have hden : 0 < (Radical.den : ℝ) := by exact_mod_cast (by decide : 0 < Radical.den)
  have hp := (div_le_iff₀ hden).mp Radical.bounds.1
  have hq := (le_div_iff₀ hden).mp Radical.bounds.2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ hden
  rw [mul_assoc (p:ℝ) _ (Radical.den:ℝ), mul_assoc (d:ℝ), ← mul_assoc (p:ℝ)]
  rcases le_total 0 ((p:ℝ)*d) with k | k
  · exact (mul_le_mul_of_nonneg_left hq k).trans h₂
  · exact (mul_le_mul_of_nonpos_left hp k).trans h₁

def height (b : Bool) : Fin 19 := if b then 6 else 5

def testCol (b : Bool) (i j p : ℤ) (h : Fin 19) : Bool :=
  if h = 0 then below p (-(left b i j*i + right b i j*j)) (100*denom b)
  else if h = 9 then below p (2*left b i j) (denom b)
  else if h = 11 then below p (2*right b i j) (denom b)
  else decide (p ≤ if h = height b then -(2^224) else 0)

def expression (b : Bool) (i j : ℤ) :=
  gramRow (height b) (matrix b) (adjA (matrix b) i j) (adjB (matrix b) i j)

theorem compare {b : Bool} {i j p : ℤ} {h : Fin 19} (ht : testCol b i j p h = true) :
    (p:ℝ)/2^224 ≤ expression b i j h := by
  have h0 : height b ≠ 0 := by cases b <;> decide
  have h9 : height b ≠ 9 := by cases b <;> decide
  have h11 : height b ≠ 11 := by cases b <;> decide
  have hd := denom_pos b
  unfold expression gramRow col
  by_cases e : h = 0
  · subst h
    simp only [testCol] at ht
    simp only [quadratic, ite_eq_right h0]
    have h' := below_sound (show 0 < 100*denom b by positivity) ht
    rw [ite_eq_right (show (9 : Fin 19) ≠ 0 by decide), ite_eq_right (show (11 : Fin 19) ≠ 0 by decide),
      ite_true, zero_add, zero_sub, sub_zero]
    rw [Int.cast_neg, neg_div] at h'
    exact h'
  by_cases f : h = 9
  · subst h
    simp [testCol] at ht
    have h' := below_sound hd ht
    simpa [h9, (adjugate b i j).1, mul_div_assoc] using h'
  by_cases g : h = 11
  · subst h
    simp [testCol] at ht
    have h' := below_sound hd ht
    simpa [h11, (adjugate b i j).2, mul_div_assoc] using h'
  simp only [testCol, ite_eq_right e, ite_eq_right f, ite_eq_right g, decide_eq_true_eq] at ht
  simp only [ite_eq_right (Ne.symm e), ite_eq_right (Ne.symm f), ite_eq_right (Ne.symm g), zero_add, sub_zero]
  rw [div_le_iff₀ (by positivity)]
  by_cases u : h = height b
  · rw [ite_eq_left u] at ht
    rw [ite_eq_left u.symm]
    have hc := (Int.cast_le (R := ℝ)).mpr ht
    simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat] at hc
    simpa only [zero_sub, neg_mul, one_mul] using hc
  · rw [ite_eq_right u] at ht
    rw [ite_eq_right (Ne.symm u)]
    simpa using (Int.cast_nonpos.mpr ht : (p:ℝ) ≤ 0)

#print axioms below_sound
#print axioms compare
end Unified.Theory02.Source
