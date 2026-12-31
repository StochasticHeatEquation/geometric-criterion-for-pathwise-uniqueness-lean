import Unified.Theory02.Grid
noncomputable section
namespace Unified.Theory02.Source.Grid

def Inside (z : I) (x : ℝ) := (z.lo:ℝ)/2^224 ≤ x ∧ x ≤ (z.hi:ℝ)/2^224

theorem inside_of_test {z : I} {n d : ℤ} (hd : 0 < d) (h : encloses z n d = true) :
    Inside z ((n:ℝ) / ((d:ℝ)*Real.sqrt Real.pi)) := by
  obtain ⟨lo, hi⟩ := by simpa only [encloses, Bool.and_eq_true] using h
  refine ⟨below_sound hd lo, ?_⟩
  have h' := below_sound hd hi
  rw [Int.cast_neg, Int.cast_neg, neg_div, neg_div, neg_le_neg_iff] at h'
  exact h'

theorem Inside.negate {z : I} {x : ℝ} (h : Inside z x) : Inside (neg z) (-x) := by
  simp only [Inside, neg, Int.cast_neg, neg_div, neg_le_neg_iff]
  exact h.symm

theorem Inside.double {z : I} {x : ℝ} (h : Inside z x) : Inside (twice z) (2*x) := by
  have he : twice z = ⟨2*z.lo,2*z.hi⟩ := by
    have hp : (0:ℤ) < S := by decide
    have hu : z.lo ≤ z.hi := by
      have hu' := (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^224)).mp (h.1.trans h.2)
      exact Int.cast_le.mp hu'
    have hv := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*S)
    unfold twice mul point
    simp only [min_eq_left hv, max_eq_right hv, min_self, max_self]
    rw [show 2*S*z.lo = 2*z.lo*S by ring, show 2*S*z.hi = 2*z.hi*S by ring]
    simp [up, ← neg_mul, Int.mul_ediv_cancel _ hp.ne']
  rw [he]
  simp only [Inside, Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by norm_num), mul_le_mul_of_nonneg_left h.2 (by norm_num)⟩

theorem Inside.point (n : ℤ) : Inside (Grid.point n) n := by
  simp only [Inside, Grid.point, S, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [mul_div_cancel_right₀ _ (by positivity)]
  exact ⟨le_rfl,le_rfl⟩

def Exact (k : Bool) (i j : ℤ) (v : Result) :=
  Inside v.a (adjA (matrix k) i j) ∧ Inside v.b (adjB (matrix k) i j) ∧
    Inside v.q ((matrix k).q (adjA (matrix k) i j) (adjB (matrix k) i j))

theorem exact_of_test {k : Bool} {i j : ℤ} {v : Result} (h : testResult k i j v = true) :
    Exact k i j v := by
  obtain ⟨⟨a,b⟩,q⟩ := by simpa only [testResult, Bool.and_eq_true] using h
  have hd := denom_pos k
  unfold Exact
  rw [quadratic, (adjugate k i j).1, (adjugate k i j).2]
  exact ⟨inside_of_test hd a, inside_of_test hd b, inside_of_test (by positivity) q⟩

theorem Exact.columns {k : Bool} {i j : ℤ} {v : Result} (h : Exact k i j v) (c : Fin 19) :
    Inside (coefficient k v c) (expression k i j c) := by
  have h0 : height k ≠ 0 := by cases k <;> decide
  have h9 : height k ≠ 9 := by cases k <;> decide
  have h11 : height k ≠ 11 := by cases k <;> decide
  by_cases e : c = 0
  · subst c
    simpa [expression, gramRow, col, coefficient, h0] using h.2.2.negate
  by_cases f : c = 9
  · subst c
    simpa [expression, gramRow, col, coefficient, h9] using h.1.double
  by_cases g : c = 11
  · subst c
    simpa [expression, gramRow, col, coefficient, h11] using h.2.1.double
  by_cases u : c = height k
  · subst c
    simpa [expression, gramRow, col, coefficient, h0,h9,h11,Ne.symm h0,Ne.symm h9,Ne.symm h11,one]
      using (Inside.point 1).negate
  · simpa [expression, gramRow, col, coefficient, e,f,g,u,Ne.symm e,Ne.symm f,Ne.symm g,Ne.symm u]
      using Inside.point 0

def values (r : Record) := eval r.useK r.pair.1 r.pair.2
def interval (r : Record) := coefficient r.useK (values r)

theorem grid_sound {r : Record} (h : checked r = true) :
    Exact r.useK r.pair.1 r.pair.2 (values r) ∧
    ∀ c, signed 320 r.packed.lowers c.val = (interval r c).lo ∧
      Inside (interval r c) (r.target c) := by
  simp only [checked, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    beq_iff_eq] at h
  have hv := exact_of_test h.1
  exact ⟨hv,fun c => ⟨h.2 c, hv.columns c⟩⟩

#print axioms grid_sound
end Unified.Theory02.Source.Grid
