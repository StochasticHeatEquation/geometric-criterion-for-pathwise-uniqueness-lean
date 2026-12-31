import Unified.Theory03.Taylor

namespace Unified.Theory03.Fixed
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem squares_correct {a : I} {x : ℝ} (h : Holds a (Real.exp x))
    (hp : S ≤ a.lo) (n : ℕ) :
    Holds (squares a n) (Real.exp (x*2^n)) ∧ S ≤ (squares a n).lo := by
  induction n with
  | zero => simpa [squares] using And.intro h hp
  | succ n ih =>
    obtain ⟨hs,hl⟩ := ih
    have he : x*2^(n+1) = x*2^n + x*2^n := by ring
    rw [he,Real.exp_add,squares,square]
    refine ⟨of_mul hs hs, ?_⟩
    have hh := scaleInt.le.trans hl
    rw [mul_floor hs hs hh hh, Int.le_ediv_iff_mul_le scaleInt]
    exact mul_le_mul hl hl scaleInt.le hh

theorem reduction_bound (n : ℤ) (hn : 0 ≤ n) :
    (n:ℝ)/S/2^(halvings n) ≤ 1/4 := by
  have hn' : n.toNat < 2^(222 + halvings n) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold halvings; omega))
  have hi : (n:ℝ) < (2:ℝ)^(222 + halvings n) := by
    have hi' : (n.toNat:ℝ) < (2:ℝ)^(222 + halvings n) := by exact_mod_cast hn'
    have eq : (n.toNat:ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rwa [eq] at hi'
  rw [pow_add] at hi
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(halvings n)), div_le_iff₀ scale_pos]
  unfold S
  push_cast
  linarith

theorem positive_correct (n : ℤ) (hn : 0 ≤ n) :
    Holds (positive n) (Real.exp ((n:ℝ)/S)) ∧ S ≤ (positive n).lo := by
  let k := halvings n
  let a := divInt ⟨n,n⟩ (2^k)
  have hs : Holds ⟨n,n⟩ ((n:ℝ)/S) := by simp [Holds,div_mul_cancel₀ _ scale_pos.ne']
  have ha : Holds a ((n:ℝ)/S/2^k) := by
    simpa only [Int.cast_pow,Int.cast_ofNat] using
      of_divInt hs (k := (2:ℤ)^k) (by positivity)
  have hp : 0 ≤ a.lo := Int.ediv_nonneg hn (by positivity)
  have hx : (0:ℝ) ≤ (n:ℝ)/S/2^k :=
    div_nonneg (div_nonneg (by exact_mod_cast hn) scale_pos.le) (by positivity)
  obtain ⟨ht,hlo⟩ := reduced_exp ha hp hx (reduction_bound n hn)
  have r := squares_correct ht hlo k
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] at r
  exact r

theorem expAt_correct (n : ℤ) : Holds (expAt n) (Real.exp ((n:ℝ)/S)) := by
  unfold expAt
  split
  · rename_i hn
    obtain ⟨h,hl⟩ := positive_correct (-n) (by omega)
    have hp : (0:ℝ) < (positive (-n)).lo := by exact_mod_cast scaleInt.trans_le hl
    have t := of_mul holds_one (of_inv h hp)
    rw [Int.cast_neg, neg_div, Real.exp_neg, inv_inv, one_mul] at t
    exact t
  · rename_i hn
    exact (positive_correct n (le_of_not_gt hn)).1

theorem expGrid_correct {a : I} {x : ℝ} (h : Holds a x) :
    Holds (expGrid a) (Real.exp x) := by
  have l := (div_le_iff₀ scale_pos).mpr h.1
  have u := (le_div_iff₀ scale_pos).mpr h.2
  exact ⟨(expAt_correct a.lo).1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr l) scale_pos.le), (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr u) scale_pos.le).trans (expAt_correct a.hi).2⟩

def gridX (i : ℕ) := ((rationalArg i).1 : ℝ) / (rationalArg i).2

theorem logRead (i : ℕ) (hi : i < 26) :
    Holds (cacheLogs[i]?.getD one) (Real.log (gridX i)) := by
  obtain ⟨_,_,b,eq,hb⟩ := original_log_values i hi
  rw [eq]
  exact hb

/-- Derived composition, not a claim that the Heat table stores this power. -/
theorem cached_rpow (i : ℕ) (hi : i < 26) {q : I} {p : ℝ} (hq : Holds q p) :
    Holds (expGrid (mul (cacheLogs[i]?.getD one) q)) ((gridX i)^p) := by
  have hx : 0 < gridX i := (original_log_values i hi).1
  rw [Real.rpow_def_of_pos hx]
  exact expGrid_correct (of_mul (logRead i hi) hq)

#print axioms squares_correct
#print axioms reduction_bound
#print axioms positive_correct
#print axioms expAt_correct
#print axioms expGrid_correct
#print axioms logRead
#print axioms cached_rpow
end
end Unified.Theory03.Fixed
