import CatalogTransLogUnit

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory07.Grid (inside)
open L29Grid.OldAngleSemantic.OldCacheLift
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

theorem old_mantissa (n : ℤ) : lift (Trans.mantissa n) = Grid.Lanes.mant n := by
  unfold Trans.mantissa Grid.Lanes.mant Trans.exponent Grid.Lanes.shift
  dsimp only
  by_cases hk : 0 ≤ (n.toNat.log2:ℤ)-224
  · rw [if_pos hk,if_neg (not_lt.mpr hk)]; rfl
  · rw [if_neg hk,if_pos (lt_of_not_ge hk)]; rfl

theorem old_logAt {n : ℤ} (hn : 0 < n) :
    Mem (Trans.logAt n) (Real.log ((n:ℝ)/S)) := by
  let k := Grid.Lanes.shift n
  let x := (n:ℝ)/S
  let m := x/(2:ℝ)^k
  have hnp : 0 < n.toNat := by omega
  have he : (n.toNat:ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hi : (2:ℝ)^n.toNat.log2 ≤ n := by
    rw [← he]
    exact_mod_cast Nat.log2_self_le hnp.ne'
  have hu : (n:ℝ) < (2:ℝ)^(n.toNat.log2+1) := by
    rw [← he]
    exact_mod_cast (Nat.lt_log2_self (n := n.toNat))
  have em : m = (n:ℝ)/2^n.toNat.log2 := by
    have hs : (S:ℝ) = 2^224 := by norm_num [S]
    unfold m x k Grid.Lanes.shift
    rw [hs,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,
      show (2:ℝ)^(224:ℤ) = (2:ℝ)^(224:ℕ) by norm_num]
    field_simp
  have h1 : 1 ≤ m := by rw [em,le_div_iff₀ (by positivity),one_mul]; exact hi
  have h2 : m ≤ 2 := by rw [em,div_le_iff₀ (by positivity),mul_comm,← pow_succ]; exact hu.le
  have hm : inside (Grid.Lanes.mant n) m ∧ 0 ≤ (Grid.Lanes.mant n).lo := by
    unfold Grid.Lanes.mant
    dsimp only
    split
    · next hk =>
      have e : ((-k).toNat:ℤ) = -k := Int.toNat_of_nonneg (by unfold k; omega)
      have eq : m = ((n*2^(-k).toNat:ℤ):ℝ)/S := by
        unfold m x
        rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← zpow_natCast (2:ℝ) (-k).toNat,
          e,zpow_neg,div_eq_mul_inv _ ((2:ℝ)^k)]
        ring
      rw [eq]
      exact ⟨Grid.Fixed.atPoint _,mul_nonneg hn.le (by positivity)⟩
    · next hk =>
      have e : (k.toNat:ℤ) = k := Int.toNat_of_nonneg (by unfold k; omega)
      have h := Grid.Fixed.divInt_mem (Grid.Fixed.atPoint n) (show (0:ℤ) < 2^k.toNat by positivity)
      rw [Int.cast_pow,Int.cast_ofNat,← zpow_natCast (2:ℝ) k.toNat,e] at h
      exact ⟨h,Int.ediv_nonneg hn.le (by positivity)⟩
  have hmem : Mem (Trans.mantissa n) m := by rw [Mem,old_mantissa]; exact hm.1
  have hpos : 0 ≤ (Trans.mantissa n).lo := by
    rw [← old_mantissa] at hm
    exact hm.2
  have ht := old_logUnit (a:=point 2) (x:=2) two_ok (by decide) (by norm_num) le_rfl
  have eq : (n:ℝ)/S = m * (2:ℝ)^k := (div_mul_cancel₀ x (by positivity : (2:ℝ)^k ≠ 0)).symm
  rw [eq,Real.log_mul (by linarith) (by positivity),Real.log_zpow]
  exact (old_logUnit hmem hpos h1 h2).add ((point_ok k).mul ht)

theorem old_logGrid {a : I} {x : ℝ} (h : Mem a x) (hp : 0 < a.lo) :
    Mem (Trans.logGrid a) (Real.log x) := by
  have hl := (Grid.Fixed.ends h).1
  have hu := (Grid.Fixed.ends h).2
  have hz : 0 < (a.lo:ℝ)/S := div_pos (by exact_mod_cast hp) (by norm_num [S])
  have ho : a.lo ≤ a.hi := Grid.Fixed.ordered h
  exact ⟨(old_logAt hp).1.trans (Real.log_le_log hz hl),
    (Real.log_le_log (hz.trans_le hl) hu).trans (old_logAt (hp.trans_le ho)).2⟩

#print axioms old_mantissa
#print axioms old_logAt
#print axioms old_logGrid
end L18Link19.Direct
end
