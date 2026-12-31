import CatalogTransLog
noncomputable section
namespace L18Link19.Direct.L06PowerLite
open Joint104.Literal Joint104.Literal.Fixed Joint104.Literal.Catalogue
open Unified.Theory07
open L29Grid.OldAngleSemantic.OldCacheLift
set_option maxRecDepth 2600
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
theorem mem_eps {a : I} {x y : ℝ} (h : Mem a x)
    (d : 0 ≤ y-x ∧ y-x ≤ Grid.Series.eps) : Mem (add a ⟨0,1⟩) y := by
  have δ : Mem ⟨0,1⟩ (y-x) := by
    simpa [Mem,Grid.inside,Grid.Series.eps,lift] using d
  have g := h.add δ
  rw [show x+(y-x)=y by ring] at g
  exact g
theorem old_exp_terms {y : I} {x : ℝ} (h : Mem y x)
    (n j : ℕ) (hn : j+n=42) :
    Mem (Trans.expTerms y n) (Grid.Series.series x j n) := by
  induction n generalizing j with
  | zero =>
    rw [show Grid.Series.series x j 0 = 1 by simp [Grid.Series.series,Nat.factorial_ne_zero]]
    exact one_ok
  | succ n ih =>
    have g := one_ok.add ((h.mul (ih (j+1) (by omega))).int
      (by omega : 0 < 42-(n:ℤ)))
    have e : ((42-(n:ℤ):ℤ):ℝ) = (j:ℝ)+1 := by exact_mod_cast (show (42-(n:ℤ)) = j+1 by omega)
    rw [e] at g
    rw [Grid.Series.series_succ,Trans.expTerms]
    exact g
theorem squares_real {a : I} {x : ℝ} (h : Mem a (Real.exp x))
    (n : ℕ) : Mem (Trans.squares a n) (Real.exp (x*2^n)) := by
  induction n with
  | zero => simpa only [pow_zero,mul_one,Trans.squares] using h
  | succ n ih =>
    rw [show x*2^(n+1)=x*2^n+x*2^n by ring,Real.exp_add,Trans.squares]
    exact ih.mul ih
theorem small_positive {n : ℤ} (hn : 0 ≤ n) :
    0 ≤ (n:ℝ)/S/2^(Trans.halvings n) ∧ (n:ℝ)/S/2^(Trans.halvings n) ≤ 1/4 := by
  have hs : (0:ℝ)<S := by norm_num [S]
  have a : n.toNat < 2^(222+Trans.halvings n) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold Trans.halvings; omega))
  have hi : (n:ℝ) < 2^(222+Trans.halvings n) := by
    have t : (n.toNat:ℤ)=n := by omega
    have b : (n.toNat:ℤ)<2^(222+Trans.halvings n) := by exact_mod_cast a
    rw [t] at b
    exact_mod_cast b
  rw [pow_add] at hi
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(Trans.halvings n)),div_le_iff₀ hs]
  unfold S
  push_cast
  linarith only [hi]
theorem exp_pos_real {n : ℤ} (hn : 0 ≤ n) :
    Mem (Trans.expAt n) (Real.exp ((n:ℝ)/S)) := by
  let k := Trans.halvings n
  let z := divInt ⟨n,n⟩ (2^k)
  let t := (n:ℝ)/S/2^k
  have hz : Mem z t := by
    have h := Grid.Fixed.divInt_mem (Grid.Fixed.atPoint n) (by positivity : 0 < (2:ℤ)^k)
    push_cast at h
    exact h
  have small := small_positive hn
  have h := mem_eps (old_exp_terms hz 42 0 rfl) (Grid.Series.taylor_tail small.1 small.2)
  have g := squares_real (a:=add (Trans.expTerms z 42) ⟨0,1⟩) h k
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^Trans.halvings n ≠ 0)] at g
  rw [Trans.expAt,ite_eq_right (not_lt.mpr hn)]
  exact g
#print axioms old_exp_terms
#print axioms squares_real
#print axioms small_positive
#print axioms exp_pos_real
end L18Link19.Direct.L06PowerLite
