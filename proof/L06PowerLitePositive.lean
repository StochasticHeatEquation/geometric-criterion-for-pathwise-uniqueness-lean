import L06PowerLiteHorner

noncomputable section
namespace L18Link19.Direct.L06PowerLite
open Joint104.Literal Joint104.Literal.Fixed Joint104.Literal.Catalogue
open Unified.Theory07
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
attribute [local irreducible] S Trans.expTerms Trans.squares
theorem positive_floor {n : ℤ} (hn : 0 ≤ n) : S ≤ (Trans.positive n).lo := by
  let k := Trans.halvings n
  let y := divInt ⟨n,n⟩ (2^k)
  let t := (n:ℝ)/S/2^k
  have hy : Mem y t := by
    have h := Grid.Fixed.divInt_mem (Grid.Fixed.atPoint n) (by positivity : (0:ℤ)<2^k)
    push_cast at h
    have eqS : Grid.Fixed.S = S := by delta Grid.Fixed.S S; rfl
    rw [eqS] at h
    exact h
  have hyn : 0 ≤ y.lo := by
    change 0 ≤ n / 2^k
    exact Int.ediv_nonneg hn (by positivity)
  let a := add (Trans.expTerms y 42) ⟨0,1⟩
  have small := small_positive hn
  have hsem : Mem a (Real.exp t) :=
    mem_eps (old_exp_terms hy 42 0 rfl)
      (Grid.Series.taylor_tail small.1 small.2)
  have hmin : S ≤ a.lo := by
    change S ≤ (Trans.expTerms y 42).lo + 0
    rw [add_zero]
    exact expTerms_floor hy hyn 42 le_rfl
  change S ≤ (Trans.squares a k).lo
  exact squares_floor hsem hmin k
theorem positive_mem {n : ℤ} (hn : 0 ≤ n) :
    Mem (Trans.positive n) (Real.exp ((n:ℝ)/S)) := by
  have h := exp_pos_real hn
  rw [Trans.expAt,if_neg (not_lt.mpr hn)] at h
  exact h
#print axioms positive_floor
#print axioms positive_mem
end L18Link19.Direct.L06PowerLite
