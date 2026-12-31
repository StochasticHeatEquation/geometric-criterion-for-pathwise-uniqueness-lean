import Old104ConcreteOperand
import OldAngleExtent
import L18A21Ops

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 1024

open L29Grid.OldAngleSemantic.OldCacheLift
open L29Grid.OldAngleSemantic (old_root_mem)
theorem same_series (n : ℕ) :
    series n = Trans.expTerms (divInt one 8) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [series,Trans.expTerms,ih];rfl

theorem e_ok : Mem expOne (Real.exp 1) := by
  have h : Mem (divInt one 8) (1/8) := by
    simpa only [Int.cast_ofNat] using one_ok.int (d:=8) (by decide)
  have e := old_squares (expTerms_mem h (by norm_num) (by norm_num)) 3
  rw [show (1:ℝ)/8*2^3 = 1 by norm_num] at e
  unfold expOne
  rw [same_series]
  exact e

theorem pi_ok : Mem piGrid π := by
  change Grid.inside (Old104Adapter.toI piGrid) π
  rw [Old104Adapter.old_pi_eq,← Guard10.pi_exact]
  exact Grid.piGrid_mem

theorem phi_ok : Mem normal phiZero := by
  obtain ⟨_,_,_,_,_,_,root,pos,_⟩ := normalization
  have hr : Mem r5 (√(2*π)) :=
    old_root_mem (two_ok.mul pi_ok) root
  exact one_ok.quot hr pos

theorem caps : Caps :=
  ⟨(two_ok.quot e_ok denominators.1).2,(one_ok.quot pi_ok denominators.2.1).2,
    (one_ok.quot phi_ok denominators.2.2).2⟩

theorem all_initial (q p : ℝ) (k : ℕ) (hk : k < 34) :
    HasRow q p (coefficient k) := initial caps q p k hk

#print axioms same_series
#print axioms e_ok
#print axioms pi_ok
#print axioms phi_ok
#print axioms caps
#print axioms all_initial
end L18Link19.Direct
end
