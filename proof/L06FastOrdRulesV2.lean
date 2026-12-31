import V19RealFastStep
noncomputable section
namespace V19Receipt.L06Fast
open Joint104.Literal Joint104.Literal.Upstream
open Unified.Theory07.Grid.Lanes
set_option maxRecDepth 2048
set_option maxHeartbeats 250000
set_option profiler true
attribute [local irreducible] seriesN unit Nat.add Nat.mul Nat.sub
theorem ordLoNat (y n : ℕ) :
    seriesN false y (n+1) = unit + seriesN false y n*y/((42-n)*unit) := by
  simpa only [Bool.false_eq_true,if_false] using (seriesN.eq_2 false y n)
theorem ordHiNat (y n : ℕ) :
    seriesN true (y+1) (n+1) = unit + ceilQ (seriesN true (y+1) n*(y+1)) ((42-n)*unit) := by
  simpa only [if_true] using (seriesN.eq_2 true (y+1) n)
theorem ordLo_succ (y n : ℕ) :
    (seriesN false y (n+1) : ℤ) =
    (unit:ℤ)+(seriesN false y n*y/((42-n)*unit):ℕ) := by
  exact (congrArg (fun t : ℕ => (t:ℤ)) (ordLoNat y n)).trans (Int.natCast_add _ _)
theorem ordHi_succ (y n : ℕ) :
    (seriesN true (y+1) (n+1) : ℤ) =
    (unit:ℤ)+(ceilQ (seriesN true (y+1) n*(y+1)) ((42-n)*unit):ℕ) := by
  exact (congrArg (fun t : ℕ => (t:ℤ)) (ordHiNat y n)).trans (Int.natCast_add _ _)
#print axioms ordLo_succ
#print axioms ordHi_succ
end V19Receipt.L06Fast
