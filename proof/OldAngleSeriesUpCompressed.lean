import OldAngleField
noncomputable section
namespace L29Grid.OldAngleSemantic.LegacySeriesUpCompressed
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] Nat.mul Nat.add Nat.sub

/-- Compressed structural recursion for the same ordered forty-two literal
upper-series stages (the source AST check is kept separately). This module
does not claim the huge historical literal equality on its own. -/
def upRec (y : Nat) : Nat → Nat
  | 0 => 2^224
  | Nat.succ n =>
    let K := (42-n)*(2^224)
    2^224 + (upRec y n*y+(K-1))/K

theorem upRec_exact (y n : Nat) : upRec y n = Lanes.seriesN true y n := by
  induction n with
  | zero => simp only [upRec,Lanes.seriesN,Lanes.unit]
  | succ n ih =>
    simp only [upRec,Lanes.seriesN,ih,Lanes.unit,Lanes.ceilQ,ite_true]

def seriesUp (y : Nat) := upRec y 42
theorem seriesUp_exact (y : Nat) :
    seriesUp y = Lanes.seriesN true y 42 :=
  upRec_exact y 42
#print axioms upRec_exact
#print axioms seriesUp_exact
end L29Grid.OldAngleSemantic.LegacySeriesUpCompressed
