import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys0

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result0 := derive Local.inputs[0] Bernstein.row1 xs6 xs7 xs13 xs19
def data0 : Data := result0.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source0 : Source Local.inputs[0] Bernstein.row1 box1 data0 := by
  apply sourceOf (b := box1) (xs := xs6) (ys := xs7) (gx := xs13) (gy := xs19)
    valid6 valid7 valid13 valid19
  have h : result0.isSome = true := by decide +kernel
  change result0 = some (result0.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result0 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source0
end Joint104.Control
