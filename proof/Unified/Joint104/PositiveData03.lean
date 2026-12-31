import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys3

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result3 := derive Local.inputs[3] Bernstein.row4 xs7 xs9 xs13 xs19
def data3 : Data := result3.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source3 : Source Local.inputs[3] Bernstein.row4 box4 data3 := by
  apply sourceOf (b := box4) (xs := xs7) (ys := xs9) (gx := xs13) (gy := xs19)
    valid7 valid9 valid13 valid19
  have h : result3.isSome = true := by decide +kernel
  change result3 = some (result3.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result3 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source3
end Joint104.Control
