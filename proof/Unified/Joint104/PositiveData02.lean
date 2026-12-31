import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys2

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result2 := derive Local.inputs[2] Bernstein.row3 xs6 xs7 xs13 xs19
def data2 : Data := result2.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source2 : Source Local.inputs[2] Bernstein.row3 box3 data2 := by
  apply sourceOf (b := box3) (xs := xs6) (ys := xs7) (gx := xs13) (gy := xs19)
    valid6 valid7 valid13 valid19
  have h : result2.isSome = true := by decide +kernel
  change result2 = some (result2.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result2 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source2
end Joint104.Control
