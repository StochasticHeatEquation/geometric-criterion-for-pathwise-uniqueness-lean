import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys15

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result15 := derive Local.inputs[15] Bernstein.row17 xs7 xs9 xs13 xs19
def data15 : Data := result15.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source15 : Source Local.inputs[15] Bernstein.row17 box17 data15 := by
  apply sourceOf (b := box17) (xs := xs7) (ys := xs9) (gx := xs13) (gy := xs19)
    valid7 valid9 valid13 valid19
  have h : result15.isSome = true := by decide +kernel
  change result15 = some (result15.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result15 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source15
end Joint104.Control
