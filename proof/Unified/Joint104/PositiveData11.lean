import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys11

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result11 := derive Local.inputs[11] Bernstein.row13 xs9 xs9 xs13 xs19
def data11 : Data := result11.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source11 : Source Local.inputs[11] Bernstein.row13 box13 data11 := by
  apply sourceOf (b := box13) (xs := xs9) (ys := xs9) (gx := xs13) (gy := xs19)
    valid9 valid9 valid13 valid19
  have h : result11.isSome = true := by decide +kernel
  change result11 = some (result11.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result11 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source11
end Joint104.Control
