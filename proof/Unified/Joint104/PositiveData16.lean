import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys16

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result16 := derive Local.inputs[16] Bernstein.row18 xs7 xs10 xs13 xs19
def data16 : Data := result16.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source16 : Source Local.inputs[16] Bernstein.row18 box18 data16 := by
  apply sourceOf (b := box18) (xs := xs7) (ys := xs10) (gx := xs13) (gy := xs19)
    valid7 valid10 valid13 valid19
  have h : result16.isSome = true := by decide +kernel
  change result16 = some (result16.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result16 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source16
end Joint104.Control
