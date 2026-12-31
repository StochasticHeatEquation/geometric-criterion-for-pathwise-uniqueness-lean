import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys4

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result4 := derive Local.inputs[4] Bernstein.row5 xs7 xs10 xs13 xs19
def data4 : Data := result4.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source4 : Source Local.inputs[4] Bernstein.row5 box5 data4 := by
  apply sourceOf (b := box5) (xs := xs7) (ys := xs10) (gx := xs13) (gy := xs19)
    valid7 valid10 valid13 valid19
  have h : result4.isSome = true := by decide +kernel
  change result4 = some (result4.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result4 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source4
end Joint104.Control
