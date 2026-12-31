import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys13

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result13 := derive Local.inputs[13] Bernstein.row15 xs5 xs7 xs13 xs19
def data13 : Data := result13.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source13 : Source Local.inputs[13] Bernstein.row15 box15 data13 := by
  apply sourceOf (b := box15) (xs := xs5) (ys := xs7) (gx := xs13) (gy := xs19)
    valid5 valid7 valid13 valid19
  have h : result13.isSome = true := by decide +kernel
  change result13 = some (result13.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result13 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source13
end Joint104.Control
