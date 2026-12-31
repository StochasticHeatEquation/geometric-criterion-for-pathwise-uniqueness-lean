import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys17

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result17 := derive Local.inputs[17] Bernstein.row19 xs7 xs9 xs13 xs19
def data17 : Data := result17.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source17 : Source Local.inputs[17] Bernstein.row19 box19 data17 := by
  apply sourceOf (b := box19) (xs := xs7) (ys := xs9) (gx := xs13) (gy := xs19)
    valid7 valid9 valid13 valid19
  have h : result17.isSome = true := by decide +kernel
  change result17 = some (result17.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result17 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source17
end Joint104.Control
