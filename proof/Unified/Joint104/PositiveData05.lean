import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys5

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result5 := derive Local.inputs[5] Bernstein.row6 xs7 xs9 xs13 xs19
def data5 : Data := result5.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source5 : Source Local.inputs[5] Bernstein.row6 box6 data5 := by
  apply sourceOf (b := box6) (xs := xs7) (ys := xs9) (gx := xs13) (gy := xs19)
    valid7 valid9 valid13 valid19
  have h : result5.isSome = true := by decide +kernel
  change result5 = some (result5.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result5 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source5
end Joint104.Control
