import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys9

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result9 := derive Local.inputs[9] Bernstein.row11 xs10 xs9 xs13 xs19
def data9 : Data := result9.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source9 : Source Local.inputs[9] Bernstein.row11 box11 data9 := by
  apply sourceOf (b := box11) (xs := xs10) (ys := xs9) (gx := xs13) (gy := xs19)
    valid10 valid9 valid13 valid19
  have h : result9.isSome = true := by decide +kernel
  change result9 = some (result9.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result9 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source9
end Joint104.Control
