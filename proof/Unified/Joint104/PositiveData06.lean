import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys6

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result6 := derive Local.inputs[6] Bernstein.row7 xs10 xs12 xs13 xs19
def data6 : Data := result6.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source6 : Source Local.inputs[6] Bernstein.row7 box7 data6 := by
  apply sourceOf (b := box7) (xs := xs10) (ys := xs12) (gx := xs13) (gy := xs19)
    valid10 valid12 valid13 valid19
  have h : result6.isSome = true := by decide +kernel
  change result6 = some (result6.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result6 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source6
end Joint104.Control
