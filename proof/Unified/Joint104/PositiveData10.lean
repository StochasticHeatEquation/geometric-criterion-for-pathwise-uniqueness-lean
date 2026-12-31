import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys10

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result10 := derive Local.inputs[10] Bernstein.row12 xs10 xs9 xs13 xs19
def data10 : Data := result10.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source10 : Source Local.inputs[10] Bernstein.row12 box12 data10 := by
  apply sourceOf (b := box12) (xs := xs10) (ys := xs9) (gx := xs13) (gy := xs19)
    valid10 valid9 valid13 valid19
  have h : result10.isSome = true := by decide +kernel
  change result10 = some (result10.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result10 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source10
end Joint104.Control
