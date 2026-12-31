import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys14

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result14 := derive Local.inputs[14] Bernstein.row16 xs8 xs12 xs13 xs19
def data14 : Data := result14.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source14 : Source Local.inputs[14] Bernstein.row16 box16 data14 := by
  apply sourceOf (b := box16) (xs := xs8) (ys := xs12) (gx := xs13) (gy := xs19)
    valid8 valid12 valid13 valid19
  have h : result14.isSome = true := by decide +kernel
  change result14 = some (result14.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result14 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source14
end Joint104.Control
