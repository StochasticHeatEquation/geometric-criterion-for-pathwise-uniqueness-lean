import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys21

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result21 := derive Local.inputs[21] Bernstein.row23 xs7 xs8 xs13 xs19
def data21 : Data := result21.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source21 : Source Local.inputs[21] Bernstein.row23 box23 data21 := by
  apply sourceOf (b := box23) (xs := xs7) (ys := xs8) (gx := xs13) (gy := xs19)
    valid7 valid8 valid13 valid19
  have h : result21.isSome = true := by decide +kernel
  change result21 = some (result21.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result21 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source21
end Joint104.Control
