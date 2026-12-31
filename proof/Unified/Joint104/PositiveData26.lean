import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys26

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result26 := derive Local.inputs[26] Bernstein.row28 xs7 xs7 xs13 xs19
def data26 : Data := result26.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source26 : Source Local.inputs[26] Bernstein.row28 box28 data26 := by
  apply sourceOf (b := box28) (xs := xs7) (ys := xs7) (gx := xs13) (gy := xs19)
    valid7 valid7 valid13 valid19
  have h : result26.isSome = true := by decide +kernel
  change result26 = some (result26.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result26 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source26
end Joint104.Control
