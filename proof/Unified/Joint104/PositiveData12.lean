import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys12

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result12 := derive Local.inputs[12] Bernstein.row14 xs8 xs8 xs13 xs19
def data12 : Data := result12.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source12 : Source Local.inputs[12] Bernstein.row14 box14 data12 := by
  apply sourceOf (b := box14) (xs := xs8) (ys := xs8) (gx := xs13) (gy := xs19)
    valid8 valid8 valid13 valid19
  have h : result12.isSome = true := by decide +kernel
  change result12 = some (result12.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result12 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source12
end Joint104.Control
