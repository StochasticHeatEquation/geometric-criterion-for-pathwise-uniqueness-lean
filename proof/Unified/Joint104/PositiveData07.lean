import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys7

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result7 := derive Local.inputs[7] Bernstein.row8 xs8 xs8 xs13 xs19
def data7 : Data := result7.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source7 : Source Local.inputs[7] Bernstein.row8 box8 data7 := by
  apply sourceOf (b := box8) (xs := xs8) (ys := xs8) (gx := xs13) (gy := xs19)
    valid8 valid8 valid13 valid19
  have h : result7.isSome = true := by decide +kernel
  change result7 = some (result7.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result7 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source7
end Joint104.Control
