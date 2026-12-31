import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys22

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result22 := derive Local.inputs[22] Bernstein.row24 xs6 xs8 xs13 xs19
def data22 : Data := result22.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source22 : Source Local.inputs[22] Bernstein.row24 box24 data22 := by
  apply sourceOf (b := box24) (xs := xs6) (ys := xs8) (gx := xs13) (gy := xs19)
    valid6 valid8 valid13 valid19
  have h : result22.isSome = true := by decide +kernel
  change result22 = some (result22.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result22 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source22
end Joint104.Control
