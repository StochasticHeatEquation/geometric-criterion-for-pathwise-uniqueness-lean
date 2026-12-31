import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys28

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result28 := derive Local.inputs[28] Bernstein.row30 xs7 xs7 xs13 xs19
def data28 : Data := result28.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source28 : Source Local.inputs[28] Bernstein.row30 box30 data28 := by
  apply sourceOf (b := box30) (xs := xs7) (ys := xs7) (gx := xs13) (gy := xs19)
    valid7 valid7 valid13 valid19
  have h : result28.isSome = true := by decide +kernel
  change result28 = some (result28.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result28 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source28
end Joint104.Control
