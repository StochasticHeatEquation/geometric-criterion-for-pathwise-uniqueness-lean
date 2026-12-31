import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys30

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result30 := derive Local.inputs[30] Bernstein.row32 xs7 xs7 xs13 xs19
def data30 : Data := result30.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source30 : Source Local.inputs[30] Bernstein.row32 box32 data30 := by
  apply sourceOf (b := box32) (xs := xs7) (ys := xs7) (gx := xs13) (gy := xs19)
    valid7 valid7 valid13 valid19
  have h : result30.isSome = true := by decide +kernel
  change result30 = some (result30.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result30 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source30
end Joint104.Control
