import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys25

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result25 := derive Local.inputs[25] Bernstein.row27 xs7 xs7 xs13 xs19
def data25 : Data := result25.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source25 : Source Local.inputs[25] Bernstein.row27 box27 data25 := by
  apply sourceOf (b := box27) (xs := xs7) (ys := xs7) (gx := xs13) (gy := xs19)
    valid7 valid7 valid13 valid19
  have h : result25.isSome = true := by decide +kernel
  change result25 = some (result25.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result25 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source25
end Joint104.Control
