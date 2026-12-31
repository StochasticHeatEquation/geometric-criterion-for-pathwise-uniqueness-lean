import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys18

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result18 := derive Local.inputs[18] Bernstein.row20 xs8 xs9 xs13 xs19
def data18 : Data := result18.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source18 : Source Local.inputs[18] Bernstein.row20 box20 data18 := by
  apply sourceOf (b := box20) (xs := xs8) (ys := xs9) (gx := xs13) (gy := xs19)
    valid8 valid9 valid13 valid19
  have h : result18.isSome = true := by decide +kernel
  change result18 = some (result18.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result18 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source18
end Joint104.Control
