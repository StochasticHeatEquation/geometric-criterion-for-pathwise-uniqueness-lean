import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys1

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result1 := derive Local.inputs[1] Bernstein.row2 xs7 xs6 xs13 xs19
def data1 : Data := result1.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source1 : Source Local.inputs[1] Bernstein.row2 box2 data1 := by
  apply sourceOf (b := box2) (xs := xs7) (ys := xs6) (gx := xs13) (gy := xs19)
    valid7 valid6 valid13 valid19
  have h : result1.isSome = true := by decide +kernel
  change result1 = some (result1.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result1 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source1
end Joint104.Control
