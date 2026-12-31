import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys23

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result23 := derive Local.inputs[23] Bernstein.row25 xs7 xs8 xs13 xs19
def data23 : Data := result23.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source23 : Source Local.inputs[23] Bernstein.row25 box25 data23 := by
  apply sourceOf (b := box25) (xs := xs7) (ys := xs8) (gx := xs13) (gy := xs19)
    valid7 valid8 valid13 valid19
  have h : result23.isSome = true := by decide +kernel
  change result23 = some (result23.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result23 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source23
end Joint104.Control
