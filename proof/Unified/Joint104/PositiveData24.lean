import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys24

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result24 := derive Local.inputs[24] Bernstein.row26 xs7 xs8 xs13 xs19
def data24 : Data := result24.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source24 : Source Local.inputs[24] Bernstein.row26 box26 data24 := by
  apply sourceOf (b := box26) (xs := xs7) (ys := xs8) (gx := xs13) (gy := xs19)
    valid7 valid8 valid13 valid19
  have h : result24.isSome = true := by decide +kernel
  change result24 = some (result24.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result24 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source24
end Joint104.Control
