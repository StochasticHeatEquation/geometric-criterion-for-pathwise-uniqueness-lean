import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys29

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result29 := derive Local.inputs[29] Bernstein.row31 xs8 xs7 xs13 xs19
def data29 : Data := result29.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source29 : Source Local.inputs[29] Bernstein.row31 box31 data29 := by
  apply sourceOf (b := box31) (xs := xs8) (ys := xs7) (gx := xs13) (gy := xs19)
    valid8 valid7 valid13 valid19
  have h : result29.isSome = true := by decide +kernel
  change result29 = some (result29.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result29 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source29
end Joint104.Control
