import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys31

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result31 := derive Local.inputs[31] Bernstein.row33 xs6 xs6 xs13 xs19
def data31 : Data := result31.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source31 : Source Local.inputs[31] Bernstein.row33 box33 data31 := by
  apply sourceOf (b := box33) (xs := xs6) (ys := xs6) (gx := xs13) (gy := xs19)
    valid6 valid6 valid13 valid19
  have h : result31.isSome = true := by decide +kernel
  change result31 = some (result31.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result31 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source31
end Joint104.Control
