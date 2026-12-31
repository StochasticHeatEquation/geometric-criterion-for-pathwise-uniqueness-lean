import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys19

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result19 := derive Local.inputs[19] Bernstein.row21 xs7 xs9 xs13 xs19
def data19 : Data := result19.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source19 : Source Local.inputs[19] Bernstein.row21 box21 data19 := by
  apply sourceOf (b := box21) (xs := xs7) (ys := xs9) (gx := xs13) (gy := xs19)
    valid7 valid9 valid13 valid19
  have h : result19.isSome = true := by decide +kernel
  change result19 = some (result19.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result19 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source19
end Joint104.Control
