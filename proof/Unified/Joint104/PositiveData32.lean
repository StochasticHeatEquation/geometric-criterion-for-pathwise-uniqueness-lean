import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys32

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result32 := derive Local.inputs[32] Bernstein.row34 xs7 xs6 xs13 xs19
def data32 : Data := result32.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source32 : Source Local.inputs[32] Bernstein.row34 box34 data32 := by
  apply sourceOf (b := box34) (xs := xs7) (ys := xs6) (gx := xs13) (gy := xs19)
    valid7 valid6 valid13 valid19
  have h : result32.isSome = true := by decide +kernel
  change result32 = some (result32.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result32 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source32
end Joint104.Control
