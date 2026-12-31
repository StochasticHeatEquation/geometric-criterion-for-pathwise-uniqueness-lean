import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys27

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result27 := derive Local.inputs[27] Bernstein.row29 xs6 xs7 xs13 xs19
def data27 : Data := result27.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source27 : Source Local.inputs[27] Bernstein.row29 box29 data27 := by
  apply sourceOf (b := box29) (xs := xs6) (ys := xs7) (gx := xs13) (gy := xs19)
    valid6 valid7 valid13 valid19
  have h : result27.isSome = true := by decide +kernel
  change result27 = some (result27.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result27 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source27
end Joint104.Control
