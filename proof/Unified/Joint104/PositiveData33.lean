import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys33

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result33 := derive Local.inputs[33] Bernstein.row35 xs6 xs8 xs13 xs19
def data33 : Data := result33.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source33 : Source Local.inputs[33] Bernstein.row35 box35 data33 := by
  apply sourceOf (b := box35) (xs := xs6) (ys := xs8) (gx := xs13) (gy := xs19)
    valid6 valid8 valid13 valid19
  have h : result33.isSome = true := by decide +kernel
  change result33 = some (result33.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result33 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source33
end Joint104.Control
