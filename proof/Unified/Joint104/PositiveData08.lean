import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys8

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result8 := derive Local.inputs[8] Bernstein.row10 xs10 xs10 xs13 xs19
def data8 : Data := result8.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source8 : Source Local.inputs[8] Bernstein.row10 box10 data8 := by
  apply sourceOf (b := box10) (xs := xs10) (ys := xs10) (gx := xs13) (gy := xs19)
    valid10 valid10 valid13 valid19
  have h : result8.isSome = true := by decide +kernel
  change result8 = some (result8.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result8 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source8
end Joint104.Control
