import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys34

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result34 := derive Local.inputs[34] Bernstein.row36 xs6 xs6 xs13 xs19
def data34 : Data := result34.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source34 : Source Local.inputs[34] Bernstein.row36 box36 data34 := by
  apply sourceOf (b := box36) (xs := xs6) (ys := xs6) (gx := xs13) (gy := xs19)
    valid6 valid6 valid13 valid19
  have h : result34.isSome = true := by decide +kernel
  change result34 = some (result34.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result34 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source34
end Joint104.Control
