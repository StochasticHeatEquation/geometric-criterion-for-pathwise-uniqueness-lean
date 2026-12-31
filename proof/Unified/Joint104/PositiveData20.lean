import Unified.Joint104.PositiveSource
import Unified.Joint104.Polys20

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def result20 := derive Local.inputs[20] Bernstein.row22 xs8 xs8 xs13 xs19
def data20 : Data := result20.getD ⟨[],[],[],[],⟨[],0,0⟩⟩
theorem source20 : Source Local.inputs[20] Bernstein.row22 box22 data20 := by
  apply sourceOf (b := box22) (xs := xs8) (ys := xs8) (gx := xs13) (gy := xs19)
    valid8 valid8 valid13 valid19
  have h : result20.isSome = true := by decide +kernel
  change result20 = some (result20.getD ⟨[],[],[],[],⟨[],0,0⟩⟩)
  cases e : result20 with
  | none => rw [e] at h; contradiction
  | some => rfl
#print axioms source20
end Joint104.Control
