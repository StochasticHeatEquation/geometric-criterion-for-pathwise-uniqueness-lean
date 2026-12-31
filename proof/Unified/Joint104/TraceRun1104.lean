import Unified.Joint104.Knots322
import Unified.Joint104.Ranges08
import Unified.Joint104.ScanBasisJ322P0D1At0
import Unified.Joint104.ScanBasisJ322P0D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1104
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[80]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[80]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1104
namespace Joint104.Literal.AngularCompletion.Entry1104
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P0D1B0.xs ++ BasisJ322P0D1B32.xs ++ BasisJ322P0D1B64.xs ++ BasisJ322P0D1B96.xs ++ BasisJ322P0D1B128.xs ++ BasisJ322P0D1B160.xs ++ BasisJ322P0D1B192.xs ++ BasisJ322P0D1B224.xs ++ BasisJ322P0D1B256.xs ++ BasisJ322P0D1B288.xs ++ BasisJ322P0D1B320.xs ++ BasisJ322P0D1B352.xs ++ BasisJ322P0D1B384.xs ++ BasisJ322P0D1B416.xs ++ BasisJ322P0D1B448.xs ++ BasisJ322P0D1B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P0D1B0.proved BasisJ322P0D1B32.proved) BasisJ322P0D1B64.proved) BasisJ322P0D1B96.proved) BasisJ322P0D1B128.proved) BasisJ322P0D1B160.proved) BasisJ322P0D1B192.proved) BasisJ322P0D1B224.proved) BasisJ322P0D1B256.proved) BasisJ322P0D1B288.proved) BasisJ322P0D1B320.proved) BasisJ322P0D1B352.proved) BasisJ322P0D1B384.proved) BasisJ322P0D1B416.proved) BasisJ322P0D1B448.proved) BasisJ322P0D1B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1104

namespace Joint104.Literal.AngularCompletion.Entry1104
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74435083479544598, 484799202064373)]
def process := scan 0 227 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1104

namespace Joint104.Literal.AngularCompletion.Entry1104
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1104
namespace Joint104.Literal.AngularCompletion.Entry1104
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 80 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1104

namespace Joint104.Literal.AngularCompletion.Entry1105
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[81]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[81]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1105
namespace Joint104.Literal.AngularCompletion.Entry1105
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P0D1B0.xs ++ BasisJ322P0D1B32.xs ++ BasisJ322P0D1B64.xs ++ BasisJ322P0D1B96.xs ++ BasisJ322P0D1B128.xs ++ BasisJ322P0D1B160.xs ++ BasisJ322P0D1B192.xs ++ BasisJ322P0D1B224.xs ++ BasisJ322P0D1B256.xs ++ BasisJ322P0D1B288.xs ++ BasisJ322P0D1B320.xs ++ BasisJ322P0D1B352.xs ++ BasisJ322P0D1B384.xs ++ BasisJ322P0D1B416.xs ++ BasisJ322P0D1B448.xs ++ BasisJ322P0D1B480.xs ++ BasisJ322P0D1B512.xs ++ BasisJ322P0D1B544.xs ++ BasisJ322P0D1B576.xs ++ BasisJ322P0D1B608.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P0D1B0.proved BasisJ322P0D1B32.proved) BasisJ322P0D1B64.proved) BasisJ322P0D1B96.proved) BasisJ322P0D1B128.proved) BasisJ322P0D1B160.proved) BasisJ322P0D1B192.proved) BasisJ322P0D1B224.proved) BasisJ322P0D1B256.proved) BasisJ322P0D1B288.proved) BasisJ322P0D1B320.proved) BasisJ322P0D1B352.proved) BasisJ322P0D1B384.proved) BasisJ322P0D1B416.proved) BasisJ322P0D1B448.proved) BasisJ322P0D1B480.proved) BasisJ322P0D1B512.proved) BasisJ322P0D1B544.proved) BasisJ322P0D1B576.proved) BasisJ322P0D1B608.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1105

namespace Joint104.Literal.AngularCompletion.Entry1105
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(2351290161237779, 548574915663798)]
def process := scan 0 232 52 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1105

namespace Joint104.Literal.AngularCompletion.Entry1105
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1105
namespace Joint104.Literal.AngularCompletion.Entry1105
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 81 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1105

namespace Joint104.Literal.AngularCompletion.Entry1106
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[82]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[82]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1106
namespace Joint104.Literal.AngularCompletion.Entry1106
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P0D1B0.xs ++ BasisJ322P0D1B32.xs ++ BasisJ322P0D1B64.xs ++ BasisJ322P0D1B96.xs ++ BasisJ322P0D1B128.xs ++ BasisJ322P0D1B160.xs ++ BasisJ322P0D1B192.xs ++ BasisJ322P0D1B224.xs ++ BasisJ322P0D1B256.xs ++ BasisJ322P0D1B288.xs ++ BasisJ322P0D1B320.xs ++ BasisJ322P0D1B352.xs ++ BasisJ322P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P0D1B0.proved BasisJ322P0D1B32.proved) BasisJ322P0D1B64.proved) BasisJ322P0D1B96.proved) BasisJ322P0D1B128.proved) BasisJ322P0D1B160.proved) BasisJ322P0D1B192.proved) BasisJ322P0D1B224.proved) BasisJ322P0D1B256.proved) BasisJ322P0D1B288.proved) BasisJ322P0D1B320.proved) BasisJ322P0D1B352.proved) BasisJ322P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1106

namespace Joint104.Literal.AngularCompletion.Entry1106
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14411524844752175, 6467010584659082)]
def process := scan 0 228 54 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1106

namespace Joint104.Literal.AngularCompletion.Entry1106
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1106
namespace Joint104.Literal.AngularCompletion.Entry1106
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 82 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1106

namespace Joint104.Literal.AngularCompletion.Entry1107
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[83]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[83]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1107
namespace Joint104.Literal.AngularCompletion.Entry1107
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P0D1B0.xs ++ BasisJ322P0D1B32.xs ++ BasisJ322P0D1B64.xs ++ BasisJ322P0D1B96.xs ++ BasisJ322P0D1B128.xs ++ BasisJ322P0D1B160.xs ++ BasisJ322P0D1B192.xs ++ BasisJ322P0D1B224.xs ++ BasisJ322P0D1B256.xs ++ BasisJ322P0D1B288.xs ++ BasisJ322P0D1B320.xs ++ BasisJ322P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P0D1B0.proved BasisJ322P0D1B32.proved) BasisJ322P0D1B64.proved) BasisJ322P0D1B96.proved) BasisJ322P0D1B128.proved) BasisJ322P0D1B160.proved) BasisJ322P0D1B192.proved) BasisJ322P0D1B224.proved) BasisJ322P0D1B256.proved) BasisJ322P0D1B288.proved) BasisJ322P0D1B320.proved) BasisJ322P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1107

namespace Joint104.Literal.AngularCompletion.Entry1107
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823062818163801, 4895975264648463)]
def process := scan 0 227 55 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1107

namespace Joint104.Literal.AngularCompletion.Entry1107
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1107
namespace Joint104.Literal.AngularCompletion.Entry1107
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 83 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1107

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1104 : Run Joint104.Angular.Entries08 Angular.bounds08 80 4 :=
  (chain (chain (one Entry1104.correct) (one Entry1105.correct)) (chain (one Entry1106.correct) (one Entry1107.correct)))
#print axioms run1104
end Joint104.Literal.AngularCompletion
