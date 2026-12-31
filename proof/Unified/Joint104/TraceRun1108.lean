import Unified.Joint104.Knots322
import Unified.Joint104.Ranges08
import Unified.Joint104.ScanBasisJ322N19D20At0
import Unified.Joint104.ScanBasisJ322N19D20At1
import Unified.Joint104.ScanBasisJ322P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1108
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[84]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[84]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1108
namespace Joint104.Literal.AngularCompletion.Entry1108
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P0D1B0.xs ++ BasisJ322P0D1B32.xs ++ BasisJ322P0D1B64.xs ++ BasisJ322P0D1B96.xs ++ BasisJ322P0D1B128.xs ++ BasisJ322P0D1B160.xs ++ BasisJ322P0D1B192.xs ++ BasisJ322P0D1B224.xs ++ BasisJ322P0D1B256.xs ++ BasisJ322P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P0D1B0.proved BasisJ322P0D1B32.proved) BasisJ322P0D1B64.proved) BasisJ322P0D1B96.proved) BasisJ322P0D1B128.proved) BasisJ322P0D1B160.proved) BasisJ322P0D1B192.proved) BasisJ322P0D1B224.proved) BasisJ322P0D1B256.proved) BasisJ322P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1108

namespace Joint104.Literal.AngularCompletion.Entry1108
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(57646160027112922, 3967126078925389)]
def process := scan 0 226 56 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1108

namespace Joint104.Literal.AngularCompletion.Entry1108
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
end Joint104.Literal.AngularCompletion.Entry1108
namespace Joint104.Literal.AngularCompletion.Entry1108
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 84 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1108

namespace Joint104.Literal.AngularCompletion.Entry1109
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[85]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[85]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1109
namespace Joint104.Literal.AngularCompletion.Entry1109
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N19D20B0.xs ++ BasisJ322N19D20B32.xs ++ BasisJ322N19D20B64.xs ++ BasisJ322N19D20B96.xs ++ BasisJ322N19D20B128.xs ++ BasisJ322N19D20B160.xs ++ BasisJ322N19D20B192.xs ++ BasisJ322N19D20B224.xs ++ BasisJ322N19D20B256.xs ++ BasisJ322N19D20B288.xs ++ BasisJ322N19D20B320.xs ++ BasisJ322N19D20B352.xs ++ BasisJ322N19D20B384.xs ++ BasisJ322N19D20B416.xs ++ BasisJ322N19D20B448.xs ++ BasisJ322N19D20B480.xs ++ BasisJ322N19D20B512.xs ++ BasisJ322N19D20B544.xs ++ BasisJ322N19D20B576.xs ++ BasisJ322N19D20B608.xs ++ BasisJ322N19D20B640.xs ++ BasisJ322N19D20B672.xs ++ BasisJ322N19D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N19D20B0.proved BasisJ322N19D20B32.proved) BasisJ322N19D20B64.proved) BasisJ322N19D20B96.proved) BasisJ322N19D20B128.proved) BasisJ322N19D20B160.proved) BasisJ322N19D20B192.proved) BasisJ322N19D20B224.proved) BasisJ322N19D20B256.proved) BasisJ322N19D20B288.proved) BasisJ322N19D20B320.proved) BasisJ322N19D20B352.proved) BasisJ322N19D20B384.proved) BasisJ322N19D20B416.proved) BasisJ322N19D20B448.proved) BasisJ322N19D20B480.proved) BasisJ322N19D20B512.proved) BasisJ322N19D20B544.proved) BasisJ322N19D20B576.proved) BasisJ322N19D20B608.proved) BasisJ322N19D20B640.proved) BasisJ322N19D20B672.proved) BasisJ322N19D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1109

namespace Joint104.Literal.AngularCompletion.Entry1109
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1153490541567107, 135464352835760)]
def process := scan 0 235 51 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1109

namespace Joint104.Literal.AngularCompletion.Entry1109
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
end Joint104.Literal.AngularCompletion.Entry1109
namespace Joint104.Literal.AngularCompletion.Entry1109
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 85 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1109

namespace Joint104.Literal.AngularCompletion.Entry1110
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[86]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[86]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1110
namespace Joint104.Literal.AngularCompletion.Entry1110
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N19D20B0.xs ++ BasisJ322N19D20B32.xs ++ BasisJ322N19D20B64.xs ++ BasisJ322N19D20B96.xs ++ BasisJ322N19D20B128.xs ++ BasisJ322N19D20B160.xs ++ BasisJ322N19D20B192.xs ++ BasisJ322N19D20B224.xs ++ BasisJ322N19D20B256.xs ++ BasisJ322N19D20B288.xs ++ BasisJ322N19D20B320.xs ++ BasisJ322N19D20B352.xs ++ BasisJ322N19D20B384.xs ++ BasisJ322N19D20B416.xs ++ BasisJ322N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N19D20B0.proved BasisJ322N19D20B32.proved) BasisJ322N19D20B64.proved) BasisJ322N19D20B96.proved) BasisJ322N19D20B128.proved) BasisJ322N19D20B160.proved) BasisJ322N19D20B192.proved) BasisJ322N19D20B224.proved) BasisJ322N19D20B256.proved) BasisJ322N19D20B288.proved) BasisJ322N19D20B320.proved) BasisJ322N19D20B352.proved) BasisJ322N19D20B384.proved) BasisJ322N19D20B416.proved) BasisJ322N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1110

namespace Joint104.Literal.AngularCompletion.Entry1110
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(138960154854248774, 3656503077890258)]
def process := scan 0 226 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1110

namespace Joint104.Literal.AngularCompletion.Entry1110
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
end Joint104.Literal.AngularCompletion.Entry1110
namespace Joint104.Literal.AngularCompletion.Entry1110
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 86 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1110

namespace Joint104.Literal.AngularCompletion.Entry1111
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[87]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[87]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1111
namespace Joint104.Literal.AngularCompletion.Entry1111
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N19D20B0.xs ++ BasisJ322N19D20B32.xs ++ BasisJ322N19D20B64.xs ++ BasisJ322N19D20B96.xs ++ BasisJ322N19D20B128.xs ++ BasisJ322N19D20B160.xs ++ BasisJ322N19D20B192.xs ++ BasisJ322N19D20B224.xs ++ BasisJ322N19D20B256.xs ++ BasisJ322N19D20B288.xs ++ BasisJ322N19D20B320.xs ++ BasisJ322N19D20B352.xs ++ BasisJ322N19D20B384.xs ++ BasisJ322N19D20B416.xs ++ BasisJ322N19D20B448.xs ++ BasisJ322N19D20B480.xs ++ BasisJ322N19D20B512.xs ++ BasisJ322N19D20B544.xs ++ BasisJ322N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N19D20B0.proved BasisJ322N19D20B32.proved) BasisJ322N19D20B64.proved) BasisJ322N19D20B96.proved) BasisJ322N19D20B128.proved) BasisJ322N19D20B160.proved) BasisJ322N19D20B192.proved) BasisJ322N19D20B224.proved) BasisJ322N19D20B256.proved) BasisJ322N19D20B288.proved) BasisJ322N19D20B320.proved) BasisJ322N19D20B352.proved) BasisJ322N19D20B384.proved) BasisJ322N19D20B416.proved) BasisJ322N19D20B448.proved) BasisJ322N19D20B480.proved) BasisJ322N19D20B512.proved) BasisJ322N19D20B544.proved) BasisJ322N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1111

namespace Joint104.Literal.AngularCompletion.Entry1111
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(9227926359536941, 110094749946212)]
def process := scan 0 232 54 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1111

namespace Joint104.Literal.AngularCompletion.Entry1111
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
end Joint104.Literal.AngularCompletion.Entry1111
namespace Joint104.Literal.AngularCompletion.Entry1111
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 87 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1111

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1108 : Run Joint104.Angular.Entries08 Angular.bounds08 84 4 :=
  (chain (chain (one Entry1108.correct) (one Entry1109.correct)) (chain (one Entry1110.correct) (one Entry1111.correct)))
#print axioms run1108
end Joint104.Literal.AngularCompletion
