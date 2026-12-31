import Unified.Joint104.Knots322
import Unified.Joint104.Ranges08
import Unified.Joint104.ScanBasisJ322P5D2At0
import Unified.Joint104.ScanBasisJ322P5D2At1
import Unified.Joint104.ScanBasisJ322P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1116
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[92]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[92]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1116
namespace Joint104.Literal.AngularCompletion.Entry1116
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P5D2B0.xs ++ BasisJ322P5D2B32.xs ++ BasisJ322P5D2B64.xs ++ BasisJ322P5D2B96.xs ++ BasisJ322P5D2B128.xs ++ BasisJ322P5D2B160.xs ++ BasisJ322P5D2B192.xs ++ BasisJ322P5D2B224.xs ++ BasisJ322P5D2B256.xs ++ BasisJ322P5D2B288.xs ++ BasisJ322P5D2B320.xs ++ BasisJ322P5D2B352.xs ++ BasisJ322P5D2B384.xs ++ BasisJ322P5D2B416.xs ++ BasisJ322P5D2B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P5D2B0.proved BasisJ322P5D2B32.proved) BasisJ322P5D2B64.proved) BasisJ322P5D2B96.proved) BasisJ322P5D2B128.proved) BasisJ322P5D2B160.proved) BasisJ322P5D2B192.proved) BasisJ322P5D2B224.proved) BasisJ322P5D2B256.proved) BasisJ322P5D2B288.proved) BasisJ322P5D2B320.proved) BasisJ322P5D2B352.proved) BasisJ322P5D2B384.proved) BasisJ322P5D2B416.proved) BasisJ322P5D2B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1116

namespace Joint104.Literal.AngularCompletion.Entry1116
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(98871874516197643, 1401544618082420)]
def process := scan 0 226 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1116

namespace Joint104.Literal.AngularCompletion.Entry1116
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
end Joint104.Literal.AngularCompletion.Entry1116
namespace Joint104.Literal.AngularCompletion.Entry1116
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 92 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1116

namespace Joint104.Literal.AngularCompletion.Entry1117
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[93]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[93]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1117
namespace Joint104.Literal.AngularCompletion.Entry1117
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P5D2B0.xs ++ BasisJ322P5D2B32.xs ++ BasisJ322P5D2B64.xs ++ BasisJ322P5D2B96.xs ++ BasisJ322P5D2B128.xs ++ BasisJ322P5D2B160.xs ++ BasisJ322P5D2B192.xs ++ BasisJ322P5D2B224.xs ++ BasisJ322P5D2B256.xs ++ BasisJ322P5D2B288.xs ++ BasisJ322P5D2B320.xs ++ BasisJ322P5D2B352.xs ++ BasisJ322P5D2B384.xs ++ BasisJ322P5D2B416.xs ++ BasisJ322P5D2B448.xs ++ BasisJ322P5D2B480.xs ++ BasisJ322P5D2B512.xs ++ BasisJ322P5D2B544.xs ++ BasisJ322P5D2B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P5D2B0.proved BasisJ322P5D2B32.proved) BasisJ322P5D2B64.proved) BasisJ322P5D2B96.proved) BasisJ322P5D2B128.proved) BasisJ322P5D2B160.proved) BasisJ322P5D2B192.proved) BasisJ322P5D2B224.proved) BasisJ322P5D2B256.proved) BasisJ322P5D2B288.proved) BasisJ322P5D2B320.proved) BasisJ322P5D2B352.proved) BasisJ322P5D2B384.proved) BasisJ322P5D2B416.proved) BasisJ322P5D2B448.proved) BasisJ322P5D2B480.proved) BasisJ322P5D2B512.proved) BasisJ322P5D2B544.proved) BasisJ322P5D2B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1117

namespace Joint104.Literal.AngularCompletion.Entry1117
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1627873109090492, 1986659506580166)]
def process := scan 0 232 51 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1117

namespace Joint104.Literal.AngularCompletion.Entry1117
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
end Joint104.Literal.AngularCompletion.Entry1117
namespace Joint104.Literal.AngularCompletion.Entry1117
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 93 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1117

namespace Joint104.Literal.AngularCompletion.Entry1118
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[94]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[94]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1118
namespace Joint104.Literal.AngularCompletion.Entry1118
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P9D1B0.xs ++ BasisJ322P9D1B32.xs ++ BasisJ322P9D1B64.xs ++ BasisJ322P9D1B96.xs ++ BasisJ322P9D1B128.xs ++ BasisJ322P9D1B160.xs ++ BasisJ322P9D1B192.xs ++ BasisJ322P9D1B224.xs ++ BasisJ322P9D1B256.xs ++ BasisJ322P9D1B288.xs ++ BasisJ322P9D1B320.xs ++ BasisJ322P9D1B352.xs ++ BasisJ322P9D1B384.xs ++ BasisJ322P9D1B416.xs ++ BasisJ322P9D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P9D1B0.proved BasisJ322P9D1B32.proved) BasisJ322P9D1B64.proved) BasisJ322P9D1B96.proved) BasisJ322P9D1B128.proved) BasisJ322P9D1B160.proved) BasisJ322P9D1B192.proved) BasisJ322P9D1B224.proved) BasisJ322P9D1B256.proved) BasisJ322P9D1B288.proved) BasisJ322P9D1B320.proved) BasisJ322P9D1B352.proved) BasisJ322P9D1B384.proved) BasisJ322P9D1B416.proved) BasisJ322P9D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1118

namespace Joint104.Literal.AngularCompletion.Entry1118
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96225394414006590, 1121038555859064)]
def process := scan 0 226 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1118

namespace Joint104.Literal.AngularCompletion.Entry1118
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
end Joint104.Literal.AngularCompletion.Entry1118
namespace Joint104.Literal.AngularCompletion.Entry1118
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 94 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1118

namespace Joint104.Literal.AngularCompletion.Entry1119
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[95]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[95]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1119
namespace Joint104.Literal.AngularCompletion.Entry1119
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P9D1B0.xs ++ BasisJ322P9D1B32.xs ++ BasisJ322P9D1B64.xs ++ BasisJ322P9D1B96.xs ++ BasisJ322P9D1B128.xs ++ BasisJ322P9D1B160.xs ++ BasisJ322P9D1B192.xs ++ BasisJ322P9D1B224.xs ++ BasisJ322P9D1B256.xs ++ BasisJ322P9D1B288.xs ++ BasisJ322P9D1B320.xs ++ BasisJ322P9D1B352.xs ++ BasisJ322P9D1B384.xs ++ BasisJ322P9D1B416.xs ++ BasisJ322P9D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P9D1B0.proved BasisJ322P9D1B32.proved) BasisJ322P9D1B64.proved) BasisJ322P9D1B96.proved) BasisJ322P9D1B128.proved) BasisJ322P9D1B160.proved) BasisJ322P9D1B192.proved) BasisJ322P9D1B224.proved) BasisJ322P9D1B256.proved) BasisJ322P9D1B288.proved) BasisJ322P9D1B320.proved) BasisJ322P9D1B352.proved) BasisJ322P9D1B384.proved) BasisJ322P9D1B416.proved) BasisJ322P9D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1119

namespace Joint104.Literal.AngularCompletion.Entry1119
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(94051015847477737, 986195192064750)]
def process := scan 0 226 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1119

namespace Joint104.Literal.AngularCompletion.Entry1119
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
end Joint104.Literal.AngularCompletion.Entry1119
namespace Joint104.Literal.AngularCompletion.Entry1119
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 95 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1119

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1116 : Run Joint104.Angular.Entries08 Angular.bounds08 92 4 :=
  (chain (chain (one Entry1116.correct) (one Entry1117.correct)) (chain (one Entry1118.correct) (one Entry1119.correct)))
#print axioms run1116
end Joint104.Literal.AngularCompletion
