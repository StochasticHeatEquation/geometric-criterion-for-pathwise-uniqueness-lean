import Unified.Joint104.Knots322
import Unified.Joint104.Ranges08
import Unified.Joint104.ScanBasisJ322N11D20At0
import Unified.Joint104.ScanBasisJ322N11D20At1
import Unified.Joint104.ScanBasisJ322P13D20At0
import Unified.Joint104.ScanBasisJ322P13D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1112
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[88]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[88]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1112
namespace Joint104.Literal.AngularCompletion.Entry1112
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N11D20B0.xs ++ BasisJ322N11D20B32.xs ++ BasisJ322N11D20B64.xs ++ BasisJ322N11D20B96.xs ++ BasisJ322N11D20B128.xs ++ BasisJ322N11D20B160.xs ++ BasisJ322N11D20B192.xs ++ BasisJ322N11D20B224.xs ++ BasisJ322N11D20B256.xs ++ BasisJ322N11D20B288.xs ++ BasisJ322N11D20B320.xs ++ BasisJ322N11D20B352.xs ++ BasisJ322N11D20B384.xs ++ BasisJ322N11D20B416.xs ++ BasisJ322N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N11D20B0.proved BasisJ322N11D20B32.proved) BasisJ322N11D20B64.proved) BasisJ322N11D20B96.proved) BasisJ322N11D20B128.proved) BasisJ322N11D20B160.proved) BasisJ322N11D20B192.proved) BasisJ322N11D20B224.proved) BasisJ322N11D20B256.proved) BasisJ322N11D20B288.proved) BasisJ322N11D20B320.proved) BasisJ322N11D20B352.proved) BasisJ322N11D20B384.proved) BasisJ322N11D20B416.proved) BasisJ322N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1112

namespace Joint104.Literal.AngularCompletion.Entry1112
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(104238136457368663, 2633624715099138)]
def process := scan 0 226 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1112

namespace Joint104.Literal.AngularCompletion.Entry1112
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
end Joint104.Literal.AngularCompletion.Entry1112
namespace Joint104.Literal.AngularCompletion.Entry1112
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 88 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1112

namespace Joint104.Literal.AngularCompletion.Entry1113
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[89]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[89]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1113
namespace Joint104.Literal.AngularCompletion.Entry1113
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N11D20B0.xs ++ BasisJ322N11D20B32.xs ++ BasisJ322N11D20B64.xs ++ BasisJ322N11D20B96.xs ++ BasisJ322N11D20B128.xs ++ BasisJ322N11D20B160.xs ++ BasisJ322N11D20B192.xs ++ BasisJ322N11D20B224.xs ++ BasisJ322N11D20B256.xs ++ BasisJ322N11D20B288.xs ++ BasisJ322N11D20B320.xs ++ BasisJ322N11D20B352.xs ++ BasisJ322N11D20B384.xs ++ BasisJ322N11D20B416.xs ++ BasisJ322N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N11D20B0.proved BasisJ322N11D20B32.proved) BasisJ322N11D20B64.proved) BasisJ322N11D20B96.proved) BasisJ322N11D20B128.proved) BasisJ322N11D20B160.proved) BasisJ322N11D20B192.proved) BasisJ322N11D20B224.proved) BasisJ322N11D20B256.proved) BasisJ322N11D20B288.proved) BasisJ322N11D20B320.proved) BasisJ322N11D20B352.proved) BasisJ322N11D20B384.proved) BasisJ322N11D20B416.proved) BasisJ322N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1113

namespace Joint104.Literal.AngularCompletion.Entry1113
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(101625589738842197, 1862898592926412)]
def process := scan 0 226 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1113

namespace Joint104.Literal.AngularCompletion.Entry1113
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
end Joint104.Literal.AngularCompletion.Entry1113
namespace Joint104.Literal.AngularCompletion.Entry1113
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 89 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1113

namespace Joint104.Literal.AngularCompletion.Entry1114
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[90]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[90]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1114
namespace Joint104.Literal.AngularCompletion.Entry1114
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N11D20B0.xs ++ BasisJ322N11D20B32.xs ++ BasisJ322N11D20B64.xs ++ BasisJ322N11D20B96.xs ++ BasisJ322N11D20B128.xs ++ BasisJ322N11D20B160.xs ++ BasisJ322N11D20B192.xs ++ BasisJ322N11D20B224.xs ++ BasisJ322N11D20B256.xs ++ BasisJ322N11D20B288.xs ++ BasisJ322N11D20B320.xs ++ BasisJ322N11D20B352.xs ++ BasisJ322N11D20B384.xs ++ BasisJ322N11D20B416.xs ++ BasisJ322N11D20B448.xs ++ BasisJ322N11D20B480.xs ++ BasisJ322N11D20B512.xs ++ BasisJ322N11D20B544.xs ++ BasisJ322N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N11D20B0.proved BasisJ322N11D20B32.proved) BasisJ322N11D20B64.proved) BasisJ322N11D20B96.proved) BasisJ322N11D20B128.proved) BasisJ322N11D20B160.proved) BasisJ322N11D20B192.proved) BasisJ322N11D20B224.proved) BasisJ322N11D20B256.proved) BasisJ322N11D20B288.proved) BasisJ322N11D20B320.proved) BasisJ322N11D20B352.proved) BasisJ322N11D20B384.proved) BasisJ322N11D20B416.proved) BasisJ322N11D20B448.proved) BasisJ322N11D20B480.proved) BasisJ322N11D20B512.proved) BasisJ322N11D20B544.proved) BasisJ322N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1114

namespace Joint104.Literal.AngularCompletion.Entry1114
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1750822363893193, 5431016629164731)]
def process := scan 0 232 51 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1114

namespace Joint104.Literal.AngularCompletion.Entry1114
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
end Joint104.Literal.AngularCompletion.Entry1114
namespace Joint104.Literal.AngularCompletion.Entry1114
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 90 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1114

namespace Joint104.Literal.AngularCompletion.Entry1115
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[91]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[91]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1115
namespace Joint104.Literal.AngularCompletion.Entry1115
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P13D20B0.xs ++ BasisJ322P13D20B32.xs ++ BasisJ322P13D20B64.xs ++ BasisJ322P13D20B96.xs ++ BasisJ322P13D20B128.xs ++ BasisJ322P13D20B160.xs ++ BasisJ322P13D20B192.xs ++ BasisJ322P13D20B224.xs ++ BasisJ322P13D20B256.xs ++ BasisJ322P13D20B288.xs ++ BasisJ322P13D20B320.xs ++ BasisJ322P13D20B352.xs ++ BasisJ322P13D20B384.xs ++ BasisJ322P13D20B416.xs ++ BasisJ322P13D20B448.xs ++ BasisJ322P13D20B480.xs ++ BasisJ322P13D20B512.xs ++ BasisJ322P13D20B544.xs ++ BasisJ322P13D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P13D20B0.proved BasisJ322P13D20B32.proved) BasisJ322P13D20B64.proved) BasisJ322P13D20B96.proved) BasisJ322P13D20B128.proved) BasisJ322P13D20B160.proved) BasisJ322P13D20B192.proved) BasisJ322P13D20B224.proved) BasisJ322P13D20B256.proved) BasisJ322P13D20B288.proved) BasisJ322P13D20B320.proved) BasisJ322P13D20B352.proved) BasisJ322P13D20B384.proved) BasisJ322P13D20B416.proved) BasisJ322P13D20B448.proved) BasisJ322P13D20B480.proved) BasisJ322P13D20B512.proved) BasisJ322P13D20B544.proved) BasisJ322P13D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1115

namespace Joint104.Literal.AngularCompletion.Entry1115
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1656938860177468, 2519554131016016)]
def process := scan 0 232 51 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1115

namespace Joint104.Literal.AngularCompletion.Entry1115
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
end Joint104.Literal.AngularCompletion.Entry1115
namespace Joint104.Literal.AngularCompletion.Entry1115
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 91 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1115

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1112 : Run Joint104.Angular.Entries08 Angular.bounds08 88 4 :=
  (chain (chain (one Entry1112.correct) (one Entry1113.correct)) (chain (one Entry1114.correct) (one Entry1115.correct)))
#print axioms run1112
end Joint104.Literal.AngularCompletion
