import Unified.Joint104.Knots322
import Unified.Joint104.Ranges08
import Unified.Joint104.ScanBasisJ322N11D20At0
import Unified.Joint104.ScanBasisJ322N19D20At0
import Unified.Joint104.ScanBasisJ322P9D1At0
import Unified.Joint104.ScanBasisJ322P9D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1120
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[96]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[96]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1120
namespace Joint104.Literal.AngularCompletion.Entry1120
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P9D1B0.xs ++ BasisJ322P9D1B32.xs ++ BasisJ322P9D1B64.xs ++ BasisJ322P9D1B96.xs ++ BasisJ322P9D1B128.xs ++ BasisJ322P9D1B160.xs ++ BasisJ322P9D1B192.xs ++ BasisJ322P9D1B224.xs ++ BasisJ322P9D1B256.xs ++ BasisJ322P9D1B288.xs ++ BasisJ322P9D1B320.xs ++ BasisJ322P9D1B352.xs ++ BasisJ322P9D1B384.xs ++ BasisJ322P9D1B416.xs ++ BasisJ322P9D1B448.xs ++ BasisJ322P9D1B480.xs ++ BasisJ322P9D1B512.xs ++ BasisJ322P9D1B544.xs ++ BasisJ322P9D1B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P9D1B0.proved BasisJ322P9D1B32.proved) BasisJ322P9D1B64.proved) BasisJ322P9D1B96.proved) BasisJ322P9D1B128.proved) BasisJ322P9D1B160.proved) BasisJ322P9D1B192.proved) BasisJ322P9D1B224.proved) BasisJ322P9D1B256.proved) BasisJ322P9D1B288.proved) BasisJ322P9D1B320.proved) BasisJ322P9D1B352.proved) BasisJ322P9D1B384.proved) BasisJ322P9D1B416.proved) BasisJ322P9D1B448.proved) BasisJ322P9D1B480.proved) BasisJ322P9D1B512.proved) BasisJ322P9D1B544.proved) BasisJ322P9D1B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1120

namespace Joint104.Literal.AngularCompletion.Entry1120
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1543580851474543, 1302011565884694)]
def process := scan 0 232 51 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1120

namespace Joint104.Literal.AngularCompletion.Entry1120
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
end Joint104.Literal.AngularCompletion.Entry1120
namespace Joint104.Literal.AngularCompletion.Entry1120
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 96 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1120

namespace Joint104.Literal.AngularCompletion.Entry1121
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[97]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[97]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1121
namespace Joint104.Literal.AngularCompletion.Entry1121
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N19D20B0.xs ++ BasisJ322N19D20B32.xs ++ BasisJ322N19D20B64.xs ++ BasisJ322N19D20B96.xs ++ BasisJ322N19D20B128.xs ++ BasisJ322N19D20B160.xs ++ BasisJ322N19D20B192.xs ++ BasisJ322N19D20B224.xs ++ BasisJ322N19D20B256.xs ++ BasisJ322N19D20B288.xs ++ BasisJ322N19D20B320.xs ++ BasisJ322N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N19D20B0.proved BasisJ322N19D20B32.proved) BasisJ322N19D20B64.proved) BasisJ322N19D20B96.proved) BasisJ322N19D20B128.proved) BasisJ322N19D20B160.proved) BasisJ322N19D20B192.proved) BasisJ322N19D20B224.proved) BasisJ322N19D20B256.proved) BasisJ322N19D20B288.proved) BasisJ322N19D20B320.proved) BasisJ322N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1121

namespace Joint104.Literal.AngularCompletion.Entry1121
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(138960342162859986, 1817949347424678)]
def process := scan 0 226 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1121

namespace Joint104.Literal.AngularCompletion.Entry1121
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
end Joint104.Literal.AngularCompletion.Entry1121
namespace Joint104.Literal.AngularCompletion.Entry1121
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 97 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1121

namespace Joint104.Literal.AngularCompletion.Entry1122
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[98]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[98]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1122
namespace Joint104.Literal.AngularCompletion.Entry1122
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N19D20B0.xs ++ BasisJ322N19D20B32.xs ++ BasisJ322N19D20B64.xs ++ BasisJ322N19D20B96.xs ++ BasisJ322N19D20B128.xs ++ BasisJ322N19D20B160.xs ++ BasisJ322N19D20B192.xs ++ BasisJ322N19D20B224.xs ++ BasisJ322N19D20B256.xs ++ BasisJ322N19D20B288.xs ++ BasisJ322N19D20B320.xs ++ BasisJ322N19D20B352.xs ++ BasisJ322N19D20B384.xs ++ BasisJ322N19D20B416.xs ++ BasisJ322N19D20B448.xs ++ BasisJ322N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N19D20B0.proved BasisJ322N19D20B32.proved) BasisJ322N19D20B64.proved) BasisJ322N19D20B96.proved) BasisJ322N19D20B128.proved) BasisJ322N19D20B160.proved) BasisJ322N19D20B192.proved) BasisJ322N19D20B224.proved) BasisJ322N19D20B256.proved) BasisJ322N19D20B288.proved) BasisJ322N19D20B320.proved) BasisJ322N19D20B352.proved) BasisJ322N19D20B384.proved) BasisJ322N19D20B416.proved) BasisJ322N19D20B448.proved) BasisJ322N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1122

namespace Joint104.Literal.AngularCompletion.Entry1122
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(73823434289871922, 109220650068016)]
def process := scan 0 229 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1122

namespace Joint104.Literal.AngularCompletion.Entry1122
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
end Joint104.Literal.AngularCompletion.Entry1122
namespace Joint104.Literal.AngularCompletion.Entry1122
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 98 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1122

namespace Joint104.Literal.AngularCompletion.Entry1123
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[99]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[99]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1123
namespace Joint104.Literal.AngularCompletion.Entry1123
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N11D20B0.xs ++ BasisJ322N11D20B32.xs ++ BasisJ322N11D20B64.xs ++ BasisJ322N11D20B96.xs ++ BasisJ322N11D20B128.xs ++ BasisJ322N11D20B160.xs ++ BasisJ322N11D20B192.xs ++ BasisJ322N11D20B224.xs ++ BasisJ322N11D20B256.xs ++ BasisJ322N11D20B288.xs ++ BasisJ322N11D20B320.xs ++ BasisJ322N11D20B352.xs ++ BasisJ322N11D20B384.xs ++ BasisJ322N11D20B416.xs ++ BasisJ322N11D20B448.xs ++ BasisJ322N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N11D20B0.proved BasisJ322N11D20B32.proved) BasisJ322N11D20B64.proved) BasisJ322N11D20B96.proved) BasisJ322N11D20B128.proved) BasisJ322N11D20B160.proved) BasisJ322N11D20B192.proved) BasisJ322N11D20B224.proved) BasisJ322N11D20B256.proved) BasisJ322N11D20B288.proved) BasisJ322N11D20B320.proved) BasisJ322N11D20B352.proved) BasisJ322N11D20B384.proved) BasisJ322N11D20B416.proved) BasisJ322N11D20B448.proved) BasisJ322N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1123

namespace Joint104.Literal.AngularCompletion.Entry1123
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14006583342954159, 2871707627865435)]
def process := scan 0 229 54 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1123

namespace Joint104.Literal.AngularCompletion.Entry1123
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
end Joint104.Literal.AngularCompletion.Entry1123
namespace Joint104.Literal.AngularCompletion.Entry1123
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 99 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1123

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1120 : Run Joint104.Angular.Entries08 Angular.bounds08 96 4 :=
  (chain (chain (one Entry1120.correct) (one Entry1121.correct)) (chain (one Entry1122.correct) (one Entry1123.correct)))
#print axioms run1120
end Joint104.Literal.AngularCompletion
