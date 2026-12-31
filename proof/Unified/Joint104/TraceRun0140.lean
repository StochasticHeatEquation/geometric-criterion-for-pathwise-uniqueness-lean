import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180N11D20At0
import Unified.Joint104.ScanBasisJ180N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry140
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[12]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[12]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry140
namespace Joint104.Literal.AngularCompletion.Entry140
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N19D20B0.xs ++ BasisJ180N19D20B32.xs ++ BasisJ180N19D20B64.xs ++ BasisJ180N19D20B96.xs ++ BasisJ180N19D20B128.xs ++ BasisJ180N19D20B160.xs ++ BasisJ180N19D20B192.xs ++ BasisJ180N19D20B224.xs ++ BasisJ180N19D20B256.xs ++ BasisJ180N19D20B288.xs ++ BasisJ180N19D20B320.xs ++ BasisJ180N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N19D20B0.proved BasisJ180N19D20B32.proved) BasisJ180N19D20B64.proved) BasisJ180N19D20B96.proved) BasisJ180N19D20B128.proved) BasisJ180N19D20B160.proved) BasisJ180N19D20B192.proved) BasisJ180N19D20B224.proved) BasisJ180N19D20B256.proved) BasisJ180N19D20B288.proved) BasisJ180N19D20B320.proved) BasisJ180N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry140

namespace Joint104.Literal.AngularCompletion.Entry140
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(114080008014832252, 261832842593328)]
def process := scan 0 228 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry140

namespace Joint104.Literal.AngularCompletion.Entry140
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry140
namespace Joint104.Literal.AngularCompletion.Entry140
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 12 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry140

namespace Joint104.Literal.AngularCompletion.Entry141
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[13]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[13]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry141
namespace Joint104.Literal.AngularCompletion.Entry141
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N19D20B0.xs ++ BasisJ180N19D20B32.xs ++ BasisJ180N19D20B64.xs ++ BasisJ180N19D20B96.xs ++ BasisJ180N19D20B128.xs ++ BasisJ180N19D20B160.xs ++ BasisJ180N19D20B192.xs ++ BasisJ180N19D20B224.xs ++ BasisJ180N19D20B256.xs ++ BasisJ180N19D20B288.xs ++ BasisJ180N19D20B320.xs ++ BasisJ180N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N19D20B0.proved BasisJ180N19D20B32.proved) BasisJ180N19D20B64.proved) BasisJ180N19D20B96.proved) BasisJ180N19D20B128.proved) BasisJ180N19D20B160.proved) BasisJ180N19D20B192.proved) BasisJ180N19D20B224.proved) BasisJ180N19D20B256.proved) BasisJ180N19D20B288.proved) BasisJ180N19D20B320.proved) BasisJ180N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry141

namespace Joint104.Literal.AngularCompletion.Entry141
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(91263313776419065, 66288677635325)]
def process := scan 0 227 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry141

namespace Joint104.Literal.AngularCompletion.Entry141
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry141
namespace Joint104.Literal.AngularCompletion.Entry141
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 13 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry141

namespace Joint104.Literal.AngularCompletion.Entry142
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[14]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[14]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry142
namespace Joint104.Literal.AngularCompletion.Entry142
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N19D20B0.xs ++ BasisJ180N19D20B32.xs ++ BasisJ180N19D20B64.xs ++ BasisJ180N19D20B96.xs ++ BasisJ180N19D20B128.xs ++ BasisJ180N19D20B160.xs ++ BasisJ180N19D20B192.xs ++ BasisJ180N19D20B224.xs ++ BasisJ180N19D20B256.xs ++ BasisJ180N19D20B288.xs ++ BasisJ180N19D20B320.xs ++ BasisJ180N19D20B352.xs ++ BasisJ180N19D20B384.xs ++ BasisJ180N19D20B416.xs ++ BasisJ180N19D20B448.xs ++ BasisJ180N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N19D20B0.proved BasisJ180N19D20B32.proved) BasisJ180N19D20B64.proved) BasisJ180N19D20B96.proved) BasisJ180N19D20B128.proved) BasisJ180N19D20B160.proved) BasisJ180N19D20B192.proved) BasisJ180N19D20B224.proved) BasisJ180N19D20B256.proved) BasisJ180N19D20B288.proved) BasisJ180N19D20B320.proved) BasisJ180N19D20B352.proved) BasisJ180N19D20B384.proved) BasisJ180N19D20B416.proved) BasisJ180N19D20B448.proved) BasisJ180N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry142

namespace Joint104.Literal.AngularCompletion.Entry142
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(24242060563712676, 88915173816264)]
def process := scan 0 231 55 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry142

namespace Joint104.Literal.AngularCompletion.Entry142
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry142
namespace Joint104.Literal.AngularCompletion.Entry142
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 14 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry142

namespace Joint104.Literal.AngularCompletion.Entry143
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[15]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[15]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry143
namespace Joint104.Literal.AngularCompletion.Entry143
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N11D20B0.xs ++ BasisJ180N11D20B32.xs ++ BasisJ180N11D20B64.xs ++ BasisJ180N11D20B96.xs ++ BasisJ180N11D20B128.xs ++ BasisJ180N11D20B160.xs ++ BasisJ180N11D20B192.xs ++ BasisJ180N11D20B224.xs ++ BasisJ180N11D20B256.xs ++ BasisJ180N11D20B288.xs ++ BasisJ180N11D20B320.xs ++ BasisJ180N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N11D20B0.proved BasisJ180N11D20B32.proved) BasisJ180N11D20B64.proved) BasisJ180N11D20B96.proved) BasisJ180N11D20B128.proved) BasisJ180N11D20B160.proved) BasisJ180N11D20B192.proved) BasisJ180N11D20B224.proved) BasisJ180N11D20B256.proved) BasisJ180N11D20B288.proved) BasisJ180N11D20B320.proved) BasisJ180N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry143

namespace Joint104.Literal.AngularCompletion.Entry143
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(92964469241318134, 435205512344461)]
def process := scan 0 226 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry143

namespace Joint104.Literal.AngularCompletion.Entry143
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry143
namespace Joint104.Literal.AngularCompletion.Entry143
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 15 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry143

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run140 : Run Joint104.Angular.Entries01 Angular.bounds01 12 4 :=
  (chain (chain (one Entry140.correct) (one Entry141.correct)) (chain (one Entry142.correct) (one Entry143.correct)))
#print axioms run140
end Joint104.Literal.AngularCompletion
