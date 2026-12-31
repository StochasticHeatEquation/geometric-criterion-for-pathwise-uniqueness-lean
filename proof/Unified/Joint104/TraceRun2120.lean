import Unified.Joint104.Knots435
import Unified.Joint104.Ranges16
import Unified.Joint104.ScanBasisJ435N11D20At0
import Unified.Joint104.ScanBasisJ435N11D20At1
import Unified.Joint104.ScanBasisJ435N19D20At0
import Unified.Joint104.ScanBasisJ435P5D2At0
import Unified.Joint104.ScanBasisJ435P5D2At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry2120
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[72]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[72]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2120
namespace Joint104.Literal.AngularCompletion.Entry2120
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N11D20B0.xs ++ BasisJ435N11D20B32.xs ++ BasisJ435N11D20B64.xs ++ BasisJ435N11D20B96.xs ++ BasisJ435N11D20B128.xs ++ BasisJ435N11D20B160.xs ++ BasisJ435N11D20B192.xs ++ BasisJ435N11D20B224.xs ++ BasisJ435N11D20B256.xs ++ BasisJ435N11D20B288.xs ++ BasisJ435N11D20B320.xs ++ BasisJ435N11D20B352.xs ++ BasisJ435N11D20B384.xs ++ BasisJ435N11D20B416.xs ++ BasisJ435N11D20B448.xs ++ BasisJ435N11D20B480.xs ++ BasisJ435N11D20B512.xs ++ BasisJ435N11D20B544.xs ++ BasisJ435N11D20B576.xs ++ BasisJ435N11D20B608.xs ++ BasisJ435N11D20B640.xs ++ BasisJ435N11D20B672.xs ++ BasisJ435N11D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N11D20B0.proved BasisJ435N11D20B32.proved) BasisJ435N11D20B64.proved) BasisJ435N11D20B96.proved) BasisJ435N11D20B128.proved) BasisJ435N11D20B160.proved) BasisJ435N11D20B192.proved) BasisJ435N11D20B224.proved) BasisJ435N11D20B256.proved) BasisJ435N11D20B288.proved) BasisJ435N11D20B320.proved) BasisJ435N11D20B352.proved) BasisJ435N11D20B384.proved) BasisJ435N11D20B416.proved) BasisJ435N11D20B448.proved) BasisJ435N11D20B480.proved) BasisJ435N11D20B512.proved) BasisJ435N11D20B544.proved) BasisJ435N11D20B576.proved) BasisJ435N11D20B608.proved) BasisJ435N11D20B640.proved) BasisJ435N11D20B672.proved) BasisJ435N11D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2120

namespace Joint104.Literal.AngularCompletion.Entry2120
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1041447710986243, 10965479764942808)]
def process := scan 0 233 50 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 50 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2120

namespace Joint104.Literal.AngularCompletion.Entry2120
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2120
namespace Joint104.Literal.AngularCompletion.Entry2120
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 72 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2120

namespace Joint104.Literal.AngularCompletion.Entry2121
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[73]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[73]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2121
namespace Joint104.Literal.AngularCompletion.Entry2121
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P5D2B0.xs ++ BasisJ435P5D2B32.xs ++ BasisJ435P5D2B64.xs ++ BasisJ435P5D2B96.xs ++ BasisJ435P5D2B128.xs ++ BasisJ435P5D2B160.xs ++ BasisJ435P5D2B192.xs ++ BasisJ435P5D2B224.xs ++ BasisJ435P5D2B256.xs ++ BasisJ435P5D2B288.xs ++ BasisJ435P5D2B320.xs ++ BasisJ435P5D2B352.xs ++ BasisJ435P5D2B384.xs ++ BasisJ435P5D2B416.xs ++ BasisJ435P5D2B448.xs ++ BasisJ435P5D2B480.xs ++ BasisJ435P5D2B512.xs ++ BasisJ435P5D2B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P5D2B0.proved BasisJ435P5D2B32.proved) BasisJ435P5D2B64.proved) BasisJ435P5D2B96.proved) BasisJ435P5D2B128.proved) BasisJ435P5D2B160.proved) BasisJ435P5D2B192.proved) BasisJ435P5D2B224.proved) BasisJ435P5D2B256.proved) BasisJ435P5D2B288.proved) BasisJ435P5D2B320.proved) BasisJ435P5D2B352.proved) BasisJ435P5D2B384.proved) BasisJ435P5D2B416.proved) BasisJ435P5D2B448.proved) BasisJ435P5D2B480.proved) BasisJ435P5D2B512.proved) BasisJ435P5D2B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2121

namespace Joint104.Literal.AngularCompletion.Entry2121
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(132026301345992190, 6677108059500456)]
def process := scan 0 226 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2121

namespace Joint104.Literal.AngularCompletion.Entry2121
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2121
namespace Joint104.Literal.AngularCompletion.Entry2121
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 73 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2121

namespace Joint104.Literal.AngularCompletion.Entry2122
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[74]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[74]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2122
namespace Joint104.Literal.AngularCompletion.Entry2122
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N19D20B0.xs ++ BasisJ435N19D20B32.xs ++ BasisJ435N19D20B64.xs ++ BasisJ435N19D20B96.xs ++ BasisJ435N19D20B128.xs ++ BasisJ435N19D20B160.xs ++ BasisJ435N19D20B192.xs ++ BasisJ435N19D20B224.xs ++ BasisJ435N19D20B256.xs ++ BasisJ435N19D20B288.xs ++ BasisJ435N19D20B320.xs ++ BasisJ435N19D20B352.xs ++ BasisJ435N19D20B384.xs ++ BasisJ435N19D20B416.xs ++ BasisJ435N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N19D20B0.proved BasisJ435N19D20B32.proved) BasisJ435N19D20B64.proved) BasisJ435N19D20B96.proved) BasisJ435N19D20B128.proved) BasisJ435N19D20B160.proved) BasisJ435N19D20B192.proved) BasisJ435N19D20B224.proved) BasisJ435N19D20B256.proved) BasisJ435N19D20B288.proved) BasisJ435N19D20B320.proved) BasisJ435N19D20B352.proved) BasisJ435N19D20B384.proved) BasisJ435N19D20B416.proved) BasisJ435N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2122

namespace Joint104.Literal.AngularCompletion.Entry2122
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72656438454856374, 236665082379773)]
def process := scan 0 228 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2122

namespace Joint104.Literal.AngularCompletion.Entry2122
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2122
namespace Joint104.Literal.AngularCompletion.Entry2122
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 74 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2122

namespace Joint104.Literal.AngularCompletion.Entry2123
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[75]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[75]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2123
namespace Joint104.Literal.AngularCompletion.Entry2123
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N19D20B0.xs ++ BasisJ435N19D20B32.xs ++ BasisJ435N19D20B64.xs ++ BasisJ435N19D20B96.xs ++ BasisJ435N19D20B128.xs ++ BasisJ435N19D20B160.xs ++ BasisJ435N19D20B192.xs ++ BasisJ435N19D20B224.xs ++ BasisJ435N19D20B256.xs ++ BasisJ435N19D20B288.xs ++ BasisJ435N19D20B320.xs ++ BasisJ435N19D20B352.xs ++ BasisJ435N19D20B384.xs ++ BasisJ435N19D20B416.xs ++ BasisJ435N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N19D20B0.proved BasisJ435N19D20B32.proved) BasisJ435N19D20B64.proved) BasisJ435N19D20B96.proved) BasisJ435N19D20B128.proved) BasisJ435N19D20B160.proved) BasisJ435N19D20B192.proved) BasisJ435N19D20B224.proved) BasisJ435N19D20B256.proved) BasisJ435N19D20B288.proved) BasisJ435N19D20B320.proved) BasisJ435N19D20B352.proved) BasisJ435N19D20B384.proved) BasisJ435N19D20B416.proved) BasisJ435N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2123

namespace Joint104.Literal.AngularCompletion.Entry2123
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(116249291947495845, 2019761656061704)]
def process := scan 0 226 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2123

namespace Joint104.Literal.AngularCompletion.Entry2123
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2123
namespace Joint104.Literal.AngularCompletion.Entry2123
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 75 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2123

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run2120 : Run Joint104.Angular.Entries16 Angular.bounds16 72 4 :=
  (chain (chain (one Entry2120.correct) (one Entry2121.correct)) (chain (one Entry2122.correct) (one Entry2123.correct)))
#print axioms run2120
end Joint104.Literal.AngularCompletion
