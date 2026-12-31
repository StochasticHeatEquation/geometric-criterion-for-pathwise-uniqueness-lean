import Unified.Joint104.Knots435
import Unified.Joint104.Ranges16
import Unified.Joint104.ScanBasisJ435P0D1At0
import Unified.Joint104.ScanBasisJ435P0D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry2112
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[64]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[64]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2112
namespace Joint104.Literal.AngularCompletion.Entry2112
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P0D1B0.xs ++ BasisJ435P0D1B32.xs ++ BasisJ435P0D1B64.xs ++ BasisJ435P0D1B96.xs ++ BasisJ435P0D1B128.xs ++ BasisJ435P0D1B160.xs ++ BasisJ435P0D1B192.xs ++ BasisJ435P0D1B224.xs ++ BasisJ435P0D1B256.xs ++ BasisJ435P0D1B288.xs ++ BasisJ435P0D1B320.xs ++ BasisJ435P0D1B352.xs ++ BasisJ435P0D1B384.xs ++ BasisJ435P0D1B416.xs ++ BasisJ435P0D1B448.xs ++ BasisJ435P0D1B480.xs ++ BasisJ435P0D1B512.xs ++ BasisJ435P0D1B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P0D1B0.proved BasisJ435P0D1B32.proved) BasisJ435P0D1B64.proved) BasisJ435P0D1B96.proved) BasisJ435P0D1B128.proved) BasisJ435P0D1B160.proved) BasisJ435P0D1B192.proved) BasisJ435P0D1B224.proved) BasisJ435P0D1B256.proved) BasisJ435P0D1B288.proved) BasisJ435P0D1B320.proved) BasisJ435P0D1B352.proved) BasisJ435P0D1B384.proved) BasisJ435P0D1B416.proved) BasisJ435P0D1B448.proved) BasisJ435P0D1B480.proved) BasisJ435P0D1B512.proved) BasisJ435P0D1B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2112

namespace Joint104.Literal.AngularCompletion.Entry2112
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(75568315333166975, 1132493639472188)]
def process := scan 0 227 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2112

namespace Joint104.Literal.AngularCompletion.Entry2112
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
end Joint104.Literal.AngularCompletion.Entry2112
namespace Joint104.Literal.AngularCompletion.Entry2112
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 64 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2112

namespace Joint104.Literal.AngularCompletion.Entry2113
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[65]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[65]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2113
namespace Joint104.Literal.AngularCompletion.Entry2113
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P0D1B0.xs ++ BasisJ435P0D1B32.xs ++ BasisJ435P0D1B64.xs ++ BasisJ435P0D1B96.xs ++ BasisJ435P0D1B128.xs ++ BasisJ435P0D1B160.xs ++ BasisJ435P0D1B192.xs ++ BasisJ435P0D1B224.xs ++ BasisJ435P0D1B256.xs ++ BasisJ435P0D1B288.xs ++ BasisJ435P0D1B320.xs ++ BasisJ435P0D1B352.xs ++ BasisJ435P0D1B384.xs ++ BasisJ435P0D1B416.xs ++ BasisJ435P0D1B448.xs ++ BasisJ435P0D1B480.xs ++ BasisJ435P0D1B512.xs ++ BasisJ435P0D1B544.xs ++ BasisJ435P0D1B576.xs ++ BasisJ435P0D1B608.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P0D1B0.proved BasisJ435P0D1B32.proved) BasisJ435P0D1B64.proved) BasisJ435P0D1B96.proved) BasisJ435P0D1B128.proved) BasisJ435P0D1B160.proved) BasisJ435P0D1B192.proved) BasisJ435P0D1B224.proved) BasisJ435P0D1B256.proved) BasisJ435P0D1B288.proved) BasisJ435P0D1B320.proved) BasisJ435P0D1B352.proved) BasisJ435P0D1B384.proved) BasisJ435P0D1B416.proved) BasisJ435P0D1B448.proved) BasisJ435P0D1B480.proved) BasisJ435P0D1B512.proved) BasisJ435P0D1B544.proved) BasisJ435P0D1B576.proved) BasisJ435P0D1B608.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2113

namespace Joint104.Literal.AngularCompletion.Entry2113
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(5164730147330824, 2579398600511060)]
def process := scan 0 230 53 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2113

namespace Joint104.Literal.AngularCompletion.Entry2113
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
end Joint104.Literal.AngularCompletion.Entry2113
namespace Joint104.Literal.AngularCompletion.Entry2113
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 65 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2113

namespace Joint104.Literal.AngularCompletion.Entry2114
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[66]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[66]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2114
namespace Joint104.Literal.AngularCompletion.Entry2114
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P0D1B0.xs ++ BasisJ435P0D1B32.xs ++ BasisJ435P0D1B64.xs ++ BasisJ435P0D1B96.xs ++ BasisJ435P0D1B128.xs ++ BasisJ435P0D1B160.xs ++ BasisJ435P0D1B192.xs ++ BasisJ435P0D1B224.xs ++ BasisJ435P0D1B256.xs ++ BasisJ435P0D1B288.xs ++ BasisJ435P0D1B320.xs ++ BasisJ435P0D1B352.xs ++ BasisJ435P0D1B384.xs ++ BasisJ435P0D1B416.xs ++ BasisJ435P0D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P0D1B0.proved BasisJ435P0D1B32.proved) BasisJ435P0D1B64.proved) BasisJ435P0D1B96.proved) BasisJ435P0D1B128.proved) BasisJ435P0D1B160.proved) BasisJ435P0D1B192.proved) BasisJ435P0D1B224.proved) BasisJ435P0D1B256.proved) BasisJ435P0D1B288.proved) BasisJ435P0D1B320.proved) BasisJ435P0D1B352.proved) BasisJ435P0D1B384.proved) BasisJ435P0D1B416.proved) BasisJ435P0D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2114

namespace Joint104.Literal.AngularCompletion.Entry2114
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14411532930904692, 8129927611052236)]
def process := scan 0 228 54 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2114

namespace Joint104.Literal.AngularCompletion.Entry2114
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
end Joint104.Literal.AngularCompletion.Entry2114
namespace Joint104.Literal.AngularCompletion.Entry2114
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 66 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2114

namespace Joint104.Literal.AngularCompletion.Entry2115
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[67]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[67]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2115
namespace Joint104.Literal.AngularCompletion.Entry2115
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P0D1B0.xs ++ BasisJ435P0D1B32.xs ++ BasisJ435P0D1B64.xs ++ BasisJ435P0D1B96.xs ++ BasisJ435P0D1B128.xs ++ BasisJ435P0D1B160.xs ++ BasisJ435P0D1B192.xs ++ BasisJ435P0D1B224.xs ++ BasisJ435P0D1B256.xs ++ BasisJ435P0D1B288.xs ++ BasisJ435P0D1B320.xs ++ BasisJ435P0D1B352.xs ++ BasisJ435P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P0D1B0.proved BasisJ435P0D1B32.proved) BasisJ435P0D1B64.proved) BasisJ435P0D1B96.proved) BasisJ435P0D1B128.proved) BasisJ435P0D1B160.proved) BasisJ435P0D1B192.proved) BasisJ435P0D1B224.proved) BasisJ435P0D1B256.proved) BasisJ435P0D1B288.proved) BasisJ435P0D1B320.proved) BasisJ435P0D1B352.proved) BasisJ435P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2115

namespace Joint104.Literal.AngularCompletion.Entry2115
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823075885350122, 6369434759870422)]
def process := scan 0 227 55 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2115

namespace Joint104.Literal.AngularCompletion.Entry2115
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
end Joint104.Literal.AngularCompletion.Entry2115
namespace Joint104.Literal.AngularCompletion.Entry2115
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 67 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2115

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run2112 : Run Joint104.Angular.Entries16 Angular.bounds16 64 4 :=
  (chain (chain (one Entry2112.correct) (one Entry2113.correct)) (chain (one Entry2114.correct) (one Entry2115.correct)))
#print axioms run2112
end Joint104.Literal.AngularCompletion
