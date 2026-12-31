import Unified.Joint104.Knots315
import Unified.Joint104.Ranges06
import Unified.Joint104.ScanBasisJ315N19D20At0
import Unified.Joint104.ScanBasisJ315N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry888
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[120]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[120]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry888
namespace Joint104.Literal.AngularCompletion.Entry888
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs ++ BasisJ315N19D20B288.xs ++ BasisJ315N19D20B320.xs ++ BasisJ315N19D20B352.xs ++ BasisJ315N19D20B384.xs ++ BasisJ315N19D20B416.xs ++ BasisJ315N19D20B448.xs ++ BasisJ315N19D20B480.xs ++ BasisJ315N19D20B512.xs ++ BasisJ315N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) BasisJ315N19D20B288.proved) BasisJ315N19D20B320.proved) BasisJ315N19D20B352.proved) BasisJ315N19D20B384.proved) BasisJ315N19D20B416.proved) BasisJ315N19D20B448.proved) BasisJ315N19D20B480.proved) BasisJ315N19D20B512.proved) BasisJ315N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry888

namespace Joint104.Literal.AngularCompletion.Entry888
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(87904853022002584, 729830464351023)]
def process := scan 0 228 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry888

namespace Joint104.Literal.AngularCompletion.Entry888
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry888
namespace Joint104.Literal.AngularCompletion.Entry888
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 120 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry888

namespace Joint104.Literal.AngularCompletion.Entry889
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[121]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[121]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry889
namespace Joint104.Literal.AngularCompletion.Entry889
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs ++ BasisJ315N19D20B288.xs ++ BasisJ315N19D20B320.xs ++ BasisJ315N19D20B352.xs ++ BasisJ315N19D20B384.xs ++ BasisJ315N19D20B416.xs ++ BasisJ315N19D20B448.xs ++ BasisJ315N19D20B480.xs ++ BasisJ315N19D20B512.xs ++ BasisJ315N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) BasisJ315N19D20B288.proved) BasisJ315N19D20B320.proved) BasisJ315N19D20B352.proved) BasisJ315N19D20B384.proved) BasisJ315N19D20B416.proved) BasisJ315N19D20B448.proved) BasisJ315N19D20B480.proved) BasisJ315N19D20B512.proved) BasisJ315N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry889

namespace Joint104.Literal.AngularCompletion.Entry889
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(79590463072474776, 504904007304546)]
def process := scan 0 228 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry889

namespace Joint104.Literal.AngularCompletion.Entry889
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry889
namespace Joint104.Literal.AngularCompletion.Entry889
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 121 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry889

namespace Joint104.Literal.AngularCompletion.Entry890
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[122]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[122]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry890
namespace Joint104.Literal.AngularCompletion.Entry890
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs ++ BasisJ315N19D20B288.xs ++ BasisJ315N19D20B320.xs ++ BasisJ315N19D20B352.xs ++ BasisJ315N19D20B384.xs ++ BasisJ315N19D20B416.xs ++ BasisJ315N19D20B448.xs ++ BasisJ315N19D20B480.xs ++ BasisJ315N19D20B512.xs ++ BasisJ315N19D20B544.xs ++ BasisJ315N19D20B576.xs ++ BasisJ315N19D20B608.xs ++ BasisJ315N19D20B640.xs ++ BasisJ315N19D20B672.xs ++ BasisJ315N19D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) BasisJ315N19D20B288.proved) BasisJ315N19D20B320.proved) BasisJ315N19D20B352.proved) BasisJ315N19D20B384.proved) BasisJ315N19D20B416.proved) BasisJ315N19D20B448.proved) BasisJ315N19D20B480.proved) BasisJ315N19D20B512.proved) BasisJ315N19D20B544.proved) BasisJ315N19D20B576.proved) BasisJ315N19D20B608.proved) BasisJ315N19D20B640.proved) BasisJ315N19D20B672.proved) BasisJ315N19D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry890

namespace Joint104.Literal.AngularCompletion.Entry890
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(583744800927286, 137554247255532)]
def process := scan 0 236 50 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 236 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 236 := both.1
theorem last : terminal angle 236 50 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry890

namespace Joint104.Literal.AngularCompletion.Entry890
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry890
namespace Joint104.Literal.AngularCompletion.Entry890
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 122 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry890

namespace Joint104.Literal.AngularCompletion.Entry891
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries06[123]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds06[123]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry891
namespace Joint104.Literal.AngularCompletion.Entry891
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ315N19D20B0.xs ++ BasisJ315N19D20B32.xs ++ BasisJ315N19D20B64.xs ++ BasisJ315N19D20B96.xs ++ BasisJ315N19D20B128.xs ++ BasisJ315N19D20B160.xs ++ BasisJ315N19D20B192.xs ++ BasisJ315N19D20B224.xs ++ BasisJ315N19D20B256.xs ++ BasisJ315N19D20B288.xs ++ BasisJ315N19D20B320.xs ++ BasisJ315N19D20B352.xs ++ BasisJ315N19D20B384.xs ++ BasisJ315N19D20B416.xs ++ BasisJ315N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ315N19D20B0.proved BasisJ315N19D20B32.proved) BasisJ315N19D20B64.proved) BasisJ315N19D20B96.proved) BasisJ315N19D20B128.proved) BasisJ315N19D20B160.proved) BasisJ315N19D20B192.proved) BasisJ315N19D20B224.proved) BasisJ315N19D20B256.proved) BasisJ315N19D20B288.proved) BasisJ315N19D20B320.proved) BasisJ315N19D20B352.proved) BasisJ315N19D20B384.proved) BasisJ315N19D20B416.proved) BasisJ315N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry891

namespace Joint104.Literal.AngularCompletion.Entry891
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(87904885848017245, 227437172568739)]
def process := scan 0 228 57 points grid315.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry891

namespace Joint104.Literal.AngularCompletion.Entry891
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid315.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots315,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid315.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry891
namespace Joint104.Literal.AngularCompletion.Entry891
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries06 bounds06 123 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry891

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run888 : Run Joint104.Angular.Entries06 Angular.bounds06 120 4 :=
  (chain (chain (one Entry888.correct) (one Entry889.correct)) (chain (one Entry890.correct) (one Entry891.correct)))
#print axioms run888
end Joint104.Literal.AngularCompletion
