import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0N7D25At0
import Unified.Joint104.ScanBasisJ0N9D25At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry56
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[56]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[56]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry56
namespace Joint104.Literal.AngularCompletion.Entry56
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N7D25B0.xs ++ BasisJ0N7D25B32.xs ++ BasisJ0N7D25B64.xs ++ BasisJ0N7D25B96.xs ++ BasisJ0N7D25B128.xs ++ BasisJ0N7D25B160.xs ++ BasisJ0N7D25B192.xs ++ BasisJ0N7D25B224.xs ++ BasisJ0N7D25B256.xs ++ BasisJ0N7D25B288.xs ++ BasisJ0N7D25B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N7D25B0.proved BasisJ0N7D25B32.proved) BasisJ0N7D25B64.proved) BasisJ0N7D25B96.proved) BasisJ0N7D25B128.proved) BasisJ0N7D25B160.proved) BasisJ0N7D25B192.proved) BasisJ0N7D25B224.proved) BasisJ0N7D25B256.proved) BasisJ0N7D25B288.proved) BasisJ0N7D25B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry56

namespace Joint104.Literal.AngularCompletion.Entry56
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(116386589269154214, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry56

namespace Joint104.Literal.AngularCompletion.Entry56
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent (fun _ => 0) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun h => False.elim ((by decide +kernel : ¬ 0 < angle.j) h),?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) (fun _ => 0)
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry56
namespace Joint104.Literal.AngularCompletion.Entry56
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 56 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry56

namespace Joint104.Literal.AngularCompletion.Entry57
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[57]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[57]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry57
namespace Joint104.Literal.AngularCompletion.Entry57
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs ++ BasisJ0N9D25B320.xs ++ BasisJ0N9D25B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) BasisJ0N9D25B320.proved) BasisJ0N9D25B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry57

namespace Joint104.Literal.AngularCompletion.Entry57
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(29333614720547231, 0)]
def process := scan 0 228 55 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry57

namespace Joint104.Literal.AngularCompletion.Entry57
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent (fun _ => 0) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun h => False.elim ((by decide +kernel : ¬ 0 < angle.j) h),?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) (fun _ => 0)
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry57
namespace Joint104.Literal.AngularCompletion.Entry57
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 57 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry57

namespace Joint104.Literal.AngularCompletion.Entry58
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[58]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[58]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry58
namespace Joint104.Literal.AngularCompletion.Entry58
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs ++ BasisJ0N9D25B320.xs ++ BasisJ0N9D25B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) BasisJ0N9D25B320.proved) BasisJ0N9D25B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry58

namespace Joint104.Literal.AngularCompletion.Entry58
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(18993799790193116, 0)]
def process := scan 0 229 55 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry58

namespace Joint104.Literal.AngularCompletion.Entry58
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent (fun _ => 0) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun h => False.elim ((by decide +kernel : ¬ 0 < angle.j) h),?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) (fun _ => 0)
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry58
namespace Joint104.Literal.AngularCompletion.Entry58
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 58 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry58

namespace Joint104.Literal.AngularCompletion.Entry59
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[59]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[59]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry59
namespace Joint104.Literal.AngularCompletion.Entry59
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs ++ BasisJ0N9D25B320.xs ++ BasisJ0N9D25B352.xs ++ BasisJ0N9D25B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) BasisJ0N9D25B320.proved) BasisJ0N9D25B352.proved) BasisJ0N9D25B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry59

namespace Joint104.Literal.AngularCompletion.Entry59
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(12779730896205230, 0)]
def process := scan 0 230 54 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry59

namespace Joint104.Literal.AngularCompletion.Entry59
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent (fun _ => 0) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun h => False.elim ((by decide +kernel : ¬ 0 < angle.j) h),?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) (fun _ => 0)
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry59
namespace Joint104.Literal.AngularCompletion.Entry59
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 59 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry59

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run56 : Run Joint104.Angular.Entries00 Angular.bounds00 56 4 :=
  (chain (chain (one Entry56.correct) (one Entry57.correct)) (chain (one Entry58.correct) (one Entry59.correct)))
#print axioms run56
end Joint104.Literal.AngularCompletion
