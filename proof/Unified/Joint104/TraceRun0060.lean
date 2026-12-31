import Unified.Joint104.Knots110
import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0N9D25At0
import Unified.Joint104.ScanBasisJ110P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry60
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[60]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[60]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry60
namespace Joint104.Literal.AngularCompletion.Entry60
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs ++ BasisJ0N9D25B320.xs ++ BasisJ0N9D25B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) BasisJ0N9D25B320.proved) BasisJ0N9D25B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry60

namespace Joint104.Literal.AngularCompletion.Entry60
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(32677994605893441, 0)]
def process := scan 0 228 55 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry60

namespace Joint104.Literal.AngularCompletion.Entry60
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
end Joint104.Literal.AngularCompletion.Entry60
namespace Joint104.Literal.AngularCompletion.Entry60
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 60 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry60

namespace Joint104.Literal.AngularCompletion.Entry61
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[61]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[61]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry61
namespace Joint104.Literal.AngularCompletion.Entry61
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs ++ BasisJ0N9D25B320.xs ++ BasisJ0N9D25B352.xs ++ BasisJ0N9D25B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) BasisJ0N9D25B320.proved) BasisJ0N9D25B352.proved) BasisJ0N9D25B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry61

namespace Joint104.Literal.AngularCompletion.Entry61
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(21692013945061136, 0)]
def process := scan 0 229 55 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry61

namespace Joint104.Literal.AngularCompletion.Entry61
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
end Joint104.Literal.AngularCompletion.Entry61
namespace Joint104.Literal.AngularCompletion.Entry61
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 61 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry61

namespace Joint104.Literal.AngularCompletion.Entry62
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[62]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[62]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry62
namespace Joint104.Literal.AngularCompletion.Entry62
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs ++ BasisJ0N9D25B320.xs ++ BasisJ0N9D25B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) BasisJ0N9D25B320.proved) BasisJ0N9D25B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry62

namespace Joint104.Literal.AngularCompletion.Entry62
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(19177459305142538, 0)]
def process := scan 0 229 55 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry62

namespace Joint104.Literal.AngularCompletion.Entry62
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
end Joint104.Literal.AngularCompletion.Entry62
namespace Joint104.Literal.AngularCompletion.Entry62
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 62 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry62

namespace Joint104.Literal.AngularCompletion.Entry63
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[63]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[63]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry63
namespace Joint104.Literal.AngularCompletion.Entry63
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs ++ BasisJ110P0D1B320.xs ++ BasisJ110P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) BasisJ110P0D1B320.proved) BasisJ110P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry63

namespace Joint104.Literal.AngularCompletion.Entry63
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(105397236968863466, 144469983015416)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry63

namespace Joint104.Literal.AngularCompletion.Entry63
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid110.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots110,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid110.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry63
namespace Joint104.Literal.AngularCompletion.Entry63
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 63 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry63

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run60 : Run Joint104.Angular.Entries00 Angular.bounds00 60 4 :=
  (chain (chain (one Entry60.correct) (one Entry61.correct)) (chain (one Entry62.correct) (one Entry63.correct)))
#print axioms run60
end Joint104.Literal.AngularCompletion
