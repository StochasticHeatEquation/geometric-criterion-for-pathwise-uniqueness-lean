import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry36
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[36]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[36]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry36
namespace Joint104.Literal.AngularCompletion.Entry36
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry36

namespace Joint104.Literal.AngularCompletion.Entry36
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72146368610513003, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry36

namespace Joint104.Literal.AngularCompletion.Entry36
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
end Joint104.Literal.AngularCompletion.Entry36
namespace Joint104.Literal.AngularCompletion.Entry36
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 36 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry36

namespace Joint104.Literal.AngularCompletion.Entry37
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[37]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[37]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry37
namespace Joint104.Literal.AngularCompletion.Entry37
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs ++ BasisJ0P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) BasisJ0P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry37

namespace Joint104.Literal.AngularCompletion.Entry37
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(90239062941271529, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry37

namespace Joint104.Literal.AngularCompletion.Entry37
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
end Joint104.Literal.AngularCompletion.Entry37
namespace Joint104.Literal.AngularCompletion.Entry37
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 37 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry37

namespace Joint104.Literal.AngularCompletion.Entry38
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[38]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[38]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry38
namespace Joint104.Literal.AngularCompletion.Entry38
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs ++ BasisJ0P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) BasisJ0P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry38

namespace Joint104.Literal.AngularCompletion.Entry38
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(114562923884362819, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry38

namespace Joint104.Literal.AngularCompletion.Entry38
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
end Joint104.Literal.AngularCompletion.Entry38
namespace Joint104.Literal.AngularCompletion.Entry38
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 38 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry38

namespace Joint104.Literal.AngularCompletion.Entry39
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[39]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[39]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry39
namespace Joint104.Literal.AngularCompletion.Entry39
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P0D1B0.xs ++ BasisJ0P0D1B32.xs ++ BasisJ0P0D1B64.xs ++ BasisJ0P0D1B96.xs ++ BasisJ0P0D1B128.xs ++ BasisJ0P0D1B160.xs ++ BasisJ0P0D1B192.xs ++ BasisJ0P0D1B224.xs ++ BasisJ0P0D1B256.xs ++ BasisJ0P0D1B288.xs ++ BasisJ0P0D1B320.xs ++ BasisJ0P0D1B352.xs ++ BasisJ0P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P0D1B0.proved BasisJ0P0D1B32.proved) BasisJ0P0D1B64.proved) BasisJ0P0D1B96.proved) BasisJ0P0D1B128.proved) BasisJ0P0D1B160.proved) BasisJ0P0D1B192.proved) BasisJ0P0D1B224.proved) BasisJ0P0D1B256.proved) BasisJ0P0D1B288.proved) BasisJ0P0D1B320.proved) BasisJ0P0D1B352.proved) BasisJ0P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry39

namespace Joint104.Literal.AngularCompletion.Entry39
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(73797728329861593, 0)]
def process := scan 0 228 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry39

namespace Joint104.Literal.AngularCompletion.Entry39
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
end Joint104.Literal.AngularCompletion.Entry39
namespace Joint104.Literal.AngularCompletion.Entry39
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 39 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry39

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run36 : Run Joint104.Angular.Entries00 Angular.bounds00 36 4 :=
  (chain (chain (one Entry36.correct) (one Entry37.correct)) (chain (one Entry38.correct) (one Entry39.correct)))
#print axioms run36
end Joint104.Literal.AngularCompletion
