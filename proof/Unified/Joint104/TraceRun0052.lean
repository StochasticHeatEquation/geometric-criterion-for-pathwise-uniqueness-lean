import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0N9D25At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry52
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[52]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[52]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry52
namespace Joint104.Literal.AngularCompletion.Entry52
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs ++ BasisJ0N9D25B320.xs ++ BasisJ0N9D25B352.xs ++ BasisJ0N9D25B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) BasisJ0N9D25B320.proved) BasisJ0N9D25B352.proved) BasisJ0N9D25B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry52

namespace Joint104.Literal.AngularCompletion.Entry52
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(22236302980607391, 0)]
def process := scan 0 229 55 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry52

namespace Joint104.Literal.AngularCompletion.Entry52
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
end Joint104.Literal.AngularCompletion.Entry52
namespace Joint104.Literal.AngularCompletion.Entry52
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 52 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry52

namespace Joint104.Literal.AngularCompletion.Entry53
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[53]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[53]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry53
namespace Joint104.Literal.AngularCompletion.Entry53
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs ++ BasisJ0N9D25B320.xs ++ BasisJ0N9D25B352.xs ++ BasisJ0N9D25B384.xs ++ BasisJ0N9D25B416.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) BasisJ0N9D25B320.proved) BasisJ0N9D25B352.proved) BasisJ0N9D25B384.proved) BasisJ0N9D25B416.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry53

namespace Joint104.Literal.AngularCompletion.Entry53
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(15139764543517810, 0)]
def process := scan 0 230 54 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry53

namespace Joint104.Literal.AngularCompletion.Entry53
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
end Joint104.Literal.AngularCompletion.Entry53
namespace Joint104.Literal.AngularCompletion.Entry53
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 53 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry53

namespace Joint104.Literal.AngularCompletion.Entry54
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[54]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[54]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry54
namespace Joint104.Literal.AngularCompletion.Entry54
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry54

namespace Joint104.Literal.AngularCompletion.Entry54
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(39639852320023994, 0)]
def process := scan 0 227 56 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry54

namespace Joint104.Literal.AngularCompletion.Entry54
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
end Joint104.Literal.AngularCompletion.Entry54
namespace Joint104.Literal.AngularCompletion.Entry54
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 54 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry54

namespace Joint104.Literal.AngularCompletion.Entry55
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[55]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[55]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry55
namespace Joint104.Literal.AngularCompletion.Entry55
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N9D25B0.xs ++ BasisJ0N9D25B32.xs ++ BasisJ0N9D25B64.xs ++ BasisJ0N9D25B96.xs ++ BasisJ0N9D25B128.xs ++ BasisJ0N9D25B160.xs ++ BasisJ0N9D25B192.xs ++ BasisJ0N9D25B224.xs ++ BasisJ0N9D25B256.xs ++ BasisJ0N9D25B288.xs ++ BasisJ0N9D25B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N9D25B0.proved BasisJ0N9D25B32.proved) BasisJ0N9D25B64.proved) BasisJ0N9D25B96.proved) BasisJ0N9D25B128.proved) BasisJ0N9D25B160.proved) BasisJ0N9D25B192.proved) BasisJ0N9D25B224.proved) BasisJ0N9D25B256.proved) BasisJ0N9D25B288.proved) BasisJ0N9D25B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry55

namespace Joint104.Literal.AngularCompletion.Entry55
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(47183406378168008, 0)]
def process := scan 0 227 56 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry55

namespace Joint104.Literal.AngularCompletion.Entry55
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
end Joint104.Literal.AngularCompletion.Entry55
namespace Joint104.Literal.AngularCompletion.Entry55
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 55 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry55

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run52 : Run Joint104.Angular.Entries00 Angular.bounds00 52 4 :=
  (chain (chain (one Entry52.correct) (one Entry53.correct)) (chain (one Entry54.correct) (one Entry55.correct)))
#print axioms run52
end Joint104.Literal.AngularCompletion
