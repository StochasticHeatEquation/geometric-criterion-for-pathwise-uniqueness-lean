import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0N11D20At0
import Unified.Joint104.ScanBasisJ0P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry12
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[12]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[12]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry12
namespace Joint104.Literal.AngularCompletion.Entry12
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N11D20B0.xs ++ BasisJ0N11D20B32.xs ++ BasisJ0N11D20B64.xs ++ BasisJ0N11D20B96.xs ++ BasisJ0N11D20B128.xs ++ BasisJ0N11D20B160.xs ++ BasisJ0N11D20B192.xs ++ BasisJ0N11D20B224.xs ++ BasisJ0N11D20B256.xs ++ BasisJ0N11D20B288.xs ++ BasisJ0N11D20B320.xs ++ BasisJ0N11D20B352.xs ++ BasisJ0N11D20B384.xs ++ BasisJ0N11D20B416.xs ++ BasisJ0N11D20B448.xs ++ BasisJ0N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N11D20B0.proved BasisJ0N11D20B32.proved) BasisJ0N11D20B64.proved) BasisJ0N11D20B96.proved) BasisJ0N11D20B128.proved) BasisJ0N11D20B160.proved) BasisJ0N11D20B192.proved) BasisJ0N11D20B224.proved) BasisJ0N11D20B256.proved) BasisJ0N11D20B288.proved) BasisJ0N11D20B320.proved) BasisJ0N11D20B352.proved) BasisJ0N11D20B384.proved) BasisJ0N11D20B416.proved) BasisJ0N11D20B448.proved) BasisJ0N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry12

namespace Joint104.Literal.AngularCompletion.Entry12
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(524301436422014, 0)]
def process := scan 0 235 49 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 49 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry12

namespace Joint104.Literal.AngularCompletion.Entry12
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
end Joint104.Literal.AngularCompletion.Entry12
namespace Joint104.Literal.AngularCompletion.Entry12
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 12 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry12

namespace Joint104.Literal.AngularCompletion.Entry13
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[13]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[13]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry13
namespace Joint104.Literal.AngularCompletion.Entry13
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P13D20B0.xs ++ BasisJ0P13D20B32.xs ++ BasisJ0P13D20B64.xs ++ BasisJ0P13D20B96.xs ++ BasisJ0P13D20B128.xs ++ BasisJ0P13D20B160.xs ++ BasisJ0P13D20B192.xs ++ BasisJ0P13D20B224.xs ++ BasisJ0P13D20B256.xs ++ BasisJ0P13D20B288.xs ++ BasisJ0P13D20B320.xs ++ BasisJ0P13D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P13D20B0.proved BasisJ0P13D20B32.proved) BasisJ0P13D20B64.proved) BasisJ0P13D20B96.proved) BasisJ0P13D20B128.proved) BasisJ0P13D20B160.proved) BasisJ0P13D20B192.proved) BasisJ0P13D20B224.proved) BasisJ0P13D20B256.proved) BasisJ0P13D20B288.proved) BasisJ0P13D20B320.proved) BasisJ0P13D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry13

namespace Joint104.Literal.AngularCompletion.Entry13
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(116423600512380126, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry13

namespace Joint104.Literal.AngularCompletion.Entry13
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
end Joint104.Literal.AngularCompletion.Entry13
namespace Joint104.Literal.AngularCompletion.Entry13
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 13 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry13

namespace Joint104.Literal.AngularCompletion.Entry14
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[14]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[14]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry14
namespace Joint104.Literal.AngularCompletion.Entry14
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0P13D20B0.xs ++ BasisJ0P13D20B32.xs ++ BasisJ0P13D20B64.xs ++ BasisJ0P13D20B96.xs ++ BasisJ0P13D20B128.xs ++ BasisJ0P13D20B160.xs ++ BasisJ0P13D20B192.xs ++ BasisJ0P13D20B224.xs ++ BasisJ0P13D20B256.xs ++ BasisJ0P13D20B288.xs ++ BasisJ0P13D20B320.xs ++ BasisJ0P13D20B352.xs ++ BasisJ0P13D20B384.xs ++ BasisJ0P13D20B416.xs ++ BasisJ0P13D20B448.xs ++ BasisJ0P13D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0P13D20B0.proved BasisJ0P13D20B32.proved) BasisJ0P13D20B64.proved) BasisJ0P13D20B96.proved) BasisJ0P13D20B128.proved) BasisJ0P13D20B160.proved) BasisJ0P13D20B192.proved) BasisJ0P13D20B224.proved) BasisJ0P13D20B256.proved) BasisJ0P13D20B288.proved) BasisJ0P13D20B320.proved) BasisJ0P13D20B352.proved) BasisJ0P13D20B384.proved) BasisJ0P13D20B416.proved) BasisJ0P13D20B448.proved) BasisJ0P13D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry14

namespace Joint104.Literal.AngularCompletion.Entry14
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(502975568504483, 0)]
def process := scan 0 235 49 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 235 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 235 := both.1
theorem last : terminal angle 235 49 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry14

namespace Joint104.Literal.AngularCompletion.Entry14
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
end Joint104.Literal.AngularCompletion.Entry14
namespace Joint104.Literal.AngularCompletion.Entry14
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 14 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry14

namespace Joint104.Literal.AngularCompletion.Entry15
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[15]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[15]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry15
namespace Joint104.Literal.AngularCompletion.Entry15
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N11D20B0.xs ++ BasisJ0N11D20B32.xs ++ BasisJ0N11D20B64.xs ++ BasisJ0N11D20B96.xs ++ BasisJ0N11D20B128.xs ++ BasisJ0N11D20B160.xs ++ BasisJ0N11D20B192.xs ++ BasisJ0N11D20B224.xs ++ BasisJ0N11D20B256.xs ++ BasisJ0N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N11D20B0.proved BasisJ0N11D20B32.proved) BasisJ0N11D20B64.proved) BasisJ0N11D20B96.proved) BasisJ0N11D20B128.proved) BasisJ0N11D20B160.proved) BasisJ0N11D20B192.proved) BasisJ0N11D20B224.proved) BasisJ0N11D20B256.proved) BasisJ0N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry15

namespace Joint104.Literal.AngularCompletion.Entry15
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(97375407814451174, 0)]
def process := scan 0 226 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry15

namespace Joint104.Literal.AngularCompletion.Entry15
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
end Joint104.Literal.AngularCompletion.Entry15
namespace Joint104.Literal.AngularCompletion.Entry15
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 15 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry15

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run12 : Run Joint104.Angular.Entries00 Angular.bounds00 12 4 :=
  (chain (chain (one Entry12.correct) (one Entry13.correct)) (chain (one Entry14.correct) (one Entry15.correct)))
#print axioms run12
end Joint104.Literal.AngularCompletion
