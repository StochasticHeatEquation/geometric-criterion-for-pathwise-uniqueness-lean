import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ0N11D20At0
import Unified.Joint104.ScanBasisJ0N19D20At0
import Unified.Joint104.ScanBasisJ0N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry8
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[8]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[8]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry8
namespace Joint104.Literal.AngularCompletion.Entry8
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N19D20B0.xs ++ BasisJ0N19D20B32.xs ++ BasisJ0N19D20B64.xs ++ BasisJ0N19D20B96.xs ++ BasisJ0N19D20B128.xs ++ BasisJ0N19D20B160.xs ++ BasisJ0N19D20B192.xs ++ BasisJ0N19D20B224.xs ++ BasisJ0N19D20B256.xs ++ BasisJ0N19D20B288.xs ++ BasisJ0N19D20B320.xs ++ BasisJ0N19D20B352.xs ++ BasisJ0N19D20B384.xs ++ BasisJ0N19D20B416.xs ++ BasisJ0N19D20B448.xs ++ BasisJ0N19D20B480.xs ++ BasisJ0N19D20B512.xs ++ BasisJ0N19D20B544.xs ++ BasisJ0N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N19D20B0.proved BasisJ0N19D20B32.proved) BasisJ0N19D20B64.proved) BasisJ0N19D20B96.proved) BasisJ0N19D20B128.proved) BasisJ0N19D20B160.proved) BasisJ0N19D20B192.proved) BasisJ0N19D20B224.proved) BasisJ0N19D20B256.proved) BasisJ0N19D20B288.proved) BasisJ0N19D20B320.proved) BasisJ0N19D20B352.proved) BasisJ0N19D20B384.proved) BasisJ0N19D20B416.proved) BasisJ0N19D20B448.proved) BasisJ0N19D20B480.proved) BasisJ0N19D20B512.proved) BasisJ0N19D20B544.proved) BasisJ0N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry8

namespace Joint104.Literal.AngularCompletion.Entry8
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(149554769917059, 0)]
def process := scan 0 239 48 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 239 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 239 := both.1
theorem last : terminal angle 239 48 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry8

namespace Joint104.Literal.AngularCompletion.Entry8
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
end Joint104.Literal.AngularCompletion.Entry8
namespace Joint104.Literal.AngularCompletion.Entry8
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 8 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry8

namespace Joint104.Literal.AngularCompletion.Entry9
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[9]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[9]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry9
namespace Joint104.Literal.AngularCompletion.Entry9
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N19D20B0.xs ++ BasisJ0N19D20B32.xs ++ BasisJ0N19D20B64.xs ++ BasisJ0N19D20B96.xs ++ BasisJ0N19D20B128.xs ++ BasisJ0N19D20B160.xs ++ BasisJ0N19D20B192.xs ++ BasisJ0N19D20B224.xs ++ BasisJ0N19D20B256.xs ++ BasisJ0N19D20B288.xs ++ BasisJ0N19D20B320.xs ++ BasisJ0N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N19D20B0.proved BasisJ0N19D20B32.proved) BasisJ0N19D20B64.proved) BasisJ0N19D20B96.proved) BasisJ0N19D20B128.proved) BasisJ0N19D20B160.proved) BasisJ0N19D20B192.proved) BasisJ0N19D20B224.proved) BasisJ0N19D20B256.proved) BasisJ0N19D20B288.proved) BasisJ0N19D20B320.proved) BasisJ0N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry9

namespace Joint104.Literal.AngularCompletion.Entry9
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72067128378813603, 0)]
def process := scan 0 228 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry9

namespace Joint104.Literal.AngularCompletion.Entry9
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
end Joint104.Literal.AngularCompletion.Entry9
namespace Joint104.Literal.AngularCompletion.Entry9
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 9 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry9

namespace Joint104.Literal.AngularCompletion.Entry10
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[10]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[10]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry10
namespace Joint104.Literal.AngularCompletion.Entry10
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N11D20B0.xs ++ BasisJ0N11D20B32.xs ++ BasisJ0N11D20B64.xs ++ BasisJ0N11D20B96.xs ++ BasisJ0N11D20B128.xs ++ BasisJ0N11D20B160.xs ++ BasisJ0N11D20B192.xs ++ BasisJ0N11D20B224.xs ++ BasisJ0N11D20B256.xs ++ BasisJ0N11D20B288.xs ++ BasisJ0N11D20B320.xs ++ BasisJ0N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N11D20B0.proved BasisJ0N11D20B32.proved) BasisJ0N11D20B64.proved) BasisJ0N11D20B96.proved) BasisJ0N11D20B128.proved) BasisJ0N11D20B160.proved) BasisJ0N11D20B192.proved) BasisJ0N11D20B224.proved) BasisJ0N11D20B256.proved) BasisJ0N11D20B288.proved) BasisJ0N11D20B320.proved) BasisJ0N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry10

namespace Joint104.Literal.AngularCompletion.Entry10
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(121361341864941247, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry10

namespace Joint104.Literal.AngularCompletion.Entry10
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
end Joint104.Literal.AngularCompletion.Entry10
namespace Joint104.Literal.AngularCompletion.Entry10
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 10 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry10

namespace Joint104.Literal.AngularCompletion.Entry11
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[11]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[11]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry11
namespace Joint104.Literal.AngularCompletion.Entry11
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ0N11D20B0.xs ++ BasisJ0N11D20B32.xs ++ BasisJ0N11D20B64.xs ++ BasisJ0N11D20B96.xs ++ BasisJ0N11D20B128.xs ++ BasisJ0N11D20B160.xs ++ BasisJ0N11D20B192.xs ++ BasisJ0N11D20B224.xs ++ BasisJ0N11D20B256.xs ++ BasisJ0N11D20B288.xs ++ BasisJ0N11D20B320.xs ++ BasisJ0N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ0N11D20B0.proved BasisJ0N11D20B32.proved) BasisJ0N11D20B64.proved) BasisJ0N11D20B96.proved) BasisJ0N11D20B128.proved) BasisJ0N11D20B160.proved) BasisJ0N11D20B192.proved) BasisJ0N11D20B224.proved) BasisJ0N11D20B256.proved) BasisJ0N11D20B288.proved) BasisJ0N11D20B320.proved) BasisJ0N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry11

namespace Joint104.Literal.AngularCompletion.Entry11
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(110338635499858223, 0)]
def process := scan 0 227 57 points (fun _ => 0)
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry11

namespace Joint104.Literal.AngularCompletion.Entry11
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
end Joint104.Literal.AngularCompletion.Entry11
namespace Joint104.Literal.AngularCompletion.Entry11
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 11 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry11

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run8 : Run Joint104.Angular.Entries00 Angular.bounds00 8 4 :=
  (chain (chain (one Entry8.correct) (one Entry9.correct)) (chain (one Entry10.correct) (one Entry11.correct)))
#print axioms run8
end Joint104.Literal.AngularCompletion
