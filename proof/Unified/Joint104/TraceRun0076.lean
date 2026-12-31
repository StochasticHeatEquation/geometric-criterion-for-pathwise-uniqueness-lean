import Unified.Joint104.Knots110
import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ110N11D20At0
import Unified.Joint104.ScanBasisJ110P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry76
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[76]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[76]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry76
namespace Joint104.Literal.AngularCompletion.Entry76
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N11D20B0.xs ++ BasisJ110N11D20B32.xs ++ BasisJ110N11D20B64.xs ++ BasisJ110N11D20B96.xs ++ BasisJ110N11D20B128.xs ++ BasisJ110N11D20B160.xs ++ BasisJ110N11D20B192.xs ++ BasisJ110N11D20B224.xs ++ BasisJ110N11D20B256.xs ++ BasisJ110N11D20B288.xs ++ BasisJ110N11D20B320.xs ++ BasisJ110N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N11D20B0.proved BasisJ110N11D20B32.proved) BasisJ110N11D20B64.proved) BasisJ110N11D20B96.proved) BasisJ110N11D20B128.proved) BasisJ110N11D20B160.proved) BasisJ110N11D20B192.proved) BasisJ110N11D20B224.proved) BasisJ110N11D20B256.proved) BasisJ110N11D20B288.proved) BasisJ110N11D20B320.proved) BasisJ110N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry76

namespace Joint104.Literal.AngularCompletion.Entry76
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(115984268943554968, 396967527117950)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry76

namespace Joint104.Literal.AngularCompletion.Entry76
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
end Joint104.Literal.AngularCompletion.Entry76
namespace Joint104.Literal.AngularCompletion.Entry76
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 76 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry76

namespace Joint104.Literal.AngularCompletion.Entry77
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[77]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[77]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry77
namespace Joint104.Literal.AngularCompletion.Entry77
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N11D20B0.xs ++ BasisJ110N11D20B32.xs ++ BasisJ110N11D20B64.xs ++ BasisJ110N11D20B96.xs ++ BasisJ110N11D20B128.xs ++ BasisJ110N11D20B160.xs ++ BasisJ110N11D20B192.xs ++ BasisJ110N11D20B224.xs ++ BasisJ110N11D20B256.xs ++ BasisJ110N11D20B288.xs ++ BasisJ110N11D20B320.xs ++ BasisJ110N11D20B352.xs ++ BasisJ110N11D20B384.xs ++ BasisJ110N11D20B416.xs ++ BasisJ110N11D20B448.xs ++ BasisJ110N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N11D20B0.proved BasisJ110N11D20B32.proved) BasisJ110N11D20B64.proved) BasisJ110N11D20B96.proved) BasisJ110N11D20B128.proved) BasisJ110N11D20B160.proved) BasisJ110N11D20B192.proved) BasisJ110N11D20B224.proved) BasisJ110N11D20B256.proved) BasisJ110N11D20B288.proved) BasisJ110N11D20B320.proved) BasisJ110N11D20B352.proved) BasisJ110N11D20B384.proved) BasisJ110N11D20B416.proved) BasisJ110N11D20B448.proved) BasisJ110N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry77

namespace Joint104.Literal.AngularCompletion.Entry77
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1109843981779307, 5189004871343928)]
def process := scan 0 233 50 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 50 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry77

namespace Joint104.Literal.AngularCompletion.Entry77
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
end Joint104.Literal.AngularCompletion.Entry77
namespace Joint104.Literal.AngularCompletion.Entry77
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 77 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry77

namespace Joint104.Literal.AngularCompletion.Entry78
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[78]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[78]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry78
namespace Joint104.Literal.AngularCompletion.Entry78
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P13D20B0.xs ++ BasisJ110P13D20B32.xs ++ BasisJ110P13D20B64.xs ++ BasisJ110P13D20B96.xs ++ BasisJ110P13D20B128.xs ++ BasisJ110P13D20B160.xs ++ BasisJ110P13D20B192.xs ++ BasisJ110P13D20B224.xs ++ BasisJ110P13D20B256.xs ++ BasisJ110P13D20B288.xs ++ BasisJ110P13D20B320.xs ++ BasisJ110P13D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P13D20B0.proved BasisJ110P13D20B32.proved) BasisJ110P13D20B64.proved) BasisJ110P13D20B96.proved) BasisJ110P13D20B128.proved) BasisJ110P13D20B160.proved) BasisJ110P13D20B192.proved) BasisJ110P13D20B224.proved) BasisJ110P13D20B256.proved) BasisJ110P13D20B288.proved) BasisJ110P13D20B320.proved) BasisJ110P13D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry78

namespace Joint104.Literal.AngularCompletion.Entry78
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(121978078731241929, 641998233919450)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry78

namespace Joint104.Literal.AngularCompletion.Entry78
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
end Joint104.Literal.AngularCompletion.Entry78
namespace Joint104.Literal.AngularCompletion.Entry78
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 78 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry78

namespace Joint104.Literal.AngularCompletion.Entry79
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[79]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[79]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry79
namespace Joint104.Literal.AngularCompletion.Entry79
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P13D20B0.xs ++ BasisJ110P13D20B32.xs ++ BasisJ110P13D20B64.xs ++ BasisJ110P13D20B96.xs ++ BasisJ110P13D20B128.xs ++ BasisJ110P13D20B160.xs ++ BasisJ110P13D20B192.xs ++ BasisJ110P13D20B224.xs ++ BasisJ110P13D20B256.xs ++ BasisJ110P13D20B288.xs ++ BasisJ110P13D20B320.xs ++ BasisJ110P13D20B352.xs ++ BasisJ110P13D20B384.xs ++ BasisJ110P13D20B416.xs ++ BasisJ110P13D20B448.xs ++ BasisJ110P13D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P13D20B0.proved BasisJ110P13D20B32.proved) BasisJ110P13D20B64.proved) BasisJ110P13D20B96.proved) BasisJ110P13D20B128.proved) BasisJ110P13D20B160.proved) BasisJ110P13D20B192.proved) BasisJ110P13D20B224.proved) BasisJ110P13D20B256.proved) BasisJ110P13D20B288.proved) BasisJ110P13D20B320.proved) BasisJ110P13D20B352.proved) BasisJ110P13D20B384.proved) BasisJ110P13D20B416.proved) BasisJ110P13D20B448.proved) BasisJ110P13D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry79

namespace Joint104.Literal.AngularCompletion.Entry79
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1056152877990144, 1982472497403922)]
def process := scan 0 233 50 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 50 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry79

namespace Joint104.Literal.AngularCompletion.Entry79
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
end Joint104.Literal.AngularCompletion.Entry79
namespace Joint104.Literal.AngularCompletion.Entry79
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 79 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry79

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run76 : Run Joint104.Angular.Entries00 Angular.bounds00 76 4 :=
  (chain (chain (one Entry76.correct) (one Entry77.correct)) (chain (one Entry78.correct) (one Entry79.correct)))
#print axioms run76
end Joint104.Literal.AngularCompletion
