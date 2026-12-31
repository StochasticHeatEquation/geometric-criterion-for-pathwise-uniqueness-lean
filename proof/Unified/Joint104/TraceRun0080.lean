import Unified.Joint104.Knots110
import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ110N11D20At0
import Unified.Joint104.ScanBasisJ110P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry80
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[80]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[80]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry80
namespace Joint104.Literal.AngularCompletion.Entry80
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N11D20B0.xs ++ BasisJ110N11D20B32.xs ++ BasisJ110N11D20B64.xs ++ BasisJ110N11D20B96.xs ++ BasisJ110N11D20B128.xs ++ BasisJ110N11D20B160.xs ++ BasisJ110N11D20B192.xs ++ BasisJ110N11D20B224.xs ++ BasisJ110N11D20B256.xs ++ BasisJ110N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N11D20B0.proved BasisJ110N11D20B32.proved) BasisJ110N11D20B64.proved) BasisJ110N11D20B96.proved) BasisJ110N11D20B128.proved) BasisJ110N11D20B160.proved) BasisJ110N11D20B192.proved) BasisJ110N11D20B224.proved) BasisJ110N11D20B256.proved) BasisJ110N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry80

namespace Joint104.Literal.AngularCompletion.Entry80
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(73972962183604824, 10119156202676)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry80

namespace Joint104.Literal.AngularCompletion.Entry80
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
end Joint104.Literal.AngularCompletion.Entry80
namespace Joint104.Literal.AngularCompletion.Entry80
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 80 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry80

namespace Joint104.Literal.AngularCompletion.Entry81
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[81]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[81]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry81
namespace Joint104.Literal.AngularCompletion.Entry81
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N11D20B0.xs ++ BasisJ110N11D20B32.xs ++ BasisJ110N11D20B64.xs ++ BasisJ110N11D20B96.xs ++ BasisJ110N11D20B128.xs ++ BasisJ110N11D20B160.xs ++ BasisJ110N11D20B192.xs ++ BasisJ110N11D20B224.xs ++ BasisJ110N11D20B256.xs ++ BasisJ110N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N11D20B0.proved BasisJ110N11D20B32.proved) BasisJ110N11D20B64.proved) BasisJ110N11D20B96.proved) BasisJ110N11D20B128.proved) BasisJ110N11D20B160.proved) BasisJ110N11D20B192.proved) BasisJ110N11D20B224.proved) BasisJ110N11D20B256.proved) BasisJ110N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry81

namespace Joint104.Literal.AngularCompletion.Entry81
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(101507347634928824, 141129551068876)]
def process := scan 0 225 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry81

namespace Joint104.Literal.AngularCompletion.Entry81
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
end Joint104.Literal.AngularCompletion.Entry81
namespace Joint104.Literal.AngularCompletion.Entry81
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 81 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry81

namespace Joint104.Literal.AngularCompletion.Entry82
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[82]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[82]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry82
namespace Joint104.Literal.AngularCompletion.Entry82
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N11D20B0.xs ++ BasisJ110N11D20B32.xs ++ BasisJ110N11D20B64.xs ++ BasisJ110N11D20B96.xs ++ BasisJ110N11D20B128.xs ++ BasisJ110N11D20B160.xs ++ BasisJ110N11D20B192.xs ++ BasisJ110N11D20B224.xs ++ BasisJ110N11D20B256.xs ++ BasisJ110N11D20B288.xs ++ BasisJ110N11D20B320.xs ++ BasisJ110N11D20B352.xs ++ BasisJ110N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N11D20B0.proved BasisJ110N11D20B32.proved) BasisJ110N11D20B64.proved) BasisJ110N11D20B96.proved) BasisJ110N11D20B128.proved) BasisJ110N11D20B160.proved) BasisJ110N11D20B192.proved) BasisJ110N11D20B224.proved) BasisJ110N11D20B256.proved) BasisJ110N11D20B288.proved) BasisJ110N11D20B320.proved) BasisJ110N11D20B352.proved) BasisJ110N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry82

namespace Joint104.Literal.AngularCompletion.Entry82
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(7859643751623805, 1144034480693152)]
def process := scan 0 230 53 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry82

namespace Joint104.Literal.AngularCompletion.Entry82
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
end Joint104.Literal.AngularCompletion.Entry82
namespace Joint104.Literal.AngularCompletion.Entry82
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 82 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry82

namespace Joint104.Literal.AngularCompletion.Entry83
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[83]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[83]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry83
namespace Joint104.Literal.AngularCompletion.Entry83
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P13D20B0.xs ++ BasisJ110P13D20B32.xs ++ BasisJ110P13D20B64.xs ++ BasisJ110P13D20B96.xs ++ BasisJ110P13D20B128.xs ++ BasisJ110P13D20B160.xs ++ BasisJ110P13D20B192.xs ++ BasisJ110P13D20B224.xs ++ BasisJ110P13D20B256.xs ++ BasisJ110P13D20B288.xs ++ BasisJ110P13D20B320.xs ++ BasisJ110P13D20B352.xs ++ BasisJ110P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P13D20B0.proved BasisJ110P13D20B32.proved) BasisJ110P13D20B64.proved) BasisJ110P13D20B96.proved) BasisJ110P13D20B128.proved) BasisJ110P13D20B160.proved) BasisJ110P13D20B192.proved) BasisJ110P13D20B224.proved) BasisJ110P13D20B256.proved) BasisJ110P13D20B288.proved) BasisJ110P13D20B320.proved) BasisJ110P13D20B352.proved) BasisJ110P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry83

namespace Joint104.Literal.AngularCompletion.Entry83
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(4523527997565284, 4713606805232)]
def process := scan 0 230 53 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry83

namespace Joint104.Literal.AngularCompletion.Entry83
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
end Joint104.Literal.AngularCompletion.Entry83
namespace Joint104.Literal.AngularCompletion.Entry83
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 83 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry83

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run80 : Run Joint104.Angular.Entries00 Angular.bounds00 80 4 :=
  (chain (chain (one Entry80.correct) (one Entry81.correct)) (chain (one Entry82.correct) (one Entry83.correct)))
#print axioms run80
end Joint104.Literal.AngularCompletion
