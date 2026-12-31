import Unified.Joint104.Knots110
import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ110N11D20At0
import Unified.Joint104.ScanBasisJ110P13D20At0
import Unified.Joint104.ScanBasisJ110P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry84
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[84]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[84]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry84
namespace Joint104.Literal.AngularCompletion.Entry84
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P9D1B0.xs ++ BasisJ110P9D1B32.xs ++ BasisJ110P9D1B64.xs ++ BasisJ110P9D1B96.xs ++ BasisJ110P9D1B128.xs ++ BasisJ110P9D1B160.xs ++ BasisJ110P9D1B192.xs ++ BasisJ110P9D1B224.xs ++ BasisJ110P9D1B256.xs ++ BasisJ110P9D1B288.xs ++ BasisJ110P9D1B320.xs ++ BasisJ110P9D1B352.xs ++ BasisJ110P9D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P9D1B0.proved BasisJ110P9D1B32.proved) BasisJ110P9D1B64.proved) BasisJ110P9D1B96.proved) BasisJ110P9D1B128.proved) BasisJ110P9D1B160.proved) BasisJ110P9D1B192.proved) BasisJ110P9D1B224.proved) BasisJ110P9D1B256.proved) BasisJ110P9D1B288.proved) BasisJ110P9D1B320.proved) BasisJ110P9D1B352.proved) BasisJ110P9D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry84

namespace Joint104.Literal.AngularCompletion.Entry84
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(2465856637663863, 6327407278492)]
def process := scan 0 230 52 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry84

namespace Joint104.Literal.AngularCompletion.Entry84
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
end Joint104.Literal.AngularCompletion.Entry84
namespace Joint104.Literal.AngularCompletion.Entry84
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 84 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry84

namespace Joint104.Literal.AngularCompletion.Entry85
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[85]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[85]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry85
namespace Joint104.Literal.AngularCompletion.Entry85
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N11D20B0.xs ++ BasisJ110N11D20B32.xs ++ BasisJ110N11D20B64.xs ++ BasisJ110N11D20B96.xs ++ BasisJ110N11D20B128.xs ++ BasisJ110N11D20B160.xs ++ BasisJ110N11D20B192.xs ++ BasisJ110N11D20B224.xs ++ BasisJ110N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N11D20B0.proved BasisJ110N11D20B32.proved) BasisJ110N11D20B64.proved) BasisJ110N11D20B96.proved) BasisJ110N11D20B128.proved) BasisJ110N11D20B160.proved) BasisJ110N11D20B192.proved) BasisJ110N11D20B224.proved) BasisJ110N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry85

namespace Joint104.Literal.AngularCompletion.Entry85
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(73973045134628022, 5659755928120)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry85

namespace Joint104.Literal.AngularCompletion.Entry85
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
end Joint104.Literal.AngularCompletion.Entry85
namespace Joint104.Literal.AngularCompletion.Entry85
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 85 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry85

namespace Joint104.Literal.AngularCompletion.Entry86
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[86]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[86]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry86
namespace Joint104.Literal.AngularCompletion.Entry86
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110N11D20B0.xs ++ BasisJ110N11D20B32.xs ++ BasisJ110N11D20B64.xs ++ BasisJ110N11D20B96.xs ++ BasisJ110N11D20B128.xs ++ BasisJ110N11D20B160.xs ++ BasisJ110N11D20B192.xs ++ BasisJ110N11D20B224.xs ++ BasisJ110N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110N11D20B0.proved BasisJ110N11D20B32.proved) BasisJ110N11D20B64.proved) BasisJ110N11D20B96.proved) BasisJ110N11D20B128.proved) BasisJ110N11D20B160.proved) BasisJ110N11D20B192.proved) BasisJ110N11D20B224.proved) BasisJ110N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry86

namespace Joint104.Literal.AngularCompletion.Entry86
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(123791851703935590, 2298256859857782)]
def process := scan 0 224 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry86

namespace Joint104.Literal.AngularCompletion.Entry86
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
end Joint104.Literal.AngularCompletion.Entry86
namespace Joint104.Literal.AngularCompletion.Entry86
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 86 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry86

namespace Joint104.Literal.AngularCompletion.Entry87
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[87]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[87]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry87
namespace Joint104.Literal.AngularCompletion.Entry87
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P13D20B0.xs ++ BasisJ110P13D20B32.xs ++ BasisJ110P13D20B64.xs ++ BasisJ110P13D20B96.xs ++ BasisJ110P13D20B128.xs ++ BasisJ110P13D20B160.xs ++ BasisJ110P13D20B192.xs ++ BasisJ110P13D20B224.xs ++ BasisJ110P13D20B256.xs ++ BasisJ110P13D20B288.xs ++ BasisJ110P13D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P13D20B0.proved BasisJ110P13D20B32.proved) BasisJ110P13D20B64.proved) BasisJ110P13D20B96.proved) BasisJ110P13D20B128.proved) BasisJ110P13D20B160.proved) BasisJ110P13D20B192.proved) BasisJ110P13D20B224.proved) BasisJ110P13D20B256.proved) BasisJ110P13D20B288.proved) BasisJ110P13D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry87

namespace Joint104.Literal.AngularCompletion.Entry87
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(12912805255539591, 224512810519396)]
def process := scan 0 228 54 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry87

namespace Joint104.Literal.AngularCompletion.Entry87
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
end Joint104.Literal.AngularCompletion.Entry87
namespace Joint104.Literal.AngularCompletion.Entry87
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 87 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry87

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run84 : Run Joint104.Angular.Entries00 Angular.bounds00 84 4 :=
  (chain (chain (one Entry84.correct) (one Entry85.correct)) (chain (one Entry86.correct) (one Entry87.correct)))
#print axioms run84
end Joint104.Literal.AngularCompletion
