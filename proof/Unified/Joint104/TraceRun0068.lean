import Unified.Joint104.Knots110
import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ110P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry68
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[68]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[68]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry68
namespace Joint104.Literal.AngularCompletion.Entry68
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs ++ BasisJ110P0D1B320.xs ++ BasisJ110P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) BasisJ110P0D1B320.proved) BasisJ110P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry68

namespace Joint104.Literal.AngularCompletion.Entry68
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(16438104541389413, 3848543369663196)]
def process := scan 0 228 54 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry68

namespace Joint104.Literal.AngularCompletion.Entry68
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
end Joint104.Literal.AngularCompletion.Entry68
namespace Joint104.Literal.AngularCompletion.Entry68
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 68 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry68

namespace Joint104.Literal.AngularCompletion.Entry69
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[69]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[69]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry69
namespace Joint104.Literal.AngularCompletion.Entry69
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry69

namespace Joint104.Literal.AngularCompletion.Entry69
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(29578151412755434, 1593723673387452)]
def process := scan 0 227 55 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry69

namespace Joint104.Literal.AngularCompletion.Entry69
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
end Joint104.Literal.AngularCompletion.Entry69
namespace Joint104.Literal.AngularCompletion.Entry69
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 69 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry69

namespace Joint104.Literal.AngularCompletion.Entry70
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[70]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[70]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry70
namespace Joint104.Literal.AngularCompletion.Entry70
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry70

namespace Joint104.Literal.AngularCompletion.Entry70
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(127725571006404166, 2045371226569584)]
def process := scan 0 223 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 223 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 223 := both.1
theorem last : terminal angle 223 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry70

namespace Joint104.Literal.AngularCompletion.Entry70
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
end Joint104.Literal.AngularCompletion.Entry70
namespace Joint104.Literal.AngularCompletion.Entry70
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 70 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry70

namespace Joint104.Literal.AngularCompletion.Entry71
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[71]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[71]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry71
namespace Joint104.Literal.AngularCompletion.Entry71
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry71

namespace Joint104.Literal.AngularCompletion.Entry71
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(57646078008277918, 981468037233343)]
def process := scan 0 226 56 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry71

namespace Joint104.Literal.AngularCompletion.Entry71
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
end Joint104.Literal.AngularCompletion.Entry71
namespace Joint104.Literal.AngularCompletion.Entry71
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 71 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry71

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run68 : Run Joint104.Angular.Entries00 Angular.bounds00 68 4 :=
  (chain (chain (one Entry68.correct) (one Entry69.correct)) (chain (one Entry70.correct) (one Entry71.correct)))
#print axioms run68
end Joint104.Literal.AngularCompletion
