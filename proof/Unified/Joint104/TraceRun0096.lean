import Unified.Joint104.Knots110
import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ110P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry96
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[96]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[96]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry96
namespace Joint104.Literal.AngularCompletion.Entry96
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry96

namespace Joint104.Literal.AngularCompletion.Entry96
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(76051367924573916, 15339606803695)]
def process := scan 0 225 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry96

namespace Joint104.Literal.AngularCompletion.Entry96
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
end Joint104.Literal.AngularCompletion.Entry96
namespace Joint104.Literal.AngularCompletion.Entry96
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 96 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry96

namespace Joint104.Literal.AngularCompletion.Entry97
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[97]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[97]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry97
namespace Joint104.Literal.AngularCompletion.Entry97
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry97

namespace Joint104.Literal.AngularCompletion.Entry97
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(92953850112119961, 82662604485711)]
def process := scan 0 225 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry97

namespace Joint104.Literal.AngularCompletion.Entry97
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
end Joint104.Literal.AngularCompletion.Entry97
namespace Joint104.Literal.AngularCompletion.Entry97
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 97 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry97

namespace Joint104.Literal.AngularCompletion.Entry98
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[98]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[98]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry98
namespace Joint104.Literal.AngularCompletion.Entry98
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry98

namespace Joint104.Literal.AngularCompletion.Entry98
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(102405782415297650, 192864947624471)]
def process := scan 0 225 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry98

namespace Joint104.Literal.AngularCompletion.Entry98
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
end Joint104.Literal.AngularCompletion.Entry98
namespace Joint104.Literal.AngularCompletion.Entry98
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 98 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry98

namespace Joint104.Literal.AngularCompletion.Entry99
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[99]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[99]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry99
namespace Joint104.Literal.AngularCompletion.Entry99
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry99

namespace Joint104.Literal.AngularCompletion.Entry99
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(114423048477464934, 527485453159281)]
def process := scan 0 225 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry99

namespace Joint104.Literal.AngularCompletion.Entry99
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
end Joint104.Literal.AngularCompletion.Entry99
namespace Joint104.Literal.AngularCompletion.Entry99
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 99 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry99

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run96 : Run Joint104.Angular.Entries00 Angular.bounds00 96 4 :=
  (chain (chain (one Entry96.correct) (one Entry97.correct)) (chain (one Entry98.correct) (one Entry99.correct)))
#print axioms run96
end Joint104.Literal.AngularCompletion
