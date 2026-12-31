import Unified.Joint104.Knots110
import Unified.Joint104.Ranges00
import Unified.Joint104.ScanBasisJ110P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry100
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[100]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[100]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry100
namespace Joint104.Literal.AngularCompletion.Entry100
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs ++ BasisJ110P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) BasisJ110P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry100

namespace Joint104.Literal.AngularCompletion.Entry100
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74399789363806969, 5726956462619)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry100

namespace Joint104.Literal.AngularCompletion.Entry100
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
end Joint104.Literal.AngularCompletion.Entry100
namespace Joint104.Literal.AngularCompletion.Entry100
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 100 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry100

namespace Joint104.Literal.AngularCompletion.Entry101
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[101]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[101]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry101
namespace Joint104.Literal.AngularCompletion.Entry101
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs ++ BasisJ110P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) BasisJ110P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry101

namespace Joint104.Literal.AngularCompletion.Entry101
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(86532483218892024, 24462497695687)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry101

namespace Joint104.Literal.AngularCompletion.Entry101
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
end Joint104.Literal.AngularCompletion.Entry101
namespace Joint104.Literal.AngularCompletion.Entry101
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 101 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry101

namespace Joint104.Literal.AngularCompletion.Entry102
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[102]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[102]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry102
namespace Joint104.Literal.AngularCompletion.Entry102
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs ++ BasisJ110P0D1B320.xs ++ BasisJ110P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) BasisJ110P0D1B320.proved) BasisJ110P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry102

namespace Joint104.Literal.AngularCompletion.Entry102
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(101936851638119931, 119767042250807)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry102

namespace Joint104.Literal.AngularCompletion.Entry102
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
end Joint104.Literal.AngularCompletion.Entry102
namespace Joint104.Literal.AngularCompletion.Entry102
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 102 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry102

namespace Joint104.Literal.AngularCompletion.Entry103
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries00[103]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds00[103]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry103
namespace Joint104.Literal.AngularCompletion.Entry103
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ110P0D1B0.xs ++ BasisJ110P0D1B32.xs ++ BasisJ110P0D1B64.xs ++ BasisJ110P0D1B96.xs ++ BasisJ110P0D1B128.xs ++ BasisJ110P0D1B160.xs ++ BasisJ110P0D1B192.xs ++ BasisJ110P0D1B224.xs ++ BasisJ110P0D1B256.xs ++ BasisJ110P0D1B288.xs ++ BasisJ110P0D1B320.xs ++ BasisJ110P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ110P0D1B0.proved BasisJ110P0D1B32.proved) BasisJ110P0D1B64.proved) BasisJ110P0D1B96.proved) BasisJ110P0D1B128.proved) BasisJ110P0D1B160.proved) BasisJ110P0D1B192.proved) BasisJ110P0D1B224.proved) BasisJ110P0D1B256.proved) BasisJ110P0D1B288.proved) BasisJ110P0D1B320.proved) BasisJ110P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry103

namespace Joint104.Literal.AngularCompletion.Entry103
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(121596745396819810, 669242579319875)]
def process := scan 0 226 57 points grid110.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry103

namespace Joint104.Literal.AngularCompletion.Entry103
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
end Joint104.Literal.AngularCompletion.Entry103
namespace Joint104.Literal.AngularCompletion.Entry103
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries00 bounds00 103 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry103

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run100 : Run Joint104.Angular.Entries00 Angular.bounds00 100 4 :=
  (chain (chain (one Entry100.correct) (one Entry101.correct)) (chain (one Entry102.correct) (one Entry103.correct)))
#print axioms run100
end Joint104.Literal.AngularCompletion
