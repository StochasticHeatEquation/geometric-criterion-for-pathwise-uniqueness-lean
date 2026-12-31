import Unified.Joint104.Knots240
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ240P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry248
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[120]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[120]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry248
namespace Joint104.Literal.AngularCompletion.Entry248
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs ++ BasisJ240P0D1B256.xs ++ BasisJ240P0D1B288.xs ++ BasisJ240P0D1B320.xs ++ BasisJ240P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) BasisJ240P0D1B256.proved) BasisJ240P0D1B288.proved) BasisJ240P0D1B320.proved) BasisJ240P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry248

namespace Joint104.Literal.AngularCompletion.Entry248
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(122180907574658935, 2669833239701577)]
def process := scan 0 225 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry248

namespace Joint104.Literal.AngularCompletion.Entry248
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry248
namespace Joint104.Literal.AngularCompletion.Entry248
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 120 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry248

namespace Joint104.Literal.AngularCompletion.Entry249
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[121]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[121]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry249
namespace Joint104.Literal.AngularCompletion.Entry249
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs ++ BasisJ240P0D1B256.xs ++ BasisJ240P0D1B288.xs ++ BasisJ240P0D1B320.xs ++ BasisJ240P0D1B352.xs ++ BasisJ240P0D1B384.xs ++ BasisJ240P0D1B416.xs ++ BasisJ240P0D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) BasisJ240P0D1B256.proved) BasisJ240P0D1B288.proved) BasisJ240P0D1B320.proved) BasisJ240P0D1B352.proved) BasisJ240P0D1B384.proved) BasisJ240P0D1B416.proved) BasisJ240P0D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry249

namespace Joint104.Literal.AngularCompletion.Entry249
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(4801865685450415, 461089656389642)]
def process := scan 0 230 53 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry249

namespace Joint104.Literal.AngularCompletion.Entry249
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry249
namespace Joint104.Literal.AngularCompletion.Entry249
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 121 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry249

namespace Joint104.Literal.AngularCompletion.Entry250
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[122]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[122]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry250
namespace Joint104.Literal.AngularCompletion.Entry250
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs ++ BasisJ240P0D1B256.xs ++ BasisJ240P0D1B288.xs ++ BasisJ240P0D1B320.xs ++ BasisJ240P0D1B352.xs ++ BasisJ240P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) BasisJ240P0D1B256.proved) BasisJ240P0D1B288.proved) BasisJ240P0D1B320.proved) BasisJ240P0D1B352.proved) BasisJ240P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry250

namespace Joint104.Literal.AngularCompletion.Entry250
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(15240568978511118, 7009264694245858)]
def process := scan 0 228 54 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry250

namespace Joint104.Literal.AngularCompletion.Entry250
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry250
namespace Joint104.Literal.AngularCompletion.Entry250
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 122 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry250

namespace Joint104.Literal.AngularCompletion.Entry251
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[123]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[123]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry251
namespace Joint104.Literal.AngularCompletion.Entry251
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs ++ BasisJ240P0D1B256.xs ++ BasisJ240P0D1B288.xs ++ BasisJ240P0D1B320.xs ++ BasisJ240P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) BasisJ240P0D1B256.proved) BasisJ240P0D1B288.proved) BasisJ240P0D1B320.proved) BasisJ240P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry251

namespace Joint104.Literal.AngularCompletion.Entry251
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823040819983074, 4483848779733618)]
def process := scan 0 227 55 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry251

namespace Joint104.Literal.AngularCompletion.Entry251
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry251
namespace Joint104.Literal.AngularCompletion.Entry251
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 123 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry251

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run248 : Run Joint104.Angular.Entries01 Angular.bounds01 120 4 :=
  (chain (chain (one Entry248.correct) (one Entry249.correct)) (chain (one Entry250.correct) (one Entry251.correct)))
#print axioms run248
end Joint104.Literal.AngularCompletion
