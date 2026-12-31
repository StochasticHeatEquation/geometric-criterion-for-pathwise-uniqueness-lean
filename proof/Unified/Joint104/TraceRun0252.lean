import Unified.Joint104.Knots240
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ240N19D20At0
import Unified.Joint104.ScanBasisJ240P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry252
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[124]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[124]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry252
namespace Joint104.Literal.AngularCompletion.Entry252
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry252

namespace Joint104.Literal.AngularCompletion.Entry252
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(73619777983475554, 266662088365458)]
def process := scan 0 224 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry252

namespace Joint104.Literal.AngularCompletion.Entry252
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
end Joint104.Literal.AngularCompletion.Entry252
namespace Joint104.Literal.AngularCompletion.Entry252
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 124 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry252

namespace Joint104.Literal.AngularCompletion.Entry253
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[125]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[125]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry253
namespace Joint104.Literal.AngularCompletion.Entry253
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs ++ BasisJ240P0D1B256.xs ++ BasisJ240P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) BasisJ240P0D1B256.proved) BasisJ240P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry253

namespace Joint104.Literal.AngularCompletion.Entry253
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(57646116031381426, 3346140821725760)]
def process := scan 0 226 56 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry253

namespace Joint104.Literal.AngularCompletion.Entry253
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
end Joint104.Literal.AngularCompletion.Entry253
namespace Joint104.Literal.AngularCompletion.Entry253
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 125 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry253

namespace Joint104.Literal.AngularCompletion.Entry254
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[126]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[126]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry254
namespace Joint104.Literal.AngularCompletion.Entry254
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N19D20B0.xs ++ BasisJ240N19D20B32.xs ++ BasisJ240N19D20B64.xs ++ BasisJ240N19D20B96.xs ++ BasisJ240N19D20B128.xs ++ BasisJ240N19D20B160.xs ++ BasisJ240N19D20B192.xs ++ BasisJ240N19D20B224.xs ++ BasisJ240N19D20B256.xs ++ BasisJ240N19D20B288.xs ++ BasisJ240N19D20B320.xs ++ BasisJ240N19D20B352.xs ++ BasisJ240N19D20B384.xs ++ BasisJ240N19D20B416.xs ++ BasisJ240N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N19D20B0.proved BasisJ240N19D20B32.proved) BasisJ240N19D20B64.proved) BasisJ240N19D20B96.proved) BasisJ240N19D20B128.proved) BasisJ240N19D20B160.proved) BasisJ240N19D20B192.proved) BasisJ240N19D20B224.proved) BasisJ240N19D20B256.proved) BasisJ240N19D20B288.proved) BasisJ240N19D20B320.proved) BasisJ240N19D20B352.proved) BasisJ240N19D20B384.proved) BasisJ240N19D20B416.proved) BasisJ240N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry254

namespace Joint104.Literal.AngularCompletion.Entry254
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(100892046937480137, 238362903727432)]
def process := scan 0 228 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry254

namespace Joint104.Literal.AngularCompletion.Entry254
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
end Joint104.Literal.AngularCompletion.Entry254
namespace Joint104.Literal.AngularCompletion.Entry254
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 126 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry254

namespace Joint104.Literal.AngularCompletion.Entry255
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[127]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[127]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry255
namespace Joint104.Literal.AngularCompletion.Entry255
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N19D20B0.xs ++ BasisJ240N19D20B32.xs ++ BasisJ240N19D20B64.xs ++ BasisJ240N19D20B96.xs ++ BasisJ240N19D20B128.xs ++ BasisJ240N19D20B160.xs ++ BasisJ240N19D20B192.xs ++ BasisJ240N19D20B224.xs ++ BasisJ240N19D20B256.xs ++ BasisJ240N19D20B288.xs ++ BasisJ240N19D20B320.xs ++ BasisJ240N19D20B352.xs ++ BasisJ240N19D20B384.xs ++ BasisJ240N19D20B416.xs ++ BasisJ240N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N19D20B0.proved BasisJ240N19D20B32.proved) BasisJ240N19D20B64.proved) BasisJ240N19D20B96.proved) BasisJ240N19D20B128.proved) BasisJ240N19D20B160.proved) BasisJ240N19D20B192.proved) BasisJ240N19D20B224.proved) BasisJ240N19D20B256.proved) BasisJ240N19D20B288.proved) BasisJ240N19D20B320.proved) BasisJ240N19D20B352.proved) BasisJ240N19D20B384.proved) BasisJ240N19D20B416.proved) BasisJ240N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry255

namespace Joint104.Literal.AngularCompletion.Entry255
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(80712953162122560, 352141399057238)]
def process := scan 0 227 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry255

namespace Joint104.Literal.AngularCompletion.Entry255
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
end Joint104.Literal.AngularCompletion.Entry255
namespace Joint104.Literal.AngularCompletion.Entry255
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 127 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry255

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run252 : Run Joint104.Angular.Entries01 Angular.bounds01 124 4 :=
  (chain (chain (one Entry252.correct) (one Entry253.correct)) (chain (one Entry254.correct) (one Entry255.correct)))
#print axioms run252
end Joint104.Literal.AngularCompletion
