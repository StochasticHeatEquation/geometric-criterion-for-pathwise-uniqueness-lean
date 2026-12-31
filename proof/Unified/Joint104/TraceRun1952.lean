import Unified.Joint104.Knots410
import Unified.Joint104.Ranges15
import Unified.Joint104.ScanBasisJ410N11D20At0
import Unified.Joint104.ScanBasisJ410N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1952
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[32]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[32]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1952
namespace Joint104.Literal.AngularCompletion.Entry1952
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs ++ BasisJ410N19D20B320.xs ++ BasisJ410N19D20B352.xs ++ BasisJ410N19D20B384.xs ++ BasisJ410N19D20B416.xs ++ BasisJ410N19D20B448.xs ++ BasisJ410N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) BasisJ410N19D20B320.proved) BasisJ410N19D20B352.proved) BasisJ410N19D20B384.proved) BasisJ410N19D20B416.proved) BasisJ410N19D20B448.proved) BasisJ410N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1952

namespace Joint104.Literal.AngularCompletion.Entry1952
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(128174080631448001, 1337879134077353)]
def process := scan 0 228 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1952

namespace Joint104.Literal.AngularCompletion.Entry1952
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid410.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots410,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid410.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1952
namespace Joint104.Literal.AngularCompletion.Entry1952
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 32 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1952

namespace Joint104.Literal.AngularCompletion.Entry1953
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[33]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[33]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1953
namespace Joint104.Literal.AngularCompletion.Entry1953
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N11D20B0.xs ++ BasisJ410N11D20B32.xs ++ BasisJ410N11D20B64.xs ++ BasisJ410N11D20B96.xs ++ BasisJ410N11D20B128.xs ++ BasisJ410N11D20B160.xs ++ BasisJ410N11D20B192.xs ++ BasisJ410N11D20B224.xs ++ BasisJ410N11D20B256.xs ++ BasisJ410N11D20B288.xs ++ BasisJ410N11D20B320.xs ++ BasisJ410N11D20B352.xs ++ BasisJ410N11D20B384.xs ++ BasisJ410N11D20B416.xs ++ BasisJ410N11D20B448.xs ++ BasisJ410N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N11D20B0.proved BasisJ410N11D20B32.proved) BasisJ410N11D20B64.proved) BasisJ410N11D20B96.proved) BasisJ410N11D20B128.proved) BasisJ410N11D20B160.proved) BasisJ410N11D20B192.proved) BasisJ410N11D20B224.proved) BasisJ410N11D20B256.proved) BasisJ410N11D20B288.proved) BasisJ410N11D20B320.proved) BasisJ410N11D20B352.proved) BasisJ410N11D20B384.proved) BasisJ410N11D20B416.proved) BasisJ410N11D20B448.proved) BasisJ410N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1953

namespace Joint104.Literal.AngularCompletion.Entry1953
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(26976808022087682, 3026402910300966)]
def process := scan 0 228 55 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1953

namespace Joint104.Literal.AngularCompletion.Entry1953
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid410.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots410,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid410.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1953
namespace Joint104.Literal.AngularCompletion.Entry1953
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 33 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1953

namespace Joint104.Literal.AngularCompletion.Entry1954
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[34]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[34]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1954
namespace Joint104.Literal.AngularCompletion.Entry1954
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1954

namespace Joint104.Literal.AngularCompletion.Entry1954
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(75396393717871782, 219911908158658)]
def process := scan 0 228 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1954

namespace Joint104.Literal.AngularCompletion.Entry1954
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid410.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots410,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid410.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1954
namespace Joint104.Literal.AngularCompletion.Entry1954
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 34 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1954

namespace Joint104.Literal.AngularCompletion.Entry1955
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[35]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[35]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1955
namespace Joint104.Literal.AngularCompletion.Entry1955
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs ++ BasisJ410N19D20B320.xs ++ BasisJ410N19D20B352.xs ++ BasisJ410N19D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) BasisJ410N19D20B320.proved) BasisJ410N19D20B352.proved) BasisJ410N19D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1955

namespace Joint104.Literal.AngularCompletion.Entry1955
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(128174139317681858, 1326742243963908)]
def process := scan 0 228 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1955

namespace Joint104.Literal.AngularCompletion.Entry1955
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid410.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots410,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid410.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1955
namespace Joint104.Literal.AngularCompletion.Entry1955
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 35 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1955

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1952 : Run Joint104.Angular.Entries15 Angular.bounds15 32 4 :=
  (chain (chain (one Entry1952.correct) (one Entry1953.correct)) (chain (one Entry1954.correct) (one Entry1955.correct)))
#print axioms run1952
end Joint104.Literal.AngularCompletion
