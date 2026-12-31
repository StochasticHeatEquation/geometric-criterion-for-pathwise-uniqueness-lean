import Unified.Joint104.Knots435
import Unified.Joint104.Ranges16
import Unified.Joint104.ScanBasisJ435N11D20At0
import Unified.Joint104.ScanBasisJ435N11D20At1
import Unified.Joint104.ScanBasisJ435N19D20At0
import Unified.Joint104.ScanBasisJ435N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry2124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[76]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[76]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2124
namespace Joint104.Literal.AngularCompletion.Entry2124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N19D20B0.xs ++ BasisJ435N19D20B32.xs ++ BasisJ435N19D20B64.xs ++ BasisJ435N19D20B96.xs ++ BasisJ435N19D20B128.xs ++ BasisJ435N19D20B160.xs ++ BasisJ435N19D20B192.xs ++ BasisJ435N19D20B224.xs ++ BasisJ435N19D20B256.xs ++ BasisJ435N19D20B288.xs ++ BasisJ435N19D20B320.xs ++ BasisJ435N19D20B352.xs ++ BasisJ435N19D20B384.xs ++ BasisJ435N19D20B416.xs ++ BasisJ435N19D20B448.xs ++ BasisJ435N19D20B480.xs ++ BasisJ435N19D20B512.xs ++ BasisJ435N19D20B544.xs ++ BasisJ435N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N19D20B0.proved BasisJ435N19D20B32.proved) BasisJ435N19D20B64.proved) BasisJ435N19D20B96.proved) BasisJ435N19D20B128.proved) BasisJ435N19D20B160.proved) BasisJ435N19D20B192.proved) BasisJ435N19D20B224.proved) BasisJ435N19D20B256.proved) BasisJ435N19D20B288.proved) BasisJ435N19D20B320.proved) BasisJ435N19D20B352.proved) BasisJ435N19D20B384.proved) BasisJ435N19D20B416.proved) BasisJ435N19D20B448.proved) BasisJ435N19D20B480.proved) BasisJ435N19D20B512.proved) BasisJ435N19D20B544.proved) BasisJ435N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2124

namespace Joint104.Literal.AngularCompletion.Entry2124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(30879068137944749, 1269412977720584)]
def process := scan 0 230 55 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2124

namespace Joint104.Literal.AngularCompletion.Entry2124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2124
namespace Joint104.Literal.AngularCompletion.Entry2124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 76 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2124

namespace Joint104.Literal.AngularCompletion.Entry2125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[77]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[77]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2125
namespace Joint104.Literal.AngularCompletion.Entry2125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N11D20B0.xs ++ BasisJ435N11D20B32.xs ++ BasisJ435N11D20B64.xs ++ BasisJ435N11D20B96.xs ++ BasisJ435N11D20B128.xs ++ BasisJ435N11D20B160.xs ++ BasisJ435N11D20B192.xs ++ BasisJ435N11D20B224.xs ++ BasisJ435N11D20B256.xs ++ BasisJ435N11D20B288.xs ++ BasisJ435N11D20B320.xs ++ BasisJ435N11D20B352.xs ++ BasisJ435N11D20B384.xs ++ BasisJ435N11D20B416.xs ++ BasisJ435N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N11D20B0.proved BasisJ435N11D20B32.proved) BasisJ435N11D20B64.proved) BasisJ435N11D20B96.proved) BasisJ435N11D20B128.proved) BasisJ435N11D20B160.proved) BasisJ435N11D20B192.proved) BasisJ435N11D20B224.proved) BasisJ435N11D20B256.proved) BasisJ435N11D20B288.proved) BasisJ435N11D20B320.proved) BasisJ435N11D20B352.proved) BasisJ435N11D20B384.proved) BasisJ435N11D20B416.proved) BasisJ435N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2125

namespace Joint104.Literal.AngularCompletion.Entry2125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(128756889903646850, 14657063262267349)]
def process := scan 0 225 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2125

namespace Joint104.Literal.AngularCompletion.Entry2125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2125
namespace Joint104.Literal.AngularCompletion.Entry2125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 77 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2125

namespace Joint104.Literal.AngularCompletion.Entry2126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[78]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[78]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2126
namespace Joint104.Literal.AngularCompletion.Entry2126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N11D20B0.xs ++ BasisJ435N11D20B32.xs ++ BasisJ435N11D20B64.xs ++ BasisJ435N11D20B96.xs ++ BasisJ435N11D20B128.xs ++ BasisJ435N11D20B160.xs ++ BasisJ435N11D20B192.xs ++ BasisJ435N11D20B224.xs ++ BasisJ435N11D20B256.xs ++ BasisJ435N11D20B288.xs ++ BasisJ435N11D20B320.xs ++ BasisJ435N11D20B352.xs ++ BasisJ435N11D20B384.xs ++ BasisJ435N11D20B416.xs ++ BasisJ435N11D20B448.xs ++ BasisJ435N11D20B480.xs ++ BasisJ435N11D20B512.xs ++ BasisJ435N11D20B544.xs ++ BasisJ435N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N11D20B0.proved BasisJ435N11D20B32.proved) BasisJ435N11D20B64.proved) BasisJ435N11D20B96.proved) BasisJ435N11D20B128.proved) BasisJ435N11D20B160.proved) BasisJ435N11D20B192.proved) BasisJ435N11D20B224.proved) BasisJ435N11D20B256.proved) BasisJ435N11D20B288.proved) BasisJ435N11D20B320.proved) BasisJ435N11D20B352.proved) BasisJ435N11D20B384.proved) BasisJ435N11D20B416.proved) BasisJ435N11D20B448.proved) BasisJ435N11D20B480.proved) BasisJ435N11D20B512.proved) BasisJ435N11D20B544.proved) BasisJ435N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2126

namespace Joint104.Literal.AngularCompletion.Entry2126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(6677988181213052, 3964431053693770)]
def process := scan 0 230 53 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2126

namespace Joint104.Literal.AngularCompletion.Entry2126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2126
namespace Joint104.Literal.AngularCompletion.Entry2126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 78 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2126

namespace Joint104.Literal.AngularCompletion.Entry2127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[79]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[79]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2127
namespace Joint104.Literal.AngularCompletion.Entry2127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N19D20B0.xs ++ BasisJ435N19D20B32.xs ++ BasisJ435N19D20B64.xs ++ BasisJ435N19D20B96.xs ++ BasisJ435N19D20B128.xs ++ BasisJ435N19D20B160.xs ++ BasisJ435N19D20B192.xs ++ BasisJ435N19D20B224.xs ++ BasisJ435N19D20B256.xs ++ BasisJ435N19D20B288.xs ++ BasisJ435N19D20B320.xs ++ BasisJ435N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N19D20B0.proved BasisJ435N19D20B32.proved) BasisJ435N19D20B64.proved) BasisJ435N19D20B96.proved) BasisJ435N19D20B128.proved) BasisJ435N19D20B160.proved) BasisJ435N19D20B192.proved) BasisJ435N19D20B224.proved) BasisJ435N19D20B256.proved) BasisJ435N19D20B288.proved) BasisJ435N19D20B320.proved) BasisJ435N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2127

namespace Joint104.Literal.AngularCompletion.Entry2127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72656477621608640, 227183142227789)]
def process := scan 0 228 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2127

namespace Joint104.Literal.AngularCompletion.Entry2127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid435.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots435,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid435.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2127
namespace Joint104.Literal.AngularCompletion.Entry2127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 79 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2127

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run2124 : Run Joint104.Angular.Entries16 Angular.bounds16 76 4 :=
  (chain (chain (one Entry2124.correct) (one Entry2125.correct)) (chain (one Entry2126.correct) (one Entry2127.correct)))
#print axioms run2124
end Joint104.Literal.AngularCompletion
