import Unified.Joint104.Knots435
import Unified.Joint104.Ranges16
import Unified.Joint104.ScanBasisJ435N11D20At0
import Unified.Joint104.ScanBasisJ435N11D20At1
import Unified.Joint104.ScanBasisJ435N19D20At0
import Unified.Joint104.ScanBasisJ435N19D20At1
import Unified.Joint104.ScanBasisJ435P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry2116
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[68]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[68]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2116
namespace Joint104.Literal.AngularCompletion.Entry2116
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P0D1B0.xs ++ BasisJ435P0D1B32.xs ++ BasisJ435P0D1B64.xs ++ BasisJ435P0D1B96.xs ++ BasisJ435P0D1B128.xs ++ BasisJ435P0D1B160.xs ++ BasisJ435P0D1B192.xs ++ BasisJ435P0D1B224.xs ++ BasisJ435P0D1B256.xs ++ BasisJ435P0D1B288.xs ++ BasisJ435P0D1B320.xs ++ BasisJ435P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P0D1B0.proved BasisJ435P0D1B32.proved) BasisJ435P0D1B64.proved) BasisJ435P0D1B96.proved) BasisJ435P0D1B128.proved) BasisJ435P0D1B160.proved) BasisJ435P0D1B192.proved) BasisJ435P0D1B224.proved) BasisJ435P0D1B256.proved) BasisJ435P0D1B288.proved) BasisJ435P0D1B320.proved) BasisJ435P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2116

namespace Joint104.Literal.AngularCompletion.Entry2116
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(57646178027446414, 5295595714259759)]
def process := scan 0 226 56 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2116

namespace Joint104.Literal.AngularCompletion.Entry2116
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
end Joint104.Literal.AngularCompletion.Entry2116
namespace Joint104.Literal.AngularCompletion.Entry2116
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 68 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2116

namespace Joint104.Literal.AngularCompletion.Entry2117
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[69]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[69]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2117
namespace Joint104.Literal.AngularCompletion.Entry2117
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N19D20B0.xs ++ BasisJ435N19D20B32.xs ++ BasisJ435N19D20B64.xs ++ BasisJ435N19D20B96.xs ++ BasisJ435N19D20B128.xs ++ BasisJ435N19D20B160.xs ++ BasisJ435N19D20B192.xs ++ BasisJ435N19D20B224.xs ++ BasisJ435N19D20B256.xs ++ BasisJ435N19D20B288.xs ++ BasisJ435N19D20B320.xs ++ BasisJ435N19D20B352.xs ++ BasisJ435N19D20B384.xs ++ BasisJ435N19D20B416.xs ++ BasisJ435N19D20B448.xs ++ BasisJ435N19D20B480.xs ++ BasisJ435N19D20B512.xs ++ BasisJ435N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N19D20B0.proved BasisJ435N19D20B32.proved) BasisJ435N19D20B64.proved) BasisJ435N19D20B96.proved) BasisJ435N19D20B128.proved) BasisJ435N19D20B160.proved) BasisJ435N19D20B192.proved) BasisJ435N19D20B224.proved) BasisJ435N19D20B256.proved) BasisJ435N19D20B288.proved) BasisJ435N19D20B320.proved) BasisJ435N19D20B352.proved) BasisJ435N19D20B384.proved) BasisJ435N19D20B416.proved) BasisJ435N19D20B448.proved) BasisJ435N19D20B480.proved) BasisJ435N19D20B512.proved) BasisJ435N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2117

namespace Joint104.Literal.AngularCompletion.Entry2117
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(72656411328369111, 308098470401791)]
def process := scan 0 228 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2117

namespace Joint104.Literal.AngularCompletion.Entry2117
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
end Joint104.Literal.AngularCompletion.Entry2117
namespace Joint104.Literal.AngularCompletion.Entry2117
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 69 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2117

namespace Joint104.Literal.AngularCompletion.Entry2118
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[70]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[70]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2118
namespace Joint104.Literal.AngularCompletion.Entry2118
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N19D20B0.xs ++ BasisJ435N19D20B32.xs ++ BasisJ435N19D20B64.xs ++ BasisJ435N19D20B96.xs ++ BasisJ435N19D20B128.xs ++ BasisJ435N19D20B160.xs ++ BasisJ435N19D20B192.xs ++ BasisJ435N19D20B224.xs ++ BasisJ435N19D20B256.xs ++ BasisJ435N19D20B288.xs ++ BasisJ435N19D20B320.xs ++ BasisJ435N19D20B352.xs ++ BasisJ435N19D20B384.xs ++ BasisJ435N19D20B416.xs ++ BasisJ435N19D20B448.xs ++ BasisJ435N19D20B480.xs ++ BasisJ435N19D20B512.xs ++ BasisJ435N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N19D20B0.proved BasisJ435N19D20B32.proved) BasisJ435N19D20B64.proved) BasisJ435N19D20B96.proved) BasisJ435N19D20B128.proved) BasisJ435N19D20B160.proved) BasisJ435N19D20B192.proved) BasisJ435N19D20B224.proved) BasisJ435N19D20B256.proved) BasisJ435N19D20B288.proved) BasisJ435N19D20B320.proved) BasisJ435N19D20B352.proved) BasisJ435N19D20B384.proved) BasisJ435N19D20B416.proved) BasisJ435N19D20B448.proved) BasisJ435N19D20B480.proved) BasisJ435N19D20B512.proved) BasisJ435N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2118

namespace Joint104.Literal.AngularCompletion.Entry2118
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(132471331932616963, 8624646329688822)]
def process := scan 0 226 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2118

namespace Joint104.Literal.AngularCompletion.Entry2118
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
end Joint104.Literal.AngularCompletion.Entry2118
namespace Joint104.Literal.AngularCompletion.Entry2118
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 70 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2118

namespace Joint104.Literal.AngularCompletion.Entry2119
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[71]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[71]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2119
namespace Joint104.Literal.AngularCompletion.Entry2119
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N11D20B0.xs ++ BasisJ435N11D20B32.xs ++ BasisJ435N11D20B64.xs ++ BasisJ435N11D20B96.xs ++ BasisJ435N11D20B128.xs ++ BasisJ435N11D20B160.xs ++ BasisJ435N11D20B192.xs ++ BasisJ435N11D20B224.xs ++ BasisJ435N11D20B256.xs ++ BasisJ435N11D20B288.xs ++ BasisJ435N11D20B320.xs ++ BasisJ435N11D20B352.xs ++ BasisJ435N11D20B384.xs ++ BasisJ435N11D20B416.xs ++ BasisJ435N11D20B448.xs ++ BasisJ435N11D20B480.xs ++ BasisJ435N11D20B512.xs ++ BasisJ435N11D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N11D20B0.proved BasisJ435N11D20B32.proved) BasisJ435N11D20B64.proved) BasisJ435N11D20B96.proved) BasisJ435N11D20B128.proved) BasisJ435N11D20B160.proved) BasisJ435N11D20B192.proved) BasisJ435N11D20B224.proved) BasisJ435N11D20B256.proved) BasisJ435N11D20B288.proved) BasisJ435N11D20B320.proved) BasisJ435N11D20B352.proved) BasisJ435N11D20B384.proved) BasisJ435N11D20B416.proved) BasisJ435N11D20B448.proved) BasisJ435N11D20B480.proved) BasisJ435N11D20B512.proved) BasisJ435N11D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2119

namespace Joint104.Literal.AngularCompletion.Entry2119
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(132419544039610451, 7277265355148632)]
def process := scan 0 226 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2119

namespace Joint104.Literal.AngularCompletion.Entry2119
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
end Joint104.Literal.AngularCompletion.Entry2119
namespace Joint104.Literal.AngularCompletion.Entry2119
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 71 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2119

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run2116 : Run Joint104.Angular.Entries16 Angular.bounds16 68 4 :=
  (chain (chain (one Entry2116.correct) (one Entry2117.correct)) (chain (one Entry2118.correct) (one Entry2119.correct)))
#print axioms run2116
end Joint104.Literal.AngularCompletion
