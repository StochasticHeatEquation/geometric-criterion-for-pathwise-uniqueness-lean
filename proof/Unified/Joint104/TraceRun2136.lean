import Unified.Joint104.Knots435
import Unified.Joint104.Ranges16
import Unified.Joint104.ScanBasisJ435N19D20At0
import Unified.Joint104.ScanBasisJ435P5D2At0
import Unified.Joint104.ScanBasisJ435P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry2136
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[88]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[88]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2136
namespace Joint104.Literal.AngularCompletion.Entry2136
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P9D1B0.xs ++ BasisJ435P9D1B32.xs ++ BasisJ435P9D1B64.xs ++ BasisJ435P9D1B96.xs ++ BasisJ435P9D1B128.xs ++ BasisJ435P9D1B160.xs ++ BasisJ435P9D1B192.xs ++ BasisJ435P9D1B224.xs ++ BasisJ435P9D1B256.xs ++ BasisJ435P9D1B288.xs ++ BasisJ435P9D1B320.xs ++ BasisJ435P9D1B352.xs ++ BasisJ435P9D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P9D1B0.proved BasisJ435P9D1B32.proved) BasisJ435P9D1B64.proved) BasisJ435P9D1B96.proved) BasisJ435P9D1B128.proved) BasisJ435P9D1B160.proved) BasisJ435P9D1B192.proved) BasisJ435P9D1B224.proved) BasisJ435P9D1B256.proved) BasisJ435P9D1B288.proved) BasisJ435P9D1B320.proved) BasisJ435P9D1B352.proved) BasisJ435P9D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2136

namespace Joint104.Literal.AngularCompletion.Entry2136
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(10096303563529201, 1565176187470196)]
def process := scan 0 227 54 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2136

namespace Joint104.Literal.AngularCompletion.Entry2136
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
end Joint104.Literal.AngularCompletion.Entry2136
namespace Joint104.Literal.AngularCompletion.Entry2136
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 88 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2136

namespace Joint104.Literal.AngularCompletion.Entry2137
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[89]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[89]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2137
namespace Joint104.Literal.AngularCompletion.Entry2137
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435N19D20B0.xs ++ BasisJ435N19D20B32.xs ++ BasisJ435N19D20B64.xs ++ BasisJ435N19D20B96.xs ++ BasisJ435N19D20B128.xs ++ BasisJ435N19D20B160.xs ++ BasisJ435N19D20B192.xs ++ BasisJ435N19D20B224.xs ++ BasisJ435N19D20B256.xs ++ BasisJ435N19D20B288.xs ++ BasisJ435N19D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435N19D20B0.proved BasisJ435N19D20B32.proved) BasisJ435N19D20B64.proved) BasisJ435N19D20B96.proved) BasisJ435N19D20B128.proved) BasisJ435N19D20B160.proved) BasisJ435N19D20B192.proved) BasisJ435N19D20B224.proved) BasisJ435N19D20B256.proved) BasisJ435N19D20B288.proved) BasisJ435N19D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2137

namespace Joint104.Literal.AngularCompletion.Entry2137
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(123516449922341309, 1229554475602742)]
def process := scan 0 228 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2137

namespace Joint104.Literal.AngularCompletion.Entry2137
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
end Joint104.Literal.AngularCompletion.Entry2137
namespace Joint104.Literal.AngularCompletion.Entry2137
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 89 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2137

namespace Joint104.Literal.AngularCompletion.Entry2138
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[90]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[90]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2138
namespace Joint104.Literal.AngularCompletion.Entry2138
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P5D2B0.xs ++ BasisJ435P5D2B32.xs ++ BasisJ435P5D2B64.xs ++ BasisJ435P5D2B96.xs ++ BasisJ435P5D2B128.xs ++ BasisJ435P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P5D2B0.proved BasisJ435P5D2B32.proved) BasisJ435P5D2B64.proved) BasisJ435P5D2B96.proved) BasisJ435P5D2B128.proved) BasisJ435P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2138

namespace Joint104.Literal.AngularCompletion.Entry2138
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96313812707991268, 1838877482459882)]
def process := scan 0 222 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2138

namespace Joint104.Literal.AngularCompletion.Entry2138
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
end Joint104.Literal.AngularCompletion.Entry2138
namespace Joint104.Literal.AngularCompletion.Entry2138
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 90 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2138

namespace Joint104.Literal.AngularCompletion.Entry2139
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries16[91]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds16[91]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2139
namespace Joint104.Literal.AngularCompletion.Entry2139
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ435P5D2B0.xs ++ BasisJ435P5D2B32.xs ++ BasisJ435P5D2B64.xs ++ BasisJ435P5D2B96.xs ++ BasisJ435P5D2B128.xs ++ BasisJ435P5D2B160.xs ++ BasisJ435P5D2B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ435P5D2B0.proved BasisJ435P5D2B32.proved) BasisJ435P5D2B64.proved) BasisJ435P5D2B96.proved) BasisJ435P5D2B128.proved) BasisJ435P5D2B160.proved) BasisJ435P5D2B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2139

namespace Joint104.Literal.AngularCompletion.Entry2139
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(102333633781705134, 2251777358634397)]
def process := scan 0 224 57 points grid435.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2139

namespace Joint104.Literal.AngularCompletion.Entry2139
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
end Joint104.Literal.AngularCompletion.Entry2139
namespace Joint104.Literal.AngularCompletion.Entry2139
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries16 bounds16 91 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2139

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run2136 : Run Joint104.Angular.Entries16 Angular.bounds16 88 4 :=
  (chain (chain (one Entry2136.correct) (one Entry2137.correct)) (chain (one Entry2138.correct) (one Entry2139.correct)))
#print axioms run2136
end Joint104.Literal.AngularCompletion
