import Unified.Joint104.Knots410
import Unified.Joint104.Ranges15
import Unified.Joint104.ScanBasisJ410N11D20At0
import Unified.Joint104.ScanBasisJ410N19D20At0
import Unified.Joint104.ScanBasisJ410P13D20At0
import Unified.Joint104.ScanBasisJ410P5D2At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1956
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[36]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[36]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1956
namespace Joint104.Literal.AngularCompletion.Entry1956
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N11D20B0.xs ++ BasisJ410N11D20B32.xs ++ BasisJ410N11D20B64.xs ++ BasisJ410N11D20B96.xs ++ BasisJ410N11D20B128.xs ++ BasisJ410N11D20B160.xs ++ BasisJ410N11D20B192.xs ++ BasisJ410N11D20B224.xs ++ BasisJ410N11D20B256.xs ++ BasisJ410N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N11D20B0.proved BasisJ410N11D20B32.proved) BasisJ410N11D20B64.proved) BasisJ410N11D20B96.proved) BasisJ410N11D20B128.proved) BasisJ410N11D20B160.proved) BasisJ410N11D20B192.proved) BasisJ410N11D20B224.proved) BasisJ410N11D20B256.proved) BasisJ410N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1956

namespace Joint104.Literal.AngularCompletion.Entry1956
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(126949475979797120, 5747900984744129)]
def process := scan 0 225 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1956

namespace Joint104.Literal.AngularCompletion.Entry1956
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
end Joint104.Literal.AngularCompletion.Entry1956
namespace Joint104.Literal.AngularCompletion.Entry1956
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 36 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1956

namespace Joint104.Literal.AngularCompletion.Entry1957
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[37]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[37]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1957
namespace Joint104.Literal.AngularCompletion.Entry1957
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs ++ BasisJ410N19D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) BasisJ410N19D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1957

namespace Joint104.Literal.AngularCompletion.Entry1957
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(128174224052387316, 1313938934373643)]
def process := scan 0 228 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1957

namespace Joint104.Literal.AngularCompletion.Entry1957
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
end Joint104.Literal.AngularCompletion.Entry1957
namespace Joint104.Literal.AngularCompletion.Entry1957
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 37 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1957

namespace Joint104.Literal.AngularCompletion.Entry1958
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[38]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[38]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1958
namespace Joint104.Literal.AngularCompletion.Entry1958
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410P13D20B0.xs ++ BasisJ410P13D20B32.xs ++ BasisJ410P13D20B64.xs ++ BasisJ410P13D20B96.xs ++ BasisJ410P13D20B128.xs ++ BasisJ410P13D20B160.xs ++ BasisJ410P13D20B192.xs ++ BasisJ410P13D20B224.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410P13D20B0.proved BasisJ410P13D20B32.proved) BasisJ410P13D20B64.proved) BasisJ410P13D20B96.proved) BasisJ410P13D20B128.proved) BasisJ410P13D20B160.proved) BasisJ410P13D20B192.proved) BasisJ410P13D20B224.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1958

namespace Joint104.Literal.AngularCompletion.Entry1958
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(85878755357294155, 1322355234408229)]
def process := scan 0 225 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1958

namespace Joint104.Literal.AngularCompletion.Entry1958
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
end Joint104.Literal.AngularCompletion.Entry1958
namespace Joint104.Literal.AngularCompletion.Entry1958
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 38 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1958

namespace Joint104.Literal.AngularCompletion.Entry1959
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[39]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[39]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1959
namespace Joint104.Literal.AngularCompletion.Entry1959
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410P5D2B0.xs ++ BasisJ410P5D2B32.xs ++ BasisJ410P5D2B64.xs ++ BasisJ410P5D2B96.xs ++ BasisJ410P5D2B128.xs ++ BasisJ410P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410P5D2B0.proved BasisJ410P5D2B32.proved) BasisJ410P5D2B64.proved) BasisJ410P5D2B96.proved) BasisJ410P5D2B128.proved) BasisJ410P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1959

namespace Joint104.Literal.AngularCompletion.Entry1959
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(94834442913947733, 1655126823048328)]
def process := scan 0 222 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1959

namespace Joint104.Literal.AngularCompletion.Entry1959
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
end Joint104.Literal.AngularCompletion.Entry1959
namespace Joint104.Literal.AngularCompletion.Entry1959
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 39 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1959

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1956 : Run Joint104.Angular.Entries15 Angular.bounds15 36 4 :=
  (chain (chain (one Entry1956.correct) (one Entry1957.correct)) (chain (one Entry1958.correct) (one Entry1959.correct)))
#print axioms run1956
end Joint104.Literal.AngularCompletion
