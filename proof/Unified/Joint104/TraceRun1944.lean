import Unified.Joint104.Knots410
import Unified.Joint104.Ranges15
import Unified.Joint104.ScanBasisJ410N11D20At0
import Unified.Joint104.ScanBasisJ410N19D20At0
import Unified.Joint104.ScanBasisJ410N19D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1944
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[24]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[24]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1944
namespace Joint104.Literal.AngularCompletion.Entry1944
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs ++ BasisJ410N19D20B320.xs ++ BasisJ410N19D20B352.xs ++ BasisJ410N19D20B384.xs ++ BasisJ410N19D20B416.xs ++ BasisJ410N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) BasisJ410N19D20B320.proved) BasisJ410N19D20B352.proved) BasisJ410N19D20B384.proved) BasisJ410N19D20B416.proved) BasisJ410N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1944

namespace Joint104.Literal.AngularCompletion.Entry1944
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(75396294386359057, 233420282323104)]
def process := scan 0 228 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1944

namespace Joint104.Literal.AngularCompletion.Entry1944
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
end Joint104.Literal.AngularCompletion.Entry1944
namespace Joint104.Literal.AngularCompletion.Entry1944
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 24 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1944

namespace Joint104.Literal.AngularCompletion.Entry1945
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[25]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[25]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1945
namespace Joint104.Literal.AngularCompletion.Entry1945
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs ++ BasisJ410N19D20B320.xs ++ BasisJ410N19D20B352.xs ++ BasisJ410N19D20B384.xs ++ BasisJ410N19D20B416.xs ++ BasisJ410N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) BasisJ410N19D20B320.proved) BasisJ410N19D20B352.proved) BasisJ410N19D20B384.proved) BasisJ410N19D20B416.proved) BasisJ410N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1945

namespace Joint104.Literal.AngularCompletion.Entry1945
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(120633026064929894, 2192692164054352)]
def process := scan 0 226 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1945

namespace Joint104.Literal.AngularCompletion.Entry1945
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
end Joint104.Literal.AngularCompletion.Entry1945
namespace Joint104.Literal.AngularCompletion.Entry1945
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 25 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1945

namespace Joint104.Literal.AngularCompletion.Entry1946
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[26]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[26]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1946
namespace Joint104.Literal.AngularCompletion.Entry1946
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs ++ BasisJ410N19D20B320.xs ++ BasisJ410N19D20B352.xs ++ BasisJ410N19D20B384.xs ++ BasisJ410N19D20B416.xs ++ BasisJ410N19D20B448.xs ++ BasisJ410N19D20B480.xs ++ BasisJ410N19D20B512.xs ++ BasisJ410N19D20B544.xs ++ BasisJ410N19D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) BasisJ410N19D20B320.proved) BasisJ410N19D20B352.proved) BasisJ410N19D20B384.proved) BasisJ410N19D20B416.proved) BasisJ410N19D20B448.proved) BasisJ410N19D20B480.proved) BasisJ410N19D20B512.proved) BasisJ410N19D20B544.proved) BasisJ410N19D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1946

namespace Joint104.Literal.AngularCompletion.Entry1946
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(32043509996542284, 1352794965701956)]
def process := scan 0 230 55 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1946

namespace Joint104.Literal.AngularCompletion.Entry1946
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
end Joint104.Literal.AngularCompletion.Entry1946
namespace Joint104.Literal.AngularCompletion.Entry1946
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 26 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1946

namespace Joint104.Literal.AngularCompletion.Entry1947
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[27]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[27]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1947
namespace Joint104.Literal.AngularCompletion.Entry1947
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N11D20B0.xs ++ BasisJ410N11D20B32.xs ++ BasisJ410N11D20B64.xs ++ BasisJ410N11D20B96.xs ++ BasisJ410N11D20B128.xs ++ BasisJ410N11D20B160.xs ++ BasisJ410N11D20B192.xs ++ BasisJ410N11D20B224.xs ++ BasisJ410N11D20B256.xs ++ BasisJ410N11D20B288.xs ++ BasisJ410N11D20B320.xs ++ BasisJ410N11D20B352.xs ++ BasisJ410N11D20B384.xs ++ BasisJ410N11D20B416.xs ++ BasisJ410N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N11D20B0.proved BasisJ410N11D20B32.proved) BasisJ410N11D20B64.proved) BasisJ410N11D20B96.proved) BasisJ410N11D20B128.proved) BasisJ410N11D20B160.proved) BasisJ410N11D20B192.proved) BasisJ410N11D20B224.proved) BasisJ410N11D20B256.proved) BasisJ410N11D20B288.proved) BasisJ410N11D20B320.proved) BasisJ410N11D20B352.proved) BasisJ410N11D20B384.proved) BasisJ410N11D20B416.proved) BasisJ410N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1947

namespace Joint104.Literal.AngularCompletion.Entry1947
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(141375184283678381, 17083927882970974)]
def process := scan 0 225 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1947

namespace Joint104.Literal.AngularCompletion.Entry1947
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
end Joint104.Literal.AngularCompletion.Entry1947
namespace Joint104.Literal.AngularCompletion.Entry1947
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 27 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1947

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1944 : Run Joint104.Angular.Entries15 Angular.bounds15 24 4 :=
  (chain (chain (one Entry1944.correct) (one Entry1945.correct)) (chain (one Entry1946.correct) (one Entry1947.correct)))
#print axioms run1944
end Joint104.Literal.AngularCompletion
