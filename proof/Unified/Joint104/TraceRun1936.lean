import Unified.Joint104.Knots410
import Unified.Joint104.Ranges15
import Unified.Joint104.ScanBasisJ410N19D20At0
import Unified.Joint104.ScanBasisJ410N19D20At1
import Unified.Joint104.ScanBasisJ410P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1936
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[16]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[16]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1936
namespace Joint104.Literal.AngularCompletion.Entry1936
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410P0D1B0.xs ++ BasisJ410P0D1B32.xs ++ BasisJ410P0D1B64.xs ++ BasisJ410P0D1B96.xs ++ BasisJ410P0D1B128.xs ++ BasisJ410P0D1B160.xs ++ BasisJ410P0D1B192.xs ++ BasisJ410P0D1B224.xs ++ BasisJ410P0D1B256.xs ++ BasisJ410P0D1B288.xs ++ BasisJ410P0D1B320.xs ++ BasisJ410P0D1B352.xs ++ BasisJ410P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410P0D1B0.proved BasisJ410P0D1B32.proved) BasisJ410P0D1B64.proved) BasisJ410P0D1B96.proved) BasisJ410P0D1B128.proved) BasisJ410P0D1B160.proved) BasisJ410P0D1B192.proved) BasisJ410P0D1B224.proved) BasisJ410P0D1B256.proved) BasisJ410P0D1B288.proved) BasisJ410P0D1B320.proved) BasisJ410P0D1B352.proved) BasisJ410P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1936

namespace Joint104.Literal.AngularCompletion.Entry1936
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823070451481321, 6369859696775296)]
def process := scan 0 227 55 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1936

namespace Joint104.Literal.AngularCompletion.Entry1936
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
end Joint104.Literal.AngularCompletion.Entry1936
namespace Joint104.Literal.AngularCompletion.Entry1936
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 16 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1936

namespace Joint104.Literal.AngularCompletion.Entry1937
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[17]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[17]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1937
namespace Joint104.Literal.AngularCompletion.Entry1937
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs ++ BasisJ410N19D20B320.xs ++ BasisJ410N19D20B352.xs ++ BasisJ410N19D20B384.xs ++ BasisJ410N19D20B416.xs ++ BasisJ410N19D20B448.xs ++ BasisJ410N19D20B480.xs ++ BasisJ410N19D20B512.xs ++ BasisJ410N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) BasisJ410N19D20B320.proved) BasisJ410N19D20B352.proved) BasisJ410N19D20B384.proved) BasisJ410N19D20B416.proved) BasisJ410N19D20B448.proved) BasisJ410N19D20B480.proved) BasisJ410N19D20B512.proved) BasisJ410N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1937

namespace Joint104.Literal.AngularCompletion.Entry1937
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(75396266235859573, 327647141104932)]
def process := scan 0 228 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1937

namespace Joint104.Literal.AngularCompletion.Entry1937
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
end Joint104.Literal.AngularCompletion.Entry1937
namespace Joint104.Literal.AngularCompletion.Entry1937
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 17 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1937

namespace Joint104.Literal.AngularCompletion.Entry1938
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[18]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[18]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1938
namespace Joint104.Literal.AngularCompletion.Entry1938
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs ++ BasisJ410N19D20B320.xs ++ BasisJ410N19D20B352.xs ++ BasisJ410N19D20B384.xs ++ BasisJ410N19D20B416.xs ++ BasisJ410N19D20B448.xs ++ BasisJ410N19D20B480.xs ++ BasisJ410N19D20B512.xs ++ BasisJ410N19D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) BasisJ410N19D20B320.proved) BasisJ410N19D20B352.proved) BasisJ410N19D20B384.proved) BasisJ410N19D20B416.proved) BasisJ410N19D20B448.proved) BasisJ410N19D20B480.proved) BasisJ410N19D20B512.proved) BasisJ410N19D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1938

namespace Joint104.Literal.AngularCompletion.Entry1938
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(78034707978942632, 1185575461202994)]
def process := scan 0 227 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1938

namespace Joint104.Literal.AngularCompletion.Entry1938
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
end Joint104.Literal.AngularCompletion.Entry1938
namespace Joint104.Literal.AngularCompletion.Entry1938
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 18 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1938

namespace Joint104.Literal.AngularCompletion.Entry1939
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[19]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[19]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1939
namespace Joint104.Literal.AngularCompletion.Entry1939
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N19D20B0.xs ++ BasisJ410N19D20B32.xs ++ BasisJ410N19D20B64.xs ++ BasisJ410N19D20B96.xs ++ BasisJ410N19D20B128.xs ++ BasisJ410N19D20B160.xs ++ BasisJ410N19D20B192.xs ++ BasisJ410N19D20B224.xs ++ BasisJ410N19D20B256.xs ++ BasisJ410N19D20B288.xs ++ BasisJ410N19D20B320.xs ++ BasisJ410N19D20B352.xs ++ BasisJ410N19D20B384.xs ++ BasisJ410N19D20B416.xs ++ BasisJ410N19D20B448.xs ++ BasisJ410N19D20B480.xs ++ BasisJ410N19D20B512.xs ++ BasisJ410N19D20B544.xs ++ BasisJ410N19D20B576.xs ++ BasisJ410N19D20B608.xs ++ BasisJ410N19D20B640.xs ++ BasisJ410N19D20B672.xs ++ BasisJ410N19D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N19D20B0.proved BasisJ410N19D20B32.proved) BasisJ410N19D20B64.proved) BasisJ410N19D20B96.proved) BasisJ410N19D20B128.proved) BasisJ410N19D20B160.proved) BasisJ410N19D20B192.proved) BasisJ410N19D20B224.proved) BasisJ410N19D20B256.proved) BasisJ410N19D20B288.proved) BasisJ410N19D20B320.proved) BasisJ410N19D20B352.proved) BasisJ410N19D20B384.proved) BasisJ410N19D20B416.proved) BasisJ410N19D20B448.proved) BasisJ410N19D20B480.proved) BasisJ410N19D20B512.proved) BasisJ410N19D20B544.proved) BasisJ410N19D20B576.proved) BasisJ410N19D20B608.proved) BasisJ410N19D20B640.proved) BasisJ410N19D20B672.proved) BasisJ410N19D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1939

namespace Joint104.Literal.AngularCompletion.Entry1939
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(4005437869864677, 1452940119509362)]
def process := scan 0 233 52 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1939

namespace Joint104.Literal.AngularCompletion.Entry1939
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
end Joint104.Literal.AngularCompletion.Entry1939
namespace Joint104.Literal.AngularCompletion.Entry1939
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 19 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1939

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1936 : Run Joint104.Angular.Entries15 Angular.bounds15 16 4 :=
  (chain (chain (one Entry1936.correct) (one Entry1937.correct)) (chain (one Entry1938.correct) (one Entry1939.correct)))
#print axioms run1936
end Joint104.Literal.AngularCompletion
