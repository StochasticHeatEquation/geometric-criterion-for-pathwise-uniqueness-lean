import Unified.Joint104.Knots410
import Unified.Joint104.Ranges15
import Unified.Joint104.ScanBasisJ410N11D20At0
import Unified.Joint104.ScanBasisJ410N11D20At1
import Unified.Joint104.ScanBasisJ410P5D2At0
import Unified.Joint104.ScanBasisJ410P5D2At1
import Unified.Joint104.ScanBasisJ410P9D1At0
import Unified.Joint104.ScanBasisJ410P9D1At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1940
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[20]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[20]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1940
namespace Joint104.Literal.AngularCompletion.Entry1940
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N11D20B0.xs ++ BasisJ410N11D20B32.xs ++ BasisJ410N11D20B64.xs ++ BasisJ410N11D20B96.xs ++ BasisJ410N11D20B128.xs ++ BasisJ410N11D20B160.xs ++ BasisJ410N11D20B192.xs ++ BasisJ410N11D20B224.xs ++ BasisJ410N11D20B256.xs ++ BasisJ410N11D20B288.xs ++ BasisJ410N11D20B320.xs ++ BasisJ410N11D20B352.xs ++ BasisJ410N11D20B384.xs ++ BasisJ410N11D20B416.xs ++ BasisJ410N11D20B448.xs ++ BasisJ410N11D20B480.xs ++ BasisJ410N11D20B512.xs ++ BasisJ410N11D20B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N11D20B0.proved BasisJ410N11D20B32.proved) BasisJ410N11D20B64.proved) BasisJ410N11D20B96.proved) BasisJ410N11D20B128.proved) BasisJ410N11D20B160.proved) BasisJ410N11D20B192.proved) BasisJ410N11D20B224.proved) BasisJ410N11D20B256.proved) BasisJ410N11D20B288.proved) BasisJ410N11D20B320.proved) BasisJ410N11D20B352.proved) BasisJ410N11D20B384.proved) BasisJ410N11D20B416.proved) BasisJ410N11D20B448.proved) BasisJ410N11D20B480.proved) BasisJ410N11D20B512.proved) BasisJ410N11D20B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1940

namespace Joint104.Literal.AngularCompletion.Entry1940
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(78225831798664201, 1145815223007199)]
def process := scan 0 227 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1940

namespace Joint104.Literal.AngularCompletion.Entry1940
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
end Joint104.Literal.AngularCompletion.Entry1940
namespace Joint104.Literal.AngularCompletion.Entry1940
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 20 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1940

namespace Joint104.Literal.AngularCompletion.Entry1941
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[21]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[21]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1941
namespace Joint104.Literal.AngularCompletion.Entry1941
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410N11D20B0.xs ++ BasisJ410N11D20B32.xs ++ BasisJ410N11D20B64.xs ++ BasisJ410N11D20B96.xs ++ BasisJ410N11D20B128.xs ++ BasisJ410N11D20B160.xs ++ BasisJ410N11D20B192.xs ++ BasisJ410N11D20B224.xs ++ BasisJ410N11D20B256.xs ++ BasisJ410N11D20B288.xs ++ BasisJ410N11D20B320.xs ++ BasisJ410N11D20B352.xs ++ BasisJ410N11D20B384.xs ++ BasisJ410N11D20B416.xs ++ BasisJ410N11D20B448.xs ++ BasisJ410N11D20B480.xs ++ BasisJ410N11D20B512.xs ++ BasisJ410N11D20B544.xs ++ BasisJ410N11D20B576.xs ++ BasisJ410N11D20B608.xs ++ BasisJ410N11D20B640.xs ++ BasisJ410N11D20B672.xs ++ BasisJ410N11D20B704.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410N11D20B0.proved BasisJ410N11D20B32.proved) BasisJ410N11D20B64.proved) BasisJ410N11D20B96.proved) BasisJ410N11D20B128.proved) BasisJ410N11D20B160.proved) BasisJ410N11D20B192.proved) BasisJ410N11D20B224.proved) BasisJ410N11D20B256.proved) BasisJ410N11D20B288.proved) BasisJ410N11D20B320.proved) BasisJ410N11D20B352.proved) BasisJ410N11D20B384.proved) BasisJ410N11D20B416.proved) BasisJ410N11D20B448.proved) BasisJ410N11D20B480.proved) BasisJ410N11D20B512.proved) BasisJ410N11D20B544.proved) BasisJ410N11D20B576.proved) BasisJ410N11D20B608.proved) BasisJ410N11D20B640.proved) BasisJ410N11D20B672.proved) BasisJ410N11D20B704.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1941

namespace Joint104.Literal.AngularCompletion.Entry1941
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1226319948790100, 1412745529110642)]
def process := scan 0 233 51 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 233 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 233 := both.1
theorem last : terminal angle 233 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1941

namespace Joint104.Literal.AngularCompletion.Entry1941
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
end Joint104.Literal.AngularCompletion.Entry1941
namespace Joint104.Literal.AngularCompletion.Entry1941
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 21 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1941

namespace Joint104.Literal.AngularCompletion.Entry1942
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[22]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[22]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1942
namespace Joint104.Literal.AngularCompletion.Entry1942
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410P5D2B0.xs ++ BasisJ410P5D2B32.xs ++ BasisJ410P5D2B64.xs ++ BasisJ410P5D2B96.xs ++ BasisJ410P5D2B128.xs ++ BasisJ410P5D2B160.xs ++ BasisJ410P5D2B192.xs ++ BasisJ410P5D2B224.xs ++ BasisJ410P5D2B256.xs ++ BasisJ410P5D2B288.xs ++ BasisJ410P5D2B320.xs ++ BasisJ410P5D2B352.xs ++ BasisJ410P5D2B384.xs ++ BasisJ410P5D2B416.xs ++ BasisJ410P5D2B448.xs ++ BasisJ410P5D2B480.xs ++ BasisJ410P5D2B512.xs ++ BasisJ410P5D2B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410P5D2B0.proved BasisJ410P5D2B32.proved) BasisJ410P5D2B64.proved) BasisJ410P5D2B96.proved) BasisJ410P5D2B128.proved) BasisJ410P5D2B160.proved) BasisJ410P5D2B192.proved) BasisJ410P5D2B224.proved) BasisJ410P5D2B256.proved) BasisJ410P5D2B288.proved) BasisJ410P5D2B320.proved) BasisJ410P5D2B352.proved) BasisJ410P5D2B384.proved) BasisJ410P5D2B416.proved) BasisJ410P5D2B448.proved) BasisJ410P5D2B480.proved) BasisJ410P5D2B512.proved) BasisJ410P5D2B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1942

namespace Joint104.Literal.AngularCompletion.Entry1942
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77803231889577329, 984277455543722)]
def process := scan 0 227 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1942

namespace Joint104.Literal.AngularCompletion.Entry1942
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
end Joint104.Literal.AngularCompletion.Entry1942
namespace Joint104.Literal.AngularCompletion.Entry1942
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 22 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1942

namespace Joint104.Literal.AngularCompletion.Entry1943
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries15[23]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds15[23]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1943
namespace Joint104.Literal.AngularCompletion.Entry1943
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ410P9D1B0.xs ++ BasisJ410P9D1B32.xs ++ BasisJ410P9D1B64.xs ++ BasisJ410P9D1B96.xs ++ BasisJ410P9D1B128.xs ++ BasisJ410P9D1B160.xs ++ BasisJ410P9D1B192.xs ++ BasisJ410P9D1B224.xs ++ BasisJ410P9D1B256.xs ++ BasisJ410P9D1B288.xs ++ BasisJ410P9D1B320.xs ++ BasisJ410P9D1B352.xs ++ BasisJ410P9D1B384.xs ++ BasisJ410P9D1B416.xs ++ BasisJ410P9D1B448.xs ++ BasisJ410P9D1B480.xs ++ BasisJ410P9D1B512.xs ++ BasisJ410P9D1B544.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ410P9D1B0.proved BasisJ410P9D1B32.proved) BasisJ410P9D1B64.proved) BasisJ410P9D1B96.proved) BasisJ410P9D1B128.proved) BasisJ410P9D1B160.proved) BasisJ410P9D1B192.proved) BasisJ410P9D1B224.proved) BasisJ410P9D1B256.proved) BasisJ410P9D1B288.proved) BasisJ410P9D1B320.proved) BasisJ410P9D1B352.proved) BasisJ410P9D1B384.proved) BasisJ410P9D1B416.proved) BasisJ410P9D1B448.proved) BasisJ410P9D1B480.proved) BasisJ410P9D1B512.proved) BasisJ410P9D1B544.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1943

namespace Joint104.Literal.AngularCompletion.Entry1943
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77381772580123889, 907671311538122)]
def process := scan 0 227 57 points grid410.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1943

namespace Joint104.Literal.AngularCompletion.Entry1943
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
end Joint104.Literal.AngularCompletion.Entry1943
namespace Joint104.Literal.AngularCompletion.Entry1943
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries15 bounds15 23 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1943

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1940 : Run Joint104.Angular.Entries15 Angular.bounds15 20 4 :=
  (chain (chain (one Entry1940.correct) (one Entry1941.correct)) (chain (one Entry1942.correct) (one Entry1943.correct)))
#print axioms run1940
end Joint104.Literal.AngularCompletion
