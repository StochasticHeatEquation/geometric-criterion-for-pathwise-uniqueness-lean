import Unified.Joint104.Knots322
import Unified.Joint104.Ranges08
import Unified.Joint104.ScanBasisJ322N11D20At0
import Unified.Joint104.ScanBasisJ322P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[100]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[100]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1124
namespace Joint104.Literal.AngularCompletion.Entry1124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N11D20B0.xs ++ BasisJ322N11D20B32.xs ++ BasisJ322N11D20B64.xs ++ BasisJ322N11D20B96.xs ++ BasisJ322N11D20B128.xs ++ BasisJ322N11D20B160.xs ++ BasisJ322N11D20B192.xs ++ BasisJ322N11D20B224.xs ++ BasisJ322N11D20B256.xs ++ BasisJ322N11D20B288.xs ++ BasisJ322N11D20B320.xs ++ BasisJ322N11D20B352.xs ++ BasisJ322N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N11D20B0.proved BasisJ322N11D20B32.proved) BasisJ322N11D20B64.proved) BasisJ322N11D20B96.proved) BasisJ322N11D20B128.proved) BasisJ322N11D20B160.proved) BasisJ322N11D20B192.proved) BasisJ322N11D20B224.proved) BasisJ322N11D20B256.proved) BasisJ322N11D20B288.proved) BasisJ322N11D20B320.proved) BasisJ322N11D20B352.proved) BasisJ322N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1124

namespace Joint104.Literal.AngularCompletion.Entry1124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28013179483761557, 2402328957149569)]
def process := scan 0 228 55 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1124

namespace Joint104.Literal.AngularCompletion.Entry1124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1124
namespace Joint104.Literal.AngularCompletion.Entry1124
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 100 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1124

namespace Joint104.Literal.AngularCompletion.Entry1125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[101]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[101]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1125
namespace Joint104.Literal.AngularCompletion.Entry1125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322P13D20B0.xs ++ BasisJ322P13D20B32.xs ++ BasisJ322P13D20B64.xs ++ BasisJ322P13D20B96.xs ++ BasisJ322P13D20B128.xs ++ BasisJ322P13D20B160.xs ++ BasisJ322P13D20B192.xs ++ BasisJ322P13D20B224.xs ++ BasisJ322P13D20B256.xs ++ BasisJ322P13D20B288.xs ++ BasisJ322P13D20B320.xs ++ BasisJ322P13D20B352.xs ++ BasisJ322P13D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322P13D20B0.proved BasisJ322P13D20B32.proved) BasisJ322P13D20B64.proved) BasisJ322P13D20B96.proved) BasisJ322P13D20B128.proved) BasisJ322P13D20B160.proved) BasisJ322P13D20B192.proved) BasisJ322P13D20B224.proved) BasisJ322P13D20B256.proved) BasisJ322P13D20B288.proved) BasisJ322P13D20B320.proved) BasisJ322P13D20B352.proved) BasisJ322P13D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1125

namespace Joint104.Literal.AngularCompletion.Entry1125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(11862332259498794, 2699174652223158)]
def process := scan 0 228 54 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1125

namespace Joint104.Literal.AngularCompletion.Entry1125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1125
namespace Joint104.Literal.AngularCompletion.Entry1125
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 101 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1125

namespace Joint104.Literal.AngularCompletion.Entry1126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[102]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[102]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1126
namespace Joint104.Literal.AngularCompletion.Entry1126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N11D20B0.xs ++ BasisJ322N11D20B32.xs ++ BasisJ322N11D20B64.xs ++ BasisJ322N11D20B96.xs ++ BasisJ322N11D20B128.xs ++ BasisJ322N11D20B160.xs ++ BasisJ322N11D20B192.xs ++ BasisJ322N11D20B224.xs ++ BasisJ322N11D20B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N11D20B0.proved BasisJ322N11D20B32.proved) BasisJ322N11D20B64.proved) BasisJ322N11D20B96.proved) BasisJ322N11D20B128.proved) BasisJ322N11D20B160.proved) BasisJ322N11D20B192.proved) BasisJ322N11D20B224.proved) BasisJ322N11D20B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1126

namespace Joint104.Literal.AngularCompletion.Entry1126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(131826597731251616, 4716024109172656)]
def process := scan 0 225 57 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1126

namespace Joint104.Literal.AngularCompletion.Entry1126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1126
namespace Joint104.Literal.AngularCompletion.Entry1126
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 102 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1126

namespace Joint104.Literal.AngularCompletion.Entry1127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries08[103]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds08[103]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1127
namespace Joint104.Literal.AngularCompletion.Entry1127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ322N11D20B0.xs ++ BasisJ322N11D20B32.xs ++ BasisJ322N11D20B64.xs ++ BasisJ322N11D20B96.xs ++ BasisJ322N11D20B128.xs ++ BasisJ322N11D20B160.xs ++ BasisJ322N11D20B192.xs ++ BasisJ322N11D20B224.xs ++ BasisJ322N11D20B256.xs ++ BasisJ322N11D20B288.xs ++ BasisJ322N11D20B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ322N11D20B0.proved BasisJ322N11D20B32.proved) BasisJ322N11D20B64.proved) BasisJ322N11D20B96.proved) BasisJ322N11D20B128.proved) BasisJ322N11D20B160.proved) BasisJ322N11D20B192.proved) BasisJ322N11D20B224.proved) BasisJ322N11D20B256.proved) BasisJ322N11D20B288.proved) BasisJ322N11D20B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1127

namespace Joint104.Literal.AngularCompletion.Entry1127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(56026395924139802, 2136058496370707)]
def process := scan 0 227 56 points grid322.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1127

namespace Joint104.Literal.AngularCompletion.Entry1127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid322.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots322,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid322.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1127
namespace Joint104.Literal.AngularCompletion.Entry1127
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries08 bounds08 103 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1127

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1124 : Run Joint104.Angular.Entries08 Angular.bounds08 100 4 :=
  (chain (chain (one Entry1124.correct) (one Entry1125.correct)) (chain (one Entry1126.correct) (one Entry1127.correct)))
#print axioms run1124
end Joint104.Literal.AngularCompletion
